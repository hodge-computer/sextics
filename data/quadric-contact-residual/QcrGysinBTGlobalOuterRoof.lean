import Proposal.QcrGysinBTGlobalCurveGysin

/-!
# Outer Čech complexes for the fixed coherent support system

The outer construction uses all tuples, including repeated indices. All cover
maps below are maps of complexes before passing to cohomology.

The supported row retains inner degree three. The comparison with the canonical
supported de Rham fiber and the geometric projection formula remain to be
constructed; no global supported Gysin map is asserted by this module.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin

namespace QcrGysinBTGlobalOuterRoof

variable {K : Type} [CommRing K] {X : Scheme}

/-- A presheaf of linear spaces, with its restriction laws stated pointwise. -/
structure LinearSections (K : Type) [CommRing K] (X : Scheme) where
  obj : X.Opens → Type
  [group : ∀ U, AddCommGroup (obj U)]
  [module : ∀ U, Module K (obj U)]
  res : ∀ {U T}, T ≤ U → obj U →ₗ[K] obj T
  res_id : ∀ U (x : obj U), res (le_refl U) x = x
  res_comp : ∀ {U T S} (h : T ≤ U) (h' : S ≤ T) (x : obj U),
    res h' (res h x) = res (h'.trans h) x

attribute [instance] LinearSections.group LinearSections.module

namespace LinearSections

variable (F : LinearSections K X) {k : ℕ} (W : Fin k → X.Opens)

abbrev cochains (q : ℕ) := ∀ α : Fin (q + 1) → Fin k, F.obj (opensInter W α)

def delta (q : ℕ) : F.cochains W q →ₗ[K] F.cochains W (q + 1) where
  toFun x α := ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    F.res (opensInter_le_face W α i) (x (α ∘ i.succAbove))
  map_add' x y := by
    funext α
    simp only [map_add, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' r x := by
    funext α
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, Finset.smul_sum,
      smul_comm r]

private theorem res_tuple_congr {q : ℕ} (x : F.cochains W q)
    {α β : Fin (q + 1) → Fin k} (e : α = β) {T : X.Opens}
    (h : T ≤ opensInter W α) (h' : T ≤ opensInter W β) :
    F.res h (x α) = F.res h' (x β) := by
  subst β
  rfl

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
theorem delta_comp (q : ℕ) :
    (F.delta W (q + 1)).comp (F.delta W q) = 0 := by
  refine LinearMap.ext fun c => ?_
  funext α
  change ∑ j : Fin (q + 3), (-1 : ℤ) ^ j.1 •
      F.res (opensInter_le_face W α j)
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
          F.res (opensInter_le_face W (α ∘ j.succAbove) i)
            (c ((α ∘ j.succAbove) ∘ i.succAbove))) = 0
  have hterm : ∀ (j : Fin (q + 3)) (i : Fin (q + 2)),
      (-1 : ℤ) ^ j.1 • F.res (opensInter_le_face W α j)
        ((-1 : ℤ) ^ i.1 • F.res (opensInter_le_face W (α ∘ j.succAbove) i)
          (c ((α ∘ j.succAbove) ∘ i.succAbove))) =
      (-1 : ℤ) ^ (j.1 + i.1) •
        F.res
          ((opensInter_le_face W α j).trans (opensInter_le_face W (α ∘ j.succAbove) i))
          (c (α ∘ j.succAbove ∘ i.succAbove)) := by
    intro j i
    rw [map_zsmul, smul_smul, ← pow_add, F.res_comp]
    rfl
  simp_rw [map_sum, Finset.smul_sum, hterm]
  rw [← Fintype.sum_prod_type']
  let f : Fin (q + 3) × Fin (q + 2) → F.obj (opensInter W α) := fun ji =>
    (-1 : ℤ) ^ (ji.1.1 + ji.2.1) •
      F.res
        ((opensInter_le_face W α ji.1).trans (opensInter_le_face W (α ∘ ji.1.succAbove) ji.2))
        (c (α ∘ ji.1.succAbove ∘ ji.2.succAbove))
  change ∑ ji : Fin (q + 3) × Fin (q + 2), f ji = 0
  refine Finset.sum_involution
    (fun ji _ ↦ (ji.1.succAbove ji.2, ji.2.predAbove ji.1)) ?_ ?_
    (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro ji _
    dsimp only [f]
    have hcomp : α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove =
        α ∘ ji.1.succAbove ∘ ji.2.succAbove := by
      funext k
      exact congrArg α (Fin.succAbove_succAbove_succAbove_predAbove ji.1 ji.2 k)
    have hres :
        F.res
            ((opensInter_le_face W α (ji.1.succAbove ji.2)).trans
              (opensInter_le_face W (α ∘ (ji.1.succAbove ji.2).succAbove) (ji.2.predAbove ji.1)))
            (c (α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove)) =
        F.res
            ((opensInter_le_face W α ji.1).trans (opensInter_le_face W (α ∘ ji.1.succAbove) ji.2))
            (c (α ∘ ji.1.succAbove ∘ ji.2.succAbove)) :=
      F.res_tuple_congr W c hcomp _ _
    rw [hres, parity_swap_succAbove_predAbove, neg_smul, add_neg_cancel]
  · intro ji _ _ he
    exact Fin.succAbove_ne ji.1 ji.2 (congrArg Prod.fst he)
  · intro ji _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (predAbove_succAbove_swap _ _)

end LinearSections

/-- Intersection inclusion for an indexed refinement; the index function is
fixed in every Čech degree. -/
theorem refinementInter {k l q : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) (α : Fin (q + 1) → Fin l) :
    opensInter T α ≤ opensInter W (ρ ∘ α) :=
  le_iInf fun j ↦ (opensInter_le T α j).trans (hρ (α j))

namespace LinearSections

variable (F : LinearSections K X)

def refinement {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) (q : ℕ) :
    F.cochains W q →ₗ[K] F.cochains T q where
  toFun x α := F.res (refinementInter W T ρ hρ α) (x (ρ ∘ α))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

theorem refinement_delta {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) (q : ℕ) (x : F.cochains W q) :
    F.refinement W T ρ hρ (q + 1) (F.delta W q x) =
      F.delta T q (F.refinement W T ρ hρ q x) := by
  funext α
  change F.res _ (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • F.res _ (x _)) =
    ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • F.res _ (F.res _ (x _))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zsmul, F.res_comp, F.res_comp]
    rfl

theorem refinement_id {k : ℕ} (W : Fin k → X.Opens) (q : ℕ)
    (x : F.cochains W q) : F.refinement W W id (fun _ ↦ le_rfl) q x = x :=
  funext fun α ↦ F.res_id _ (x α)

theorem refinement_comp {k l j : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (S : Fin j → X.Opens) (ρ : Fin l → Fin k) (σ : Fin j → Fin l)
    (hρ : ∀ i, T i ≤ W (ρ i)) (hσ : ∀ i, S i ≤ T (σ i)) (q : ℕ)
    (x : F.cochains W q) :
    F.refinement T S σ hσ q (F.refinement W T ρ hρ q x) =
      F.refinement W S (ρ ∘ σ) (fun i ↦ (hσ i).trans (hρ (σ i))) q x :=
  funext fun _ ↦ F.res_comp _ _ _

end LinearSections

/-- A complex of presheaves in nonnegative degrees. -/
structure SectionsComplex (K : Type) [CommRing K] (X : Scheme) where
  sections : ℕ → LinearSections K X
  d : ∀ p U, (sections p).obj U →ₗ[K] (sections (p + 1)).obj U
  dd : ∀ p U (x : (sections p).obj U), d (p + 1) U (d p U x) = 0
  natural : ∀ p {U T} (h : T ≤ U) (x : (sections p).obj U),
    (sections (p + 1)).res h (d p U x) = d p T ((sections p).res h x)

namespace SectionsComplex

variable (A : SectionsComplex K X) {k : ℕ} (W : Fin k → X.Opens)

def horizontal (p q : ℕ) :
    (A.sections p).cochains W q →ₗ[K] (A.sections (p + 1)).cochains W q where
  toFun x α := A.d p _ (x α)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

def outer : KBicomplex K where
  obj p q := (A.sections p).cochains W q
  dH := A.horizontal W
  dV p := (A.sections p).delta W
  dH_dH p _ := LinearMap.ext fun x ↦ funext fun α ↦ A.dd p _ (x α)
  dV_dV p := (A.sections p).delta_comp W
  comm p q := by
    apply LinearMap.ext
    intro x
    funext α
    change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
      (A.sections (p + 1)).res _ (A.d p _ (x _))) =
      A.d p _ (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • (A.sections p).res _ (x _))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, A.natural]

def outerRefinement {l : ℕ} (T : Fin l → X.Opens) (ρ : Fin l → Fin k)
    (hρ : ∀ i, T i ≤ W (ρ i)) : KBicomplexHom (A.outer W) (A.outer T) where
  map p q := (A.sections p).refinement W T ρ hρ q
  commH p _ x := funext fun _ ↦ A.natural p _ (x _)
  commV p q := (A.sections p).refinement_delta W T ρ hρ q

theorem outerRefinement_id (n : ℤ) :
    (A.outerRefinement W W id (fun _ ↦ le_rfl)).totMap.f n =
      (KChainMap.id (A.outer W).tot).f n := by
  cases n with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun h ↦
      (A.sections p).refinement_id W q (x p q h)

theorem outerRefinement_comp {l j : ℕ} (T : Fin l → X.Opens) (S : Fin j → X.Opens)
    (ρ : Fin l → Fin k) (σ : Fin j → Fin l)
    (hρ : ∀ i, T i ≤ W (ρ i)) (hσ : ∀ i, S i ≤ T (σ i)) :
    (A.outerRefinement T S σ hσ).totMap.comp (A.outerRefinement W T ρ hρ).totMap =
      (A.outerRefinement W S (ρ ∘ σ) (fun i ↦ (hσ i).trans (hρ (σ i)))).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun h ↦
      (A.sections p).refinement_comp W T S ρ σ hρ hσ q (x p q h)

/-- All restrictions are formed from one fixed family, retaining its indices. -/
def restrictionSystem : KComplexRestrictionSystem K X.Opens where
  obj U := (A.outer (fun i ↦ U ⊓ W i)).tot
  res h := (A.outerRefinement _ _ id (fun i ↦ inf_le_inf_right (W i) h)).totMap
  res_id _ := KChainMap.ext fun n ↦ A.outerRefinement_id _ n
  res_comp _ _ := A.outerRefinement_comp _ _ _ id id _ _

end SectionsComplex

variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)

def coherentSections (p : ℕ) : LinearSections K X where
  obj := coherentTwo s V p
  res := coherentRes s V p
  res_id := coherentRes_id s V p
  res_comp := coherentRes_comp s V p

def coherentSectionsComplex : SectionsComplex K X where
  sections := coherentSections s V
  d := coherentD s V
  dd p U x := LinearMap.congr_fun (coherentD_comp s V p U) x
  natural p _ _ h x := (LinearMap.congr_fun (coherentD_res s V p h) x).symm

/-- Unsigned coherent rows. The support degree is retained separately below. -/
def outerCoherentBicomplex {k : ℕ} (W : Fin k → X.Opens) : KBicomplex K :=
  (coherentSectionsComplex s V).outer W

def outerCoherentRestriction {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    KBicomplexHom (outerCoherentBicomplex s V W) (outerCoherentBicomplex s V T) :=
  (coherentSectionsComplex s V).outerRefinement W T ρ hρ

def outerCoherentSystem {k : ℕ} (W : Fin k → X.Opens) :
    KComplexRestrictionSystem K X.Opens :=
  (coherentSectionsComplex s V).restrictionSystem W

/-- Strict restrictions on a presheaf of bicomplexes. -/
structure BicomplexSections (K : Type) [CommRing K] (X : Scheme) where
  obj : X.Opens → KBicomplex.{0, 0} K
  res : ∀ {U T}, T ≤ U → KBicomplexHom (obj U) (obj T)
  res_id : ∀ U p q (x : (obj U).obj p q), (res (le_refl U)).map p q x = x
  res_comp : ∀ {U T S} (h : T ≤ U) (h' : S ≤ T) p q (x : (obj U).obj p q),
    (res h').map p q ((res h).map p q x) = (res (h'.trans h)).map p q x

namespace BicomplexSections

variable (B : BicomplexSections K X)

def totalSections (p : ℕ) : LinearSections K X where
  obj U := (B.obj U).totObj p
  res h := (B.res h).totMap.f p
  res_id U x := funext fun a ↦ funext fun c ↦ funext fun h ↦ B.res_id U a c (x a c h)
  res_comp h h' x :=
    funext fun a ↦ funext fun c ↦ funext fun e ↦ B.res_comp h h' a c (x a c e)

def total : SectionsComplex K X where
  sections := B.totalSections
  d p U := (B.obj U).totD p
  dd p U x := LinearMap.congr_fun ((B.obj U).totD_comp_totD p) x
  natural p _ _ h x := (LinearMap.congr_fun ((B.res h).totMap.comm p) x).symm

def trunc (r : ℕ) : BicomplexSections K X where
  obj U := smartTrunc (B.obj U) r
  res h := smartTruncMap (B.res h) r
  res_id U p q x := Subtype.ext (B.res_id U p q x.val)
  res_comp h h' p q x := Subtype.ext (B.res_comp h h' p q x.val)

end BicomplexSections

namespace SectionsComplex

variable {A C : SectionsComplex K X}

structure Map (A C : SectionsComplex K X) where
  app : ∀ p U, (A.sections p).obj U →ₗ[K] (C.sections p).obj U
  comm : ∀ p U x, app (p + 1) U (A.d p U x) = C.d p U (app p U x)
  natural : ∀ p {U T} (h : T ≤ U) x,
    app p T ((A.sections p).res h x) = (C.sections p).res h (app p U x)

namespace Map

variable (f : Map A C)

def outer {k : ℕ} (W : Fin k → X.Opens) : KBicomplexHom (A.outer W) (C.outer W) where
  map p _ :=
    { toFun := fun x α ↦ f.app p _ (x α)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  commH p _ x := funext fun _ ↦ f.comm p _ (x _)
  commV p q x := by
    funext α
    change f.app p _ (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • (A.sections p).res _ (x _)) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • (C.sections p).res _ (f.app p _ (x _))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, f.natural]

theorem outer_natural {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (f.outer T).totMap.comp (A.outerRefinement W T ρ hρ).totMap =
      (C.outerRefinement W T ρ hρ).totMap.comp (f.outer W).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun h ↦
      funext fun α ↦ f.natural p _ (x p q h (ρ ∘ α))

/-- A morphism of the actual restriction systems, hence a map of their
Mayer–Vietoris squares. -/
def restrictionMap {k : ℕ} (W : Fin k → X.Opens) :
    (A.restrictionSystem W).Map (C.restrictionSystem W) where
  app U := (f.outer (fun i ↦ U ⊓ W i)).totMap
  comm h := f.outer_natural _ _ id (fun i ↦ inf_le_inf_right (W i) h)

end Map
end SectionsComplex

namespace BicomplexSections

variable (B : BicomplexSections K X)

def columnSystem (p : ℕ) : KComplexRestrictionSystem K X.Opens where
  obj U := KBicomplexHom.colComplex (B.obj U) p
  res h := (B.res h).colMap p
  res_id U := by
    apply KChainMap.ext
    intro n
    cases n with
    | negSucc _ => rfl
    | ofNat q => exact LinearMap.ext fun x ↦ B.res_id U p q x
  res_comp h h' := by
    apply KChainMap.ext
    intro n
    cases n with
    | negSucc _ => rfl
    | ofNat q => exact LinearMap.ext fun x ↦ B.res_comp h h' p q x

def row (r : ℕ) : BicomplexSections K X where
  obj U := cohomologyRow (B.obj U) r
  res h := cohomologyRowMap (B.res h) r
  res_id U p _ x := funext fun e ↦ (B.columnSystem p).resH_id U r (x e)
  res_comp h h' p _ x := funext fun e ↦ (B.columnSystem p).resH_comp h h' r (x e)

structure Map (B C : BicomplexSections K X) where
  app : ∀ U, KBicomplexHom (B.obj U) (C.obj U)
  natural : ∀ {U T} (h : T ≤ U) p q x,
    (app T).map p q ((B.res h).map p q x) = (C.res h).map p q ((app U).map p q x)

def Map.total {B C : BicomplexSections K X} (f : Map B C) :
    SectionsComplex.Map B.total C.total where
  app p U := (f.app U).totMap.f p
  comm p U x := (LinearMap.congr_fun ((f.app U).totMap.comm p) x).symm
  natural _ _ _ h x :=
    funext fun a ↦ funext fun c ↦ funext fun e ↦ f.natural h a c (x a c e)

def incl (r : ℕ) : Map (B.trunc r) B where
  app U := smartTruncIncl (B.obj U) r
  natural _ _ _ _ := rfl

def projection (r : ℕ) : Map (B.trunc r) (B.row r) where
  app U := smartProjection (B.obj U) r
  natural h p q x :=
    (LinearMap.congr_fun (congrArg (fun f ↦ f.f (Int.ofNat q))
      (smartProjection_natural (B.res h) r p)) x).symm

end BicomplexSections

def augSections : BicomplexSections K X where
  obj := augFixedBicomplex s V
  res := augFixedBicomplexRes s V
  res_id U p q x :=
    LinearMap.congr_fun (congrArg (fun f ↦ f.f (Int.ofNat q)) (augFixedRes_id s V p U)) x
  res_comp h h' p q x :=
    LinearMap.congr_fun (congrArg (fun f ↦ f.f (Int.ofNat q)) (augFixedRes_comp s V p h h')) x

/-- Internal degree is form degree plus augmented support degree. Consequently
the outer differential carries `(-1)^(a+c)` in this total complex. -/
def outerAugBicomplex {k : ℕ} (W : Fin k → X.Opens) : KBicomplex K :=
  (augSections s V).total.outer W

abbrev outerAugComplex {k : ℕ} (W : Fin k → X.Opens) : KComplex K :=
  (outerAugBicomplex s V W).tot

abbrev outerSmartTrunc {k : ℕ} (W : Fin k → X.Opens) : KComplex K :=
  ((augSections s V).trunc 3).total.outer W |>.tot

def outerAugRestriction {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    KChainMap (outerAugComplex s V W) (outerAugComplex s V T) :=
  ((augSections s V).total.outerRefinement W T ρ hρ).totMap

def outerAugSystem {k : ℕ} (W : Fin k → X.Opens) :
    KComplexRestrictionSystem K X.Opens :=
  (augSections s V).total.restrictionSystem W

/-- The row total still includes inner support degree three. -/
abbrev outerSupportedRow {k : ℕ} (W : Fin k → X.Opens) : KComplex K :=
  ((augSections s V).row 3).total.outer W |>.tot

abbrev smartIncl {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap (outerSmartTrunc s V W) (outerAugComplex s V W) :=
  ((augSections s V).incl 3).total.outer W |>.totMap

abbrev smartProj {k : ℕ} (W : Fin k → X.Opens) :
    KChainMap (outerSmartTrunc s V W) (outerSupportedRow s V W) :=
  ((augSections s V).projection 3).total.outer W |>.totMap

theorem smartIncl_natural {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (smartIncl s V T).comp
        ((((augSections s V).trunc 3).total.outerRefinement W T ρ hρ).totMap) =
      (outerAugRestriction s V W T ρ hρ).comp (smartIncl s V W) :=
  ((augSections s V).incl 3).total.outer_natural W T ρ hρ

theorem smartProj_natural {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (smartProj s V T).comp
        ((((augSections s V).trunc 3).total.outerRefinement W T ρ hρ).totMap) =
      ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap).comp
        (smartProj s V W) :=
  ((augSections s V).projection 3).total.outer_natural W T ρ hρ

namespace BicomplexMaps

def transpose {B C : KBicomplex K} (f : KBicomplexHom B C) :
    KBicomplexHom B.transpose C.transpose where
  map p q := f.map q p
  commH p q := f.commV q p
  commV p q := f.commH q p

theorem transpose_natural {B C : KBicomplex K} (f : KBicomplexHom B C) :
    C.totTransposeMap.comp f.totMap = (transpose f).totMap.comp B.totTransposeMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat _ =>
    exact LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun _ ↦
      (map_zsmul (f.map q p) _ _).symm

theorem totMap_isQuasiIso_of_row {B C : KBicomplex K} (f : KBicomplexHom B C)
    (h : ∀ q, ((transpose f).colMap q).IsQuasiIso) : f.totMap.IsQuasiIso :=
  KChainMap.isQuasiIso_of_comp_left (g := C.totTransposeMap)
    ((transpose_natural f).symm ▸
      (KBicomplexHom.totMap_isQuasiIso_of_col (transpose f) h).comp B.totTransposeMap_isQuasiIso)
    C.totTransposeMap_isQuasiIso

end BicomplexMaps

namespace SectionsComplex

variable (A : SectionsComplex K X)

def localComplex (U : X.Opens) : KComplex K :=
  KComplex.ofNat (fun p ↦ (A.sections p).obj U) (fun p ↦ A.d p U)
    (fun p ↦ LinearMap.ext fun x ↦ A.dd p U x)

def evaluation {k : ℕ} (W : Fin k → X.Opens) (q : ℕ) (α : Fin (q + 1) → Fin k) :
    KChainMap (KBicomplexHom.colComplex (A.outer W).transpose q)
      (A.localComplex (opensInter W α)) where
  f n := match n with
    | Int.ofNat _ =>
      { toFun := fun x ↦ x α
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat _ => rfl
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ rfl
    | Int.negSucc (_ + 1) => rfl

theorem evaluation_detects {k : ℕ} (W : Fin k → X.Opens) (q : ℕ) (n : ℤ)
    (z : (KBicomplexHom.colComplex (A.outer W).transpose q).H n)
    (h : ∀ α, (A.evaluation W q α).mapH n z = 0) : z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
    cases n with
    | negSucc _ =>
      have hx : x.val = 0 := Subsingleton.elim (α := PUnit) _ _
      rw [hx]
      exact Submodule.zero_mem _
    | ofNat p =>
      have hb : ∀ α, (x.val α) ∈ (A.localComplex (opensInter W α)).boundaries (Int.ofNat p) :=
        fun α ↦ (KComplex.mkH_eq_zero_iff _ _ _ _).mp (h α)
      cases p with
      | zero =>
        have hx : x.val = 0 := funext fun α ↦ by
          obtain ⟨y, hy⟩ := hb α
          exact hy.symm
        rw [hx]
        exact Submodule.zero_mem _
      | succ p =>
        have he : ∀ α, ∃ y : (A.sections p).obj (opensInter W α), A.d p _ y = x.val α :=
          fun α ↦ ((A.localComplex _).mem_boundaries_succ_iff (Int.ofNat p) _).mp (hb α)
        choose y hy using he
        exact (KComplex.mem_boundaries_succ_iff _ (Int.ofNat p) _).mpr ⟨y, funext hy⟩

theorem evaluation_lift {k : ℕ} (W : Fin k → X.Opens) (q : ℕ) (n : ℤ)
    (z : ∀ α : Fin (q + 1) → Fin k, (A.localComplex (opensInter W α)).H n) :
    ∃ x : (KBicomplexHom.colComplex (A.outer W).transpose q).H n,
      ∀ α, (A.evaluation W q α).mapH n x = z α := by
  cases n with
  | negSucc j =>
    refine ⟨0, fun α ↦ ?_⟩
    have : Subsingleton ((A.localComplex (opensInter W α)).H (Int.negSucc j)) := by
      apply (KComplex.H_subsingleton_iff _ _).mpr
      intro x _
      have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
      rw [hx]
      exact Submodule.zero_mem _
    exact Subsingleton.elim _ _
  | ofNat p =>
    let x := fun α ↦ Quotient.out (z α)
    refine ⟨(KBicomplexHom.colComplex (A.outer W).transpose q).mkH (Int.ofNat p)
      (fun α ↦ (x α).val) (funext fun α ↦ (x α).property), ?_⟩
    exact fun α ↦ Quotient.out_eq (z α)

namespace Map

variable {A C : SectionsComplex K X} (f : Map A C)

def localMap (U : X.Opens) : KChainMap (A.localComplex U) (C.localComplex U) where
  f n := match n with
    | Int.ofNat p => f.app p U
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext fun x ↦ (f.comm p U x).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => rfl

theorem evaluation_natural {k : ℕ} (W : Fin k → X.Opens) (q : ℕ)
    (α : Fin (q + 1) → Fin k) :
    (C.evaluation W q α).comp ((BicomplexMaps.transpose (f.outer W)).colMap q) =
      (f.localMap (opensInter W α)).comp (A.evaluation W q α) := by
  apply KChainMap.ext
  intro n
  cases n <;> rfl

theorem evaluation_mapH {k : ℕ} (W : Fin k → X.Opens) (q : ℕ)
    (α : Fin (q + 1) → Fin k) (n : ℤ)
    (x : (KBicomplexHom.colComplex (A.outer W).transpose q).H n) :
    (C.evaluation W q α).mapH n
        (((BicomplexMaps.transpose (f.outer W)).colMap q).mapH n x) =
      (f.localMap (opensInter W α)).mapH n ((A.evaluation W q α).mapH n x) := by
  exact LinearMap.congr_fun
    ((KChainMap.mapH_comp _ _ n).symm.trans
      ((congrArg (fun g ↦ g.mapH n) (f.evaluation_natural W q α)).trans
        (KChainMap.mapH_comp _ _ n))) x

theorem outer_isQuasiIso {k : ℕ} (W : Fin k → X.Opens)
    (h : ∀ q (α : Fin (q + 1) → Fin k), (f.localMap (opensInter W α)).IsQuasiIso) :
    (f.outer W).totMap.IsQuasiIso := by
  apply BicomplexMaps.totMap_isQuasiIso_of_row
  intro q n
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    apply A.evaluation_detects W q n
    intro α
    rw [map_sub]
    apply sub_eq_zero.mpr
    apply ((h q α) n).1
    rw [← f.evaluation_mapH, ← f.evaluation_mapH, he]
  · intro y
    let z := fun α ↦ ((h q α).equiv n).symm ((C.evaluation W q α).mapH n y)
    obtain ⟨x, hx⟩ := A.evaluation_lift W q n z
    refine ⟨x, sub_eq_zero.mp (C.evaluation_detects W q n _ ?_)⟩
    intro α
    rw [map_sub, f.evaluation_mapH, hx]
    exact sub_eq_zero.mpr (((h q α).equiv n).apply_symm_apply _)

end Map
end SectionsComplex

/-- Concentration is needed only on intersections in the chosen outer family. -/
def OuterConcentrated {k : ℕ} (W : Fin k → X.Opens) : Prop :=
  ∀ (b : ℕ) (α : Fin (b + 1) → Fin k) (a c : ℕ), c ≠ 3 →
    Subsingleton ((augFixedColumn s V a (opensInter W α)).H c)

theorem smartIncl_isQuasiIso {k : ℕ} (W : Fin k → X.Opens)
    (h : OuterConcentrated s V W) : (smartIncl s V W).IsQuasiIso := by
  apply SectionsComplex.Map.outer_isQuasiIso
  intro b α
  exact KBicomplexHom.totMap_isQuasiIso_of_col _ fun a ↦
    smartTruncIncl_col_isQuasiIso _ 3 a (fun c hc ↦ h b α a c (by omega))

theorem smartProj_isQuasiIso {k : ℕ} (W : Fin k → X.Opens)
    (h : OuterConcentrated s V W) : (smartProj s V W).IsQuasiIso := by
  apply SectionsComplex.Map.outer_isQuasiIso
  intro b α
  exact KBicomplexHom.totMap_isQuasiIso_of_col _ fun a ↦
    smartProjection_col_isQuasiIso _ 3 a (h b α a)

def outerRoofEquiv {k : ℕ} (W : Fin k → X.Opens)
    (h : OuterConcentrated s V W) (n : ℤ) :
    (outerAugComplex s V W).H n ≃ₗ[K] (outerSupportedRow s V W).H n :=
  ((smartIncl_isQuasiIso s V W h).equiv n).symm.trans
    ((smartProj_isQuasiIso s V W h).equiv n)

theorem outerRoofEquiv_incl {k : ℕ} (W : Fin k → X.Opens)
    (h : OuterConcentrated s V W) (n : ℤ) (x : (outerSmartTrunc s V W).H n) :
    outerRoofEquiv s V W h n ((smartIncl s V W).mapH n x) =
      (smartProj s V W).mapH n x := by
  change (smartProj s V W).mapH n
    (((smartIncl_isQuasiIso s V W h).equiv n).symm
      (((smartIncl_isQuasiIso s V W h).equiv n) x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem outerRoofEquiv_natural {k l : ℕ} (W : Fin k → X.Opens) (T : Fin l → X.Opens)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i))
    (hW : OuterConcentrated s V W) (hT : OuterConcentrated s V T) (n : ℤ)
    (x : (outerAugComplex s V W).H n) :
    ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap).mapH n
        (outerRoofEquiv s V W hW n x) =
      outerRoofEquiv s V T hT n ((outerAugRestriction s V W T ρ hρ).mapH n x) := by
  obtain ⟨y, rfl⟩ := ((smartIncl_isQuasiIso s V W hW) n).2 x
  have hi := LinearMap.congr_fun
    (congrArg (fun f ↦ f.mapH n) (smartIncl_natural s V W T ρ hρ)) y
  have hp := LinearMap.congr_fun
    (congrArg (fun f ↦ f.mapH n) (smartProj_natural s V W T ρ hρ)) y
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hi hp
  rw [outerRoofEquiv_incl, ← hp, ← hi, outerRoofEquiv_incl]

def smartIncl_squareMap {k : ℕ} (W : Fin k → X.Opens) (O₀ O₁ : X.Opens) :
    ((((augSections s V).trunc 3).total.restrictionSystem W).square O₀ O₁).Map
      ((outerAugSystem s V W).square O₀ O₁) :=
  (((augSections s V).incl 3).total.restrictionMap W).squareMap O₀ O₁

def smartProj_squareMap {k : ℕ} (W : Fin k → X.Opens) (O₀ O₁ : X.Opens) :
    ((((augSections s V).trunc 3).total.restrictionSystem W).square O₀ O₁).Map
      ((((augSections s V).row 3).total.restrictionSystem W).square O₀ O₁) :=
  (((augSections s V).projection 3).total.restrictionMap W).squareMap O₀ O₁

variable {Z : Scheme}

def sourceSections (iZ : Z ⟶ X) (a : ℕ) : LinearSections K X where
  obj U := deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a
  res h := deRhamSecRes (iZ ≫ s) (iZ.preimage_mono h) a
  res_id U x := LinearMap.congr_fun (deRhamSecRes_id (iZ ≫ s) (iZ ⁻¹ᵁ U) a) x
  res_comp _ _ x := deRhamSecRes_comp_apply (iZ ≫ s) _ _ a x

def sourceSectionsComplex (iZ : Z ⟶ X) : SectionsComplex K X where
  sections := sourceSections s iZ
  d a U := deRhamDiff K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a
  dd a _ x := LinearMap.congr_fun (deRhamDiff_comp_eq_zero K _ a) x
  natural a _ _ _ x := deRhamMap_diff _ a x

theorem preimageInter (iZ : Z ⟶ X) {k q : ℕ} (W : Fin k → X.Opens)
    (α : Fin (q + 1) → Fin k) :
    opensInter (fun i ↦ iZ ⁻¹ᵁ W i) α = iZ ⁻¹ᵁ opensInter W α := by
  ext x
  exact (mem_opensInter (fun i ↦ iZ ⁻¹ᵁ W i) α x).trans
    (mem_opensInter W α (iZ x)).symm

/-- Equality-of-intersections transport from the ordinary source Čech complex. -/
def sourceFamilyComparison (iZ : Z ⟶ X) {k : ℕ} (W : Fin k → X.Opens) :
    KBicomplexHom (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))
      ((sourceSectionsComplex s iZ).outer W) where
  map a _ := LinearMap.pi fun α ↦
    (deRhamSecRes (iZ ≫ s) (preimageInter iZ W α).ge a).comp (LinearMap.proj α)
  commH a _ x := funext fun _ ↦ deRhamMap_diff _ a (x _)
  commV a b x := by
    funext α
    change deRhamSecRes (iZ ≫ s) _ a
      (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val • deRhamSecRes (iZ ≫ s) _ a (x _)) =
      ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
        deRhamSecRes (iZ ≫ s) _ a (deRhamSecRes (iZ ≫ s) _ a (x _))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

/-- A normal family with strict exterior-derivative and restriction laws.
The cover and source-cover witness record the intended global application;
the family is available on smaller opens as well as on cover intersections. -/
structure CoherentNormalData (iZ : Z ⟶ X) (hZ : Nonempty (FinAffineCover Z))
    {k : ℕ} (W : Fin k → X.Opens) where
  map : ∀ a U, deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a →ₗ[K] coherentTwo s V (a + 3) U
  diff : ∀ a U x, coherentD s V (a + 3) U (map a U x) =
    map (a + 1) U (deRhamDiff K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a x)
  res : ∀ a {U T} (h : T ≤ U) x,
    map a T (deRhamSecRes (iZ ≫ s) (iZ.preimage_mono h) a x) =
      coherentRes s V (a + 3) h (map a U x)

/-- Linear insertion into the retained support row, with an explicit total index. -/
def rowInsert (B : KBicomplex K) (p n : ℕ) (hn : p + 3 = n) :
    (KBicomplexHom.colComplex B p).H 3 →ₗ[K] (cohomologyRow B 3).totObj n where
  toFun x p' c h e := by
    obtain ⟨rfl⟩ := e
    have hp : p' = p := by have := h.down; omega
    subst p'
    exact x
  map_add' x y := by
    funext p' c h e
    obtain ⟨rfl⟩ := e
    have hp : p' = p := by have := h.down; omega
    subst p'
    rfl
  map_smul' r x := by
    funext p' c h e
    obtain ⟨rfl⟩ := e
    have hp : p' = p := by have := h.down; omega
    subst p'
    rfl

theorem rowInsert_diff (B : KBicomplex K) (p n : ℕ) (hn : p + 3 = n)
    (x : (KBicomplexHom.colComplex B p).H 3) :
    (cohomologyRow B 3).totD n (rowInsert B p n hn x) =
      rowInsert B (p + 1) (n + 1) (by omega) (rowD B 3 p x) := by
  funext p' c h e
  obtain ⟨rfl⟩ := e
  have hp : p' = p + 1 := by have := h.down; omega
  subst p'
  change rowD B 3 p x + (-1 : ℤ) ^ (p + 1) • 0 = rowD B 3 p x
  rw [smul_zero, add_zero]

theorem rowInsert_natural {B C : KBicomplex K} (f : KBicomplexHom B C)
    (p n : ℕ) (hn : p + 3 = n) (x : (KBicomplexHom.colComplex B p).H 3) :
    (cohomologyRowMap f 3).totMap.f n (rowInsert B p n hn x) =
      rowInsert C p n hn ((f.colMap p).mapH 3 x) := by
  funext p' c h e
  obtain ⟨rfl⟩ := e
  have hp : p' = p := by have := h.down; omega
  subst p'
  rfl

/-- The source degree `a` indexes retained-row internal degree `6+a`. -/
def normalTarget : SectionsComplex K X where
  sections a := ((augSections s V).row 3).total.sections (6 + a)
  d a U := ((augSections s V).row 3).total.d (6 + a) U
  dd a U := ((augSections s V).row 3).total.dd (6 + a) U
  natural a := ((augSections s V).row 3).total.natural (6 + a)

def normalTargetOuter {k : ℕ} (W : Fin k → X.Opens) :
    KBicomplexHom ((normalTarget s V).outer W)
      (shiftRow (((augSections s V).row 3).total.outer W) 6) where
  map _ _ := LinearMap.id
  commH _ _ _ := rfl
  commV p q x := by
    change ((normalTarget s V).sections p).delta W q x =
      (-1 : ℤ) ^ 6 • ((normalTarget s V).sections p).delta W q x
    norm_num

attribute [local irreducible] coherentRes coherentD augCoherentEquiv rowD

namespace CoherentNormalData

variable {s V} {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable {k : ℕ} {W : Fin k → X.Opens} (D : CoherentNormalData s V iZ hZ W)

def restrict {l : ℕ} (T : Fin l → X.Opens) : CoherentNormalData s V iZ hZ T where
  map := D.map
  diff := D.diff
  res := D.res

/-- Ambient degree `a+3` and support degree 3 give internal degree `a+6`. -/
def rowSlot (a : ℕ) (U : X.Opens) :
    deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a →ₗ[K]
      (cohomologyRow (augFixedBicomplex s V U) 3).totObj (6 + a) :=
  (rowInsert (augFixedBicomplex s V U) (a + 3) (6 + a) (by omega)).comp
    ((augCoherentEquiv s V (a + 3) U).symm.toLinearMap.comp (D.map a U))

theorem rowSlot_diff (a : ℕ) (U : X.Opens)
    (x : deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a) :
    (cohomologyRow (augFixedBicomplex s V U) 3).totD (6 + a) (D.rowSlot a U x) =
      D.rowSlot (a + 1) U (deRhamDiff K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a x) := by
  change (cohomologyRow (augFixedBicomplex s V U) 3).totD (6 + a)
    (rowInsert _ (a + 3) _ (by omega) ((augCoherentEquiv s V (a + 3) U).symm (D.map a U x))) = _
  refine (rowInsert_diff (augFixedBicomplex s V U) (a + 3) (6 + a) (by omega)
    ((augCoherentEquiv s V (a + 3) U).symm (D.map a U x))).trans ?_
  apply congrArg (rowInsert (augFixedBicomplex s V U) (a + 3 + 1) (6 + (a + 1)) (by omega))
  apply (augCoherentEquiv s V (a + 3 + 1) U).injective
  have hd := LinearMap.congr_fun (augCoherentEquiv_derivative s V (a + 3) U)
    ((augCoherentEquiv s V (a + 3) U).symm (D.map a U x))
  have hu := (augCoherentEquiv s V (a + 3) U).apply_symm_apply (D.map a U x)
  have hc := congrArg (fun z : coherentTwo s V (a + 3) U ↦ coherentD s V (a + 3) U z) hu
  have ht := (augCoherentEquiv s V (a + 3 + 1) U).apply_symm_apply
    (D.map (a + 1) U (deRhamDiff K (Sec (iZ ≫ s) (iZ ⁻¹ᵁ U)) a x))
  exact hd.symm.trans (hc.trans ((D.diff a U x).trans ht.symm))

theorem rowSlot_natural (a : ℕ) {U T : X.Opens} (h : T ≤ U)
    (x : deRhamSec (iZ ≫ s) (iZ ⁻¹ᵁ U) a) :
    (cohomologyRowMap (augFixedBicomplexRes s V h) 3).totMap.f (6 + a) (D.rowSlot a U x) =
      D.rowSlot a T (deRhamSecRes (iZ ≫ s) (iZ.preimage_mono h) a x) := by
  refine (rowInsert_natural (augFixedBicomplexRes s V h) (a + 3) (6 + a) (by omega)
    ((augCoherentEquiv s V (a + 3) U).symm (D.map a U x))).trans ?_
  apply congrArg (rowInsert (augFixedBicomplex s V T) (a + 3) (6 + a) (by omega))
  apply (augCoherentEquiv s V (a + 3) T).injective
  have hr := LinearMap.congr_fun (augCoherentEquiv_restrict s V (a + 3) h)
    ((augCoherentEquiv s V (a + 3) U).symm (D.map a U x))
  have hu := (augCoherentEquiv s V (a + 3) U).apply_symm_apply (D.map a U x)
  have hc := congrArg (fun z : coherentTwo s V (a + 3) U ↦ coherentRes s V (a + 3) h z) hu
  have ht := (augCoherentEquiv s V (a + 3) T).apply_symm_apply
    (D.map a T (deRhamSecRes (iZ ≫ s) (iZ.preimage_mono h) a x))
  exact hr.symm.trans (hc.trans ((D.res a h x).symm.trans ht.symm))

def sectionsMap : SectionsComplex.Map (sourceSectionsComplex s iZ) (normalTarget s V) where
  app := D.rowSlot
  comm a U x := (D.rowSlot_diff a U x).symm
  natural a _ _ h x := (D.rowSlot_natural a h x).symm

/-- The strict outer map before extension by zero into the shifted total. -/
def outerBicomplexMap :
    KBicomplexHom ((sourceSectionsComplex s iZ).outer W) ((normalTarget s V).outer W) :=
  D.sectionsMap.outer W

def squareMap (O₀ O₁ : X.Opens) :
    (((sourceSectionsComplex s iZ).restrictionSystem W).square O₀ O₁).Map
      (((normalTarget s V).restrictionSystem W).square O₀ O₁) :=
  (D.sectionsMap.restrictionMap W).squareMap O₀ O₁

theorem outer_natural {l : ℕ} (T : Fin l → X.Opens) (ρ : Fin l → Fin k)
    (hρ : ∀ i, T i ≤ W (ρ i)) :
    ((D.restrict T).outerBicomplexMap).totMap.comp
        (((sourceSectionsComplex s iZ).outerRefinement W T ρ hρ).totMap) =
      (((normalTarget s V).outerRefinement W T ρ hρ).totMap).comp D.outerBicomplexMap.totMap :=
  D.sectionsMap.outer_natural W T ρ hρ

end CoherentNormalData

theorem outerNormalSign (a : ℕ) : (-1 : ℤ) ^ ((a + 3) + 3) = (-1 : ℤ) ^ a := by
  simpa only [Nat.add_assoc] using outerSign_shift_six a

variable {s V}

/-- A degree-six normal map into the retained support row. Here `shiftComplex`
uses the frozen convention `(shiftComplex C 6).obj n = C.obj (n+6)`. -/
def outerNormalChainMap {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
    {k : ℕ} {W : Fin k → X.Opens} (D : CoherentNormalData s V iZ hZ W) :
    KChainMap (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot
      (shiftComplex (outerSupportedRow s V W) 6) :=
  (shiftRowIncl (((augSections s V).row 3).total.outer W) 6).comp
    ((normalTargetOuter s V W).totMap.comp
      (D.outerBicomplexMap.totMap.comp (sourceFamilyComparison s iZ W).totMap))

end QcrGysinBTGlobalOuterRoof
