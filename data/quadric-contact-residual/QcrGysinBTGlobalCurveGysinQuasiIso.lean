import Proposal.QcrGysinBTGlobalCurveGysinCoherent

/-! Fixed-form-degree coefficient descent, recovered from the public building
blocks of `CechDeRham.Operations`. The double Čech argument below is adapted
from its private fixed-degree proof; it works for an affine family without
requiring that the family cover the ambient scheme.

The coefficient equivalence, concentration, derivative, right-wedge and
restriction laws are unconditional on any comparison hypothesis. The positive
normal unit is checked against the actual geometric supported fundamental
class through `affineSupportCoherentEquiv`; its geometric sign is positive.

Matrix-change descent and the coherent normal map in arbitrary degree are
left for the next file. The coefficient comparison and its unit normalization
proved here supply their inputs. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinCoherent
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal QcrGysinBTGlobalSupportEnlarge
open scoped BigOperators TensorProduct

namespace QcrGysinBTGlobalCurveGysinQuasiIso

attribute [local irreducible] deRhamMap deRhamWedge normalWedge

universe u

section AlgHelpers

private theorem smul_sum_zsmul_add {K : Type u} [CommRing K] {ι : Type*} [Fintype ι]
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type u} [AddCommGroup N] [Module K N]
    (r : K) (s : ι → ℤ) (f : ∀ i, M i →ₗ[K] N) (x y : ∀ i, M i) :
    r • ∑ i : ι, s i • f i (x i + y i) =
      r • ∑ i : ι, s i • f i (x i) + r • ∑ i : ι, s i • f i (y i) := by
  simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]

private theorem smul_sum_zsmul_smul {K : Type u} [CommRing K] {ι : Type*} [Fintype ι]
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type u} [AddCommGroup N] [Module K N]
    (r c : K) (s : ι → ℤ) (f : ∀ i, M i →ₗ[K] N) (x : ∀ i, M i) :
    r • ∑ i : ι, s i • f i (c • x i) =
      c • (r • ∑ i : ι, s i • f i (x i)) := by
  rw [smul_comm c r]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]

private theorem map_smul_sum_zsmul {K : Type u} [CommRing K] {ι : Type*} [Fintype ι]
    {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (L : M →ₗ[K] N) (r : K) (s : ι → ℤ) (f : ι → M) (g : ι → N)
    (h : ∀ i, L (f i) = g i) :
    L (r • ∑ i : ι, s i • f i) = r • ∑ i : ι, s i • g i := by
  rw [map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, h i]

private theorem map_sum_zsmul_eq {K : Type u} [CommRing K] {ι : Type*} [Fintype ι]
    {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (L : M →ₗ[K] N) (s : ι → ℤ) (f : ι → M) (g : ι → N) (h : ∀ i, L (f i) = g i) :
    L (∑ i : ι, s i • f i) = ∑ i : ι, s i • g i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, h i]

private theorem double_sum_zsmul_comm {K : Type u} [CommRing K]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M₁ : ι₁ → Type u} [∀ i, AddCommGroup (M₁ i)] [∀ i, Module K (M₁ i)]
    {M₂ : ι₂ → Type u} [∀ j, AddCommGroup (M₂ j)] [∀ j, Module K (M₂ j)]
    {N : Type u} [AddCommGroup N] [Module K N]
    (r : K) (s₁ : ι₁ → ℤ) (s₂ : ι₂ → ℤ)
    (f : ∀ i, M₁ i →ₗ[K] N) (g : ∀ i, ι₂ → M₁ i)
    (h : ∀ j, M₂ j →ₗ[K] N) (k : ι₁ → ∀ j, M₂ j)
    (heq : ∀ i j, f i (g i j) = h j (k i j)) :
    r • ∑ i : ι₁, s₁ i • f i (∑ j : ι₂, s₂ j • g i j) =
      ∑ j : ι₂, s₂ j • h j (r • ∑ i : ι₁, s₁ i • k i j) := by
  have hL : ∑ i : ι₁, s₁ i • f i (∑ j : ι₂, s₂ j • g i j) =
      ∑ i : ι₁, ∑ j : ι₂, s₁ i • s₂ j • f i (g i j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul]
  rw [hL, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm (s₂ j) r]
  congr 1
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, heq i j, smul_comm (s₂ j)]

private theorem algEquiv_symm_comp_eq {K A B C D : Type} [CommRing K]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (e₁ : A ≃ₐ[K] B) (e₂ : C ≃ₐ[K] D) (f : B →ₐ[K] D) (g : A →ₐ[K] C)
    (h : f.comp e₁.toAlgHom = e₂.toAlgHom.comp g) :
    e₂.symm.toAlgHom.comp f = g.comp e₁.symm.toAlgHom := by
  ext z
  apply e₂.injective
  have hz := AlgHom.congr_fun h (e₁.symm z)
  exact (e₂.apply_symm_apply _).trans <|
    (congrArg f (e₁.apply_symm_apply z)).symm.trans hz

private theorem geometric_unit_aux {K M₁ M₂ M₃ M₄ : Type} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] [AddCommGroup M₄] [Module K M₄]
    (e₁ : M₁ ≃ₗ[K] M₂) (e₂ : M₂ ≃ₗ[K] M₃) (g : M₄ →ₗ[K] M₂)
    {loc cls : M₁} {u v : M₄}
    (hunit : -loc = cls) (hrow : e₁ loc = g u) (hu : u = v) :
    (e₁.trans e₂).symm (-(e₂ (g v))) = cls := by
  apply (e₁.trans e₂).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, ← hunit, map_neg, map_neg, hrow, hu]

end AlgHelpers

/-- Keep coefficient module structures behind one reusable bundled object. -/
private def formsBundle (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (p : ℕ) : ModuleCat.{u} R := ModuleCat.of R (deRhamModule R A p)

private def formsMapFn {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (p : ℕ) (x : deRhamModule R A p) :
    deRhamModule R B p := deRhamMap φ p x

private def secFormRes {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) {U W : X.Opens} (h : U ≤ W) (p : ℕ) :
    formsBundle R (Sec s W) p →ₗ[R] formsBundle R (Sec s U) p := deRhamSecRes s h p

private theorem secFormRes_comp_apply {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) {U W T : X.Opens} (h : T ≤ U) (h' : U ≤ W)
    (p : ℕ) (x : formsBundle R (Sec s W) p) :
    secFormRes s h p (secFormRes s h' p x) = secFormRes s (h.trans h') p x :=
  deRhamSecRes_comp_apply s h h' p x

private theorem secFormRes_id {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens) (p : ℕ) :
    secFormRes s (le_refl U) p = LinearMap.id := deRhamSecRes_id s U p

private theorem secFormRes_cech_congr {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) {m : ℕ} (V : Fin m → X.Opens) {p q : ℕ}
    (c : cechObj s V p q) {U : X.Opens} {α β : Fin (q + 1) → Fin m}
    (hα : α = β) (hU : U ≤ opensInter V α) (hU' : U ≤ opensInter V β) :
    secFormRes s hU p (c α) = secFormRes s hU' p (c β) :=
  deRhamSecRes_cech_congr s V c hα hU hU'

private theorem secFormRes_comp_old_left {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) {U W T : X.Opens} (h : T ≤ U) (h' : U ≤ W)
    (p : ℕ) (x : formsBundle R (Sec s W) p) :
    deRhamSecRes s h p (secFormRes s h' p x) = secFormRes s (h.trans h') p x :=
  deRhamSecRes_comp_apply s h h' p x

private theorem secFormRes_comp_old_right {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) {U W T : X.Opens} (h : T ≤ U) (h' : U ≤ W)
    (p : ℕ) (x : formsBundle R (Sec s W) p) :
    secFormRes s h p (deRhamSecRes s h' p x) = secFormRes s (h.trans h') p x :=
  deRhamSecRes_comp_apply s h h' p x

private theorem secFormRes_zsmul {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) {U W : X.Opens} (h : U ≤ W) (p : ℕ)
    (n : ℤ) (x : deRhamSec s W p) :
    secFormRes s h p (n • x) = n • secFormRes s h p x :=
  map_zsmul (secFormRes s h p) n x

attribute [implicit_reducible] formsBundle secFormRes

private theorem mkH_congr {R : Type u} [CommRing R] (C : KComplex.{u, u} R) (n : ℤ)
    {x y : C.obj n} {hx : C.d n x = 0} {hy : C.d n y = 0} (h : x = y) :
    C.mkH n x hx = C.mkH n y hy := congrArg Submodule.Quotient.mk (Subtype.ext h)

section Pure

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K)) {m : ℕ}

private theorem altDV_mem (V : Fin m → X.Opens) (p q : ℕ)
    (c : cechAltSubmodule sX V p q) :
    cechDiff sX V p q c.1 ∈ cechAltSubmodule sX V p (q + 1) := by
  have he : cechAltProj sX V p (q + 1) (cechDiff sX V p q c.1) = cechDiff sX V p q c.1 :=
    (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX V p q) c.1).trans <|
      congrArg (cechDiff sX V p q) (cechAltProj_of_isAlt sX V p q c.1 c.2)
  exact he ▸ cechAltProj_isAlt sX V p (q + 1) (cechDiff sX V p q c.1)

private def altDV (V : Fin m → X.Opens) (p q : ℕ) :
    cechAltSubmodule sX V p q →ₗ[K] cechAltSubmodule sX V p (q + 1) :=
  (cechDiff sX V p q).restrict fun _ hc => altDV_mem sX V p q ⟨_, hc⟩

private theorem altDV_sq (V : Fin m → X.Opens) (p q : ℕ) :
    (altDV sX V p (q + 1)).comp (altDV sX V p q) = 0 :=
  LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun (cechDiff_comp_cechDiff sX V p q) c.1)

/-- Pure alternating Čech complex `C•_alt(U, Ω^p)` in fixed form degree `p`. -/
def cechAltPureComplex (V : Fin m → X.Opens) (p : ℕ) : KComplex.{u, u} K :=
  KComplex.ofNat (fun q => cechAltSubmodule sX V p q)
    (fun q => (altDV sX V) p q)
    (fun q => (altDV_sq sX V) p q)

def cechAltPureIncl (V : Fin m → X.Opens) (p : ℕ) :
    KChainMap (cechAltPureComplex sX V p) (cechCohomComplex sX V p) where
  f := fun n => match n with
    | Int.ofNat q => (cechAltSubmodule sX V p q).subtype
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat _ => LinearMap.ext fun _ => rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

def cechAltPureRetract (V : Fin m → X.Opens) (p : ℕ) :
    KChainMap (cechCohomComplex sX V p) (cechAltPureComplex sX V p) where
  f := fun n => match n with
    | Int.ofNat q => (cechAltProj sX V p q).codRestrict (cechAltSubmodule sX V p q)
        (cechAltProj_isAlt sX V p q)
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat q => LinearMap.ext fun c => Subtype.ext
        (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX V p q) c).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (map_zero (cechAltProj sX V p 0)).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma cechAltPureRetract_comp_incl (V : Fin m → X.Opens) (p : ℕ) :
    (cechAltPureRetract sX V p).comp (cechAltPureIncl sX V p) =
      KChainMap.id (cechAltPureComplex sX V p) := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat q =>
    exact LinearMap.ext fun c => Subtype.ext (cechAltProj_of_isAlt sX V p q c.1 c.2)

/-- Antisymmetrization along the first (`α`) index on `pureDoubleCechObj sX V V p a b`. -/
private def pureDoubleAltProj (V : Fin m → X.Opens) (p a b : ℕ) :
    pureDoubleCechObj sX V V p a b →ₗ[K] pureDoubleCechObj sX V V p a b where
  toFun c α β :=
    (((a + 1).factorial : K)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        secFormRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c (α ∘ σ) β)
  map_add' c₁ c₂ := funext fun α => funext fun β =>
    smul_sum_zsmul_add (((a + 1).factorial : K)⁻¹) (fun σ => (Equiv.Perm.sign σ : ℤ))
      (fun σ => secFormRes sX (inf_le_inf_right (opensInter V β)
        (le_of_eq (opensInter_comp_perm V α σ).symm)) p)
      (fun σ => c₁ (α ∘ σ) β) (fun σ => c₂ (α ∘ σ) β)
  map_smul' r c := funext fun α => funext fun β =>
    smul_sum_zsmul_smul (((a + 1).factorial : K)⁻¹) r (fun σ => (Equiv.Perm.sign σ : ℤ))
      (fun σ => secFormRes sX (inf_le_inf_right (opensInter V β)
        (le_of_eq (opensInter_comp_perm V α σ).symm)) p)
      (fun σ => c (α ∘ σ) β)

omit [CharZero K] in
private lemma pureDoubleAltProj_eq_row (V : Fin m → X.Opens) (p a b : ℕ)
    (c : pureDoubleCechObj sX V V p a b)
    (α : Fin (a + 1) → Fin m) (β : Fin (b + 1) → Fin m) :
    secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
        (pureDoubleAltProj sX V p a b c α β) =
      cechAltProj sX (fun i => V i ⊓ opensInter V β) p a
        (fun α' => secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
          (c α' β)) α :=
  map_smul_sum_zsmul
    (secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p)
    (((a + 1).factorial : K)⁻¹) (fun σ => (Equiv.Perm.sign σ : ℤ)) _ _
    fun σ => (secFormRes_comp_apply sX _ _ p (c (α ∘ σ) β)).trans
      (secFormRes_comp_apply sX _ _ p (c (α ∘ σ) β)).symm

private lemma pureDoubleAltProj_comm_dH (V : Fin m → X.Opens) (p a b : ℕ)
    (c : pureDoubleCechObj sX V V p a b) :
    pureDoubleAltProj sX V p (a + 1) b (pureDoubleCechDH sX V V p a b c) =
      pureDoubleCechDH sX V V p a b (pureDoubleAltProj sX V p a b c) := by
  funext α β
  let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter V β
  let cβ : cechObj sX rowFam p a := fun α' =>
    secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p (c α' β)
  have htr := congrArg
    (secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p)
    (congrFun (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX rowFam p a) cβ) α)
  have hdh : cechDiff sX rowFam p a cβ = fun α' =>
      secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
        (pureDoubleCechDH sX V V p a b c α' β) :=
    funext fun α' => (map_sum_zsmul_eq
      (secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p)
      (fun i : Fin (a + 2) => (-1 : ℤ) ^ i.1) _ _ fun i =>
        (secFormRes_comp_apply sX _ _ p (c (α' ∘ i.succAbove) β)).trans
          (secFormRes_comp_apply sX _ _ p (c (α' ∘ i.succAbove) β)).symm).symm
  have hL : secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
      (cechAltProj sX rowFam p (a + 1) (cechDiff sX rowFam p a cβ) α) =
      pureDoubleAltProj sX V p (a + 1) b (pureDoubleCechDH sX V V p a b c) α β :=
    (congrArg (fun g => secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
        (cechAltProj sX rowFam p (a + 1) g α)) hdh).trans <|
      (congrArg (secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p)
        (pureDoubleAltProj_eq_row sX V p (a + 1) b (pureDoubleCechDH sX V V p a b c) α β).symm).trans <|
        (secFormRes_comp_apply sX _ _ p _).trans (LinearMap.congr_fun (secFormRes_id sX _ p) _)
  have halt : cechAltProj sX rowFam p a cβ = fun α' =>
      secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
        (pureDoubleAltProj sX V p a b c α' β) :=
    funext fun α' => (pureDoubleAltProj_eq_row sX V p a b c α' β).symm
  have hR : secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
      (cechDiff sX rowFam p a (cechAltProj sX rowFam p a cβ) α) =
      pureDoubleCechDH sX V V p a b (pureDoubleAltProj sX V p a b c) α β :=
    (congrArg (fun g => secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
        (cechDiff sX rowFam p a g α)) halt).trans <|
      map_sum_zsmul_eq
        (secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p)
        (fun i : Fin (a + 2) => (-1 : ℤ) ^ i.1) _ _ fun i =>
          (secFormRes_comp_apply sX _ _ p _).trans (secFormRes_comp_apply sX _ _ p _)
  exact hL.symm.trans (htr.trans hR)

omit [CharZero K] in
private lemma pureDoubleAltProj_comm_dV (V : Fin m → X.Opens) (p a b : ℕ)
    (c : pureDoubleCechObj sX V V p a b) :
    pureDoubleAltProj sX V p a (b + 1) (pureDoubleCechDV sX V V p a b c) =
      pureDoubleCechDV sX V V p a b (pureDoubleAltProj sX V p a b c) :=
  funext fun α => funext fun β =>
    double_sum_zsmul_comm (((a + 1).factorial : K)⁻¹)
      (fun σ : Equiv.Perm (Fin (a + 1)) => (Equiv.Perm.sign σ : ℤ))
      (fun j : Fin (b + 2) => (-1 : ℤ) ^ j.1)
      (fun σ => secFormRes sX (inf_le_inf_right (opensInter V β)
        (le_of_eq (opensInter_comp_perm V α σ).symm)) p)
      (fun σ j => secFormRes sX
        (inf_le_inf_left (opensInter V (α ∘ σ)) (opensInter_le_face V β j)) p
        (c (α ∘ σ) (β ∘ j.succAbove)))
      (fun j => secFormRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p)
      (fun σ j => secFormRes sX (inf_le_inf_right (opensInter V (β ∘ j.succAbove))
        (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c (α ∘ σ) (β ∘ j.succAbove)))
      fun σ j => (secFormRes_comp_apply sX _ _ p (c (α ∘ σ) (β ∘ j.succAbove))).trans
        (secFormRes_comp_apply sX _ _ p (c (α ∘ σ) (β ∘ j.succAbove))).symm

private lemma isQuasiIso_of_comp_eq {K' : Type u} [CommRing K']
    {A B C : KComplex.{u, u} K'} {f : KChainMap A B} {g : KChainMap B C} {h : KChainMap A C}
    (hcomp : g.comp f = h) (hf : f.IsQuasiIso) (hh : h.IsQuasiIso) : g.IsQuasiIso := fun n => by
  have hlin : (g.mapH n).comp (f.mapH n) = h.mapH n :=
    (KChainMap.mapH_comp g f n).symm.trans (congrArg (fun φ => φ.mapH n) hcomp)
  have hfun : (g.mapH n : _ → _) ∘ (f.mapH n : _ → _) = (h.mapH n : _ → _) :=
    funext fun x => LinearMap.congr_fun hlin x
  exact (Function.Bijective.of_comp_iff (g.mapH n) (hf n)).mp (hfun ▸ hh n)

omit [CharZero K] in
private theorem selfColExact [X.IsSeparated] (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (p : ℕ) : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
    CechAugExact sX (fun j => opensInter V α ⊓ V j) (opensInter V α) (fun _ => inf_le_left) p := by
  have interAffine : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m),
      IsAffineOpen (opensInter V α) := fun α => IsAffineOpen.iInf fun i => hV (α i)
  intro a α
  have hcov : ⨆ j : Fin m, (opensInter V α ⊓ V j) = opensInter V α :=
    le_antisymm (iSup_le fun _ => inf_le_left)
      (le_inf le_rfl ((opensInter_le V α 0).trans (le_iSup V (α 0))) |>.trans <| by
        intro x ⟨hx, hU⟩
        change x ∈ iSup V at hU
        rw [Opens.mem_iSup] at hU ⊢
        obtain ⟨j, hj⟩ := hU
        exact ⟨j, hx, hj⟩)
  exact cechAugExact_of_affine sX (interAffine α) (fun j => opensInter V α ⊓ V j)
    (fun j => (interAffine α).inf (hV j)) hcov p

omit [CharZero K] in
private theorem selfRowExact [X.IsSeparated] (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (p : ℕ) : ∀ (b : ℕ) (β : Fin (b + 1) → Fin m),
    CechAugExact sX (fun i => V i ⊓ opensInter V β) (opensInter V β) (fun _ => inf_le_right) p := by
  have interAffine : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m),
      IsAffineOpen (opensInter V α) := fun α => IsAffineOpen.iInf fun i => hV (α i)
  intro b β
  have hcov : ⨆ i : Fin m, (V i ⊓ opensInter V β) = opensInter V β :=
    le_antisymm (iSup_le fun _ => inf_le_right)
      (le_inf ((opensInter_le V β 0).trans (le_iSup V (β 0))) le_rfl |>.trans <| by
        intro x ⟨hU, hx⟩
        change x ∈ iSup V at hU
        rw [Opens.mem_iSup] at hU ⊢
        obtain ⟨i, hi⟩ := hU
        exact ⟨i, hi, hx⟩)
  exact cechAugExact_of_affine sX (interAffine β) (fun i => V i ⊓ opensInter V β)
    (fun i => (hV i).inf (interAffine β)) hcov p

private def pureDoubleAltHom (V : Fin m → X.Opens) (p : ℕ) :
    KBicomplexHom (pureDoubleCech sX V V p) (pureDoubleCech sX V V p) where
  map a b := pureDoubleAltProj sX V p a b
  commH := pureDoubleAltProj_comm_dH sX V p
  commV := pureDoubleAltProj_comm_dV sX V p

omit [CharZero K] in
private theorem pureDoubleAltProj_zero (V : Fin m → X.Opens) (p b : ℕ)
    (c : pureDoubleCechObj sX V V p 0 b) : pureDoubleAltProj sX V p 0 b c = c := by
  funext α β
  have h3 := (pureDoubleAltProj_eq_row sX V p 0 b c α β).trans <|
    congrFun (cechAltProj_zero_eq_id sX (fun i => V i ⊓ opensInter V β) p
      (fun α' => secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p (c α' β))) α
  have h2 := congrArg (secFormRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p) h3
  exact (LinearMap.congr_fun (secFormRes_id sX _ p) _).symm.trans <|
    (secFormRes_comp_apply sX _ _ p _).symm.trans <|
      h2.trans <| (secFormRes_comp_apply sX _ _ p _).trans (LinearMap.congr_fun (secFormRes_id sX _ p) _)

omit [CharZero K] in
private theorem pureDoubleAltProj_aug (V : Fin m → X.Opens) (p a : ℕ)
    (c : cechObj sX V p a) :
    pureDoubleAltProj sX V p a 0 (pureDoubleCechAugV sX V V p a c) =
      pureDoubleCechAugV sX V V p a (cechAltProj sX V p a c) :=
  funext fun α => funext fun β =>
    (map_smul_sum_zsmul (secFormRes sX (inf_le_left : opensInter V α ⊓ opensInter V β ≤ opensInter V α) p)
      (((a + 1).factorial : K)⁻¹) (fun σ => (Equiv.Perm.sign σ : ℤ)) _ _
      fun σ => (secFormRes_comp_apply sX _ _ p (c (α ∘ σ))).trans
        (secFormRes_comp_apply sX _ _ p (c (α ∘ σ))).symm).symm

private theorem pureDoubleAltHom_col (V : Fin m → X.Opens) (p : ℕ) :
    (pureDoubleAltHom sX V p).totMap.comp (pureDoubleCechColMap sX V V p) =
      (pureDoubleCechColMap sX V V p).comp
        ((cechAltPureIncl sX V p).comp (cechAltPureRetract sX V p)) := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat n =>
    refine LinearMap.ext fun c => funext fun a => funext fun b => funext fun h => ?_
    cases b with
    | zero =>
      have ha : n = a := (Nat.add_zero a).symm.trans h.down |>.symm
      subst n
      exact pureDoubleAltProj_aug sX V p a c
    | succ b => exact map_zero (pureDoubleAltProj sX V p a (b + 1))

private theorem pureDoubleAltHom_row (V : Fin m → X.Opens) (p : ℕ) :
    (pureDoubleAltHom sX V p).totMap.comp (pureDoubleCechRowMap sX V V p) =
      pureDoubleCechRowMap sX V V p := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat n =>
    refine LinearMap.ext fun c => funext fun a => funext fun b => funext fun h => ?_
    cases a with
    | zero =>
      have hb : b = n := (Nat.zero_add b).symm.trans h.down
      subst n
      exact pureDoubleAltProj_zero sX V p b
        ((pureDoubleCechRowMap sX V V p).f (Int.ofNat b) c 0 b ⟨Nat.zero_add b⟩)
    | succ a =>
      change pureDoubleAltProj sX V p (a + 1) b ((-1 : ℤ) ^ ((a + 1) * b) • 0) =
        (-1 : ℤ) ^ ((a + 1) * b) • 0
      rw [smul_zero, map_zero]

/-- Pure fixed-degree alternating inclusion, for any finite affine family.
The double projector fixes the row augmentation, so it is the identity on
cohomology. The column augmentation then identifies ordinary cohomology with
its alternating direct summand. -/
theorem cechAltPureIncl_isQuasiIso [X.IsSeparated] (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (p : ℕ) :
    (cechAltPureIncl sX V p).IsQuasiIso := by
  have hcol := pureDoubleCechColMap_isQuasiIso sX V V p (selfColExact sX V hV p)
  have hrow := pureDoubleCechRowMap_isQuasiIso sX V V p (selfRowExact sX V hV p)
  intro n
  have hc := (KChainMap.mapH_comp _ _ n).symm.trans <|
    (congrArg (fun f => f.mapH n) (pureDoubleAltHom_col sX V p)).trans <|
      (KChainMap.mapH_comp _ _ n).trans (congrArg _ (KChainMap.mapH_comp _ _ n))
  have hr := (KChainMap.mapH_comp _ _ n).symm.trans (congrArg (fun f => f.mapH n) (pureDoubleAltHom_row sX V p))
  have hQ : ∀ z, (pureDoubleAltHom sX V p).totMap.mapH n z = z := fun z => by
    obtain ⟨x, rfl⟩ := (hrow n).2 z
    exact LinearMap.congr_fun hr x
  have hP : ∀ x, (cechAltPureIncl sX V p).mapH n ((cechAltPureRetract sX V p).mapH n x) = x := fun x =>
    (hcol n).1 ((LinearMap.congr_fun hc x).symm.trans (hQ _))
  have hi := (KChainMap.mapH_comp _ _ n).symm.trans <|
    (congrArg (fun f => f.mapH n) (cechAltPureRetract_comp_incl sX V p)).trans (KChainMap.mapH_id _ n)
  exact ⟨fun x y hxy => (LinearMap.congr_fun hi x).symm.trans
      ((congrArg ((cechAltPureRetract sX V p).mapH n) hxy).trans (LinearMap.congr_fun hi y)),
    fun x => ⟨(cechAltPureRetract sX V p).mapH n x, hP x⟩⟩

theorem cechAltPureRetract_isQuasiIso [X.IsSeparated] (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (p : ℕ) :
    (cechAltPureRetract sX V p).IsQuasiIso :=
  isQuasiIso_of_comp_eq (cechAltPureRetract_comp_incl sX V p)
    (cechAltPureIncl_isQuasiIso sX V hV p) (fun n => by
      rw [KChainMap.mapH_id]; exact Function.bijective_id)

end Pure

private theorem deRhamMap_algEquiv_apply_symm {K A B : Type} [CommRing K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) (p : ℕ) (x : deRhamModule K B p) :
    formsMapFn e.toAlgHom p (formsMapFn e.symm.toAlgHom p x) = x :=
  (formsEquiv e p).apply_symm_apply x

private theorem deRhamMap_algEquiv_symm_apply {K A B : Type} [CommRing K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) (p : ℕ) (x : deRhamModule K A p) :
    formsMapFn e.symm.toAlgHom p (formsMapFn e.toAlgHom p x) = x :=
  (formsEquiv e p).symm_apply_apply x

section Principal

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin c → Sec s W)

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
    (sortedEmbOfInj γ hγ : Fin (q + 1) → Fin c) ∘ sortedPermOfInj γ hγ = γ :=
  funext fun k => congrArg Subtype.val ((sortedEmbEquiv γ hγ).apply_symm_apply (sortedInjEquiv γ hγ k))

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
    exact h1.trans (congrFun (sortedEmbOfInj_comp_perm γ hγ) (τ k)).symm)

omit [CharZero K] in
private lemma opensInter_eq_sortedEmb {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) :
    opensInter (basicOpenFam s t) γ =
      opensInter (basicOpenFam s t) (sortedEmbOfInj γ hγ) := by
  have hcomp := sortedEmbOfInj_comp_perm γ hγ
  have h1 := opensInter_comp_perm (basicOpenFam s t) (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)
  rwa [hcomp] at h1

/-- Extend an ordered-embedding cochain `g : algCechDeRhamObj K t p (q + 1)` to an alternating
Čech cochain on `basicOpenSubFam s t`. -/
private def cechAltOfOrd (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    cechObj s (basicOpenFam s t) p q := fun γ =>
  if hγ : Function.Injective γ then
    (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
      secFormRes s (le_of_eq (opensInter_eq_sortedEmb s t γ hγ)) p
        (formsMapFn (localizationToIntersection s hW t (sortedEmbOfInj γ hγ)).toAlgHom p (g (sortedEmbOfInj γ hγ)))
  else 0

omit [CharZero K] in
private lemma cechAltOfOrd_isAlt (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    IsAltCech s (basicOpenFam s t) (cechAltOfOrd s hW t p q g) := by
  refine ⟨fun γ hni => dite_eq_right hni, fun γ τ => ?_⟩
  by_cases hγ : Function.Injective γ
  · have hγτ : Function.Injective (γ ∘ τ) := hγ.comp τ.injective
    have hL : cechAltOfOrd s hW t p q g (γ ∘ τ) = _ := dite_eq_left hγτ
    have hR : cechAltOfOrd s hW t p q g γ = _ := dite_eq_left hγ
    refine hL.trans <| Eq.trans ?_ (congrArg (fun z => (Equiv.Perm.sign τ : ℤ) • deRhamSecRes s _ p z) hR).symm
    have hsign : (Equiv.Perm.sign (sortedPermOfInj (γ ∘ τ) hγτ) : ℤ) =
        (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) := by
      rw [sortedPermOfInj_comp_right, map_mul, Units.val_mul, mul_comm]
    have haux : ∀ (α₁ α₂ : Fin (q + 1) ↪o Fin c), α₁ = α₂ →
        ∀ (p1 : opensInter (basicOpenFam s t) (γ ∘ τ) ≤ opensInter (basicOpenFam s t) α₁)
          (p2 : opensInter (basicOpenFam s t) (γ ∘ τ) ≤ opensInter (basicOpenFam s t) α₂),
        secFormRes s p1 p (formsMapFn (localizationToIntersection s hW t α₁).toAlgHom p (g α₁)) =
        secFormRes s p2 p (formsMapFn (localizationToIntersection s hW t α₂).toAlgHom p (g α₂)) := by
      rintro _ _ rfl _ _; rfl
    have hle2 : opensInter (basicOpenFam s t) (γ ∘ τ) ≤ opensInter (basicOpenFam s t) (sortedEmbOfInj γ hγ) :=
      (le_of_eq (opensInter_comp_perm (basicOpenFam s t) γ τ)).trans (le_of_eq (opensInter_eq_sortedEmb s t γ hγ))
    refine (congrArg₂ (· • ·) hsign
      (haux _ _ (sortedEmbOfInj_comp_right γ hγ τ) _ hle2)).trans ?_
    exact (mul_smul _ _ _).trans <| congrArg ((Equiv.Perm.sign τ : ℤ) • ·) <|
      (congrArg ((Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) • ·)
        (secFormRes_comp_old_left s _ _ p _).symm).trans (map_zsmul _ _ _).symm
  · have hγτ : ¬ Function.Injective (γ ∘ τ) := fun h => hγ (fun i j hij =>
      τ.symm.injective (h (a₁ := τ.symm i) (a₂ := τ.symm j) (by simpa using hij)))
    have hR : cechAltOfOrd s hW t p q g γ = 0 := dite_eq_right hγ
    exact (dite_eq_right hγτ).trans <|
      (smul_zero _).symm.trans <|
        congrArg ((Equiv.Perm.sign τ : ℤ) • ·)
          ((map_zero _).symm.trans (congrArg _ hR.symm))

omit [CharZero K] in
private theorem principalAlt_left (p q : ℕ)
    (c : cechAltSubmodule s (basicOpenFam s t) p q) :
    cechAltOfOrd s hW t p q (principalCoefficientRestriction s hW t p q c.1) = c.1 := by
  funext γ
  by_cases hγ : Function.Injective γ
  · refine (dite_eq_left hγ).trans ?_
    have hinv := deRhamMap_algEquiv_apply_symm
      (localizationToIntersection s hW t (sortedEmbOfInj γ hγ)) p (c.1 (sortedEmbOfInj γ hγ))
    refine (congrArg (fun w => (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
      secFormRes s (le_of_eq (opensInter_eq_sortedEmb s t γ hγ)) p w) hinv).trans ?_
    have hcomp := sortedEmbOfInj_comp_perm γ hγ
    have hcongr := (secFormRes_cech_congr s (basicOpenFam s t) c.1 hcomp
      (le_refl _) (le_of_eq (by rw [hcomp]))).symm.trans
      (LinearMap.congr_fun (secFormRes_id s _ p) (c.1 _))
    have hstep := congrArg (secFormRes s (le_of_eq (by rw [hcomp])) p)
      ((c.2.2 (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)).symm.trans hcongr.symm)
    exact (congrArg ((Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) • ·)
      (secFormRes_comp_old_right s _ _ p _).symm).trans <|
      ((secFormRes_zsmul s _ p _ _).symm.trans hstep).trans <|
      (secFormRes_comp_apply s _ _ p _).trans (LinearMap.congr_fun (secFormRes_id s _ p) _)
  · exact (dite_eq_right hγ).trans (c.2.1 γ hγ).symm

omit [CharZero K] in
private theorem principalAlt_right (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    principalCoefficientRestriction s hW t p q (cechAltOfOrd s hW t p q g) = g := by
  funext α
  have h1 : cechAltOfOrd s hW t p q g α =
      secFormRes s (le_of_eq (opensInter_eq_sortedEmb s t α α.injective)) p
        (formsMapFn (localizationToIntersection s hW t (sortedEmbOfInj (α : Fin (q + 1) → Fin c) α.injective)).toAlgHom p
          (g (sortedEmbOfInj (α : Fin (q + 1) → Fin c) α.injective))) :=
    (dite_eq_left α.injective).trans <|
      (congrArg (fun u : ℤ => u • _) (by rw [sortedPermOfInj_of_ordEmb, map_one, Units.val_one])).trans
        (one_zsmul _)
  have haux : ∀ (α₁ : Fin (q + 1) ↪o Fin c), α₁ = α →
      ∀ (hle : opensInter (basicOpenFam s t) α ≤ opensInter (basicOpenFam s t) α₁),
      formsMapFn (localizationToIntersection s hW t α).symm.toAlgHom p
        (secFormRes s hle p (formsMapFn (localizationToIntersection s hW t α₁).toAlgHom p (g α₁))) = g α := by
    rintro α₁ rfl hle
    exact (congrArg _ (LinearMap.congr_fun (secFormRes_id s _ p) _)).trans
      (deRhamMap_algEquiv_symm_apply (localizationToIntersection s hW t α₁) p (g α₁))
  exact (congrArg (formsMapFn (localizationToIntersection s hW t α).symm.toAlgHom p) h1).trans
    (haux _ (sortedEmbOfInj_of_ordEmb α) _)

/-- Ordered restriction is an isomorphism on the alternating subcomplex. -/
theorem principalCechToOrdered_isQuasiIso [X.IsSeparated] (p : ℕ) :
    (principalCechToOrdered s hW t p).IsQuasiIso := by
  have hi := cechAltPureIncl_isQuasiIso s (basicOpenFam s t)
    (fun i => hW.basicOpen (secToΓ s W (t i))) p
  apply isQuasiIso_of_comp_eq (g := principalCechToOrdered s hW t p)
    (f := cechAltPureIncl s (basicOpenFam s t) p) rfl hi
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  cases n with
  | ofNat q =>
    exact ⟨fun x y hxy => Subtype.ext <|
        (principalAlt_left s hW t p q x).symm.trans <|
          (congrArg (cechAltOfOrd s hW t p q) hxy).trans (principalAlt_left s hW t p q y),
      fun g => ⟨⟨cechAltOfOrd s hW t p q g, cechAltOfOrd_isAlt s hW t p q g⟩,
        principalAlt_right s hW t p q g⟩⟩
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

end Principal

section Augmentation

attribute [local irreducible] KComplex.boundariesInCycles

variable {K : Type} [CommRing K]

private theorem qis_of_cycles {A B : KComplex K} (f : KChainMap A B)
    (hinj : ∀ n x (_hx : A.d n x = 0),
      f.f n x ∈ B.boundaries n → x ∈ A.boundaries n)
    (hsurj : ∀ n y, B.d n y = 0 → ∃ x, ∃ _hx : A.d n x = 0,
      f.f n x - y ∈ B.boundaries n) : f.IsQuasiIso := by
  intro n
  constructor
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    apply (A.mkH_eq_mkH_iff n x.1 y.1 x.2 y.2).mpr
    have hfx : f.f n x.1 - f.f n y.1 ∈ B.boundaries n :=
      (B.mkH_eq_mkH_iff n _ _ _ _).mp hxy
    apply hinj n (x.1 - y.1)
      (by rw [map_sub, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, sub_self])
    rw [map_sub]
    exact hfx
  · intro z
    induction z using Submodule.Quotient.induction_on with | H y =>
    obtain ⟨x, hx, hxy⟩ := hsurj n y.1 y.2
    exact ⟨A.mkH n x hx, (B.mkH_eq_mkH_iff n _ _ _ _).mpr hxy⟩

private theorem qis_detect_boundary {A B : KComplex K} {f : KChainMap A B}
    (hf : f.IsQuasiIso) (n : ℤ) (x : A.obj n) (hx : A.d n x = 0)
    (hfx : f.f n x ∈ B.boundaries n) : x ∈ A.boundaries n :=
  (A.mkH_eq_zero_iff n x hx).mp <| (hf n).1 <|
    ((B.mkH_eq_zero_iff n _ _).mpr hfx).trans (map_zero _).symm

private theorem qis_lift_cycle {A B : KComplex K} {f : KChainMap A B}
    (hf : f.IsQuasiIso) (n : ℤ) (y : B.obj n) (hy : B.d n y = 0) :
    ∃ x, ∃ _hx : A.d n x = 0, f.f n x - y ∈ B.boundaries n := by
  obtain ⟨x, hx⟩ := (hf n).2 (B.mkH n y hy)
  induction x using Submodule.Quotient.induction_on with | H x =>
  exact ⟨x.1, x.2, (B.mkH_eq_mkH_iff n _ _ _ _).mp hx⟩

private def tailColumn (B : KBicomplex K) (p : ℕ) : KComplex K :=
  KComplex.ofNat (fun q => B.obj p (q + 1)) (fun q => B.dV p (q + 1))
    (fun q => B.dV_dV p (q + 1))

private def tailColumnMap {B C : KBicomplex K} (f : KBicomplexHom B C) (p : ℕ) :
    KChainMap (tailColumn B p) (tailColumn C p) where
  f n := match n with
    | .ofNat q => f.map p (q + 1)
    | .negSucc _ => 0
  comm n := match n with
    | .ofNat q => LinearMap.ext fun x => (f.commV p (q + 1) x).symm
    | .negSucc 0 => LinearMap.ext fun _ => (map_zero _).symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private theorem tailColumnMap_isQuasiIso_of_factor {B C : KBicomplex K}
    (f : KBicomplexHom B C) (p : ℕ) {A' B' : KComplex K}
    (eA : KChainMap (tailColumn B p) A') (heA : eA.IsQuasiIso)
    (g : KChainMap A' B') (hg : g.IsQuasiIso)
    (eB : KChainMap B' (tailColumn C p)) (heB : eB.IsQuasiIso)
    (hcomm : ∀ q (x : B.obj p (q + 1)), f.map p (q + 1) x = eB.f q (g.f q (eA.f q x))) :
    (tailColumnMap f p).IsQuasiIso := by
  have he : tailColumnMap f p = eB.comp (g.comp eA) := by
    apply KChainMap.ext
    intro n
    cases n with
    | ofNat q => exact LinearMap.ext (hcomm q)
    | negSucc _ => exact LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _
  rw [he]
  exact heB.comp (hg.comp heA)

private theorem boundary_zero (B : KBicomplex K) (p : ℕ)
    {x : B.obj p 0} (hx : x ∈ (KBicomplexHom.colComplex B p).boundaries 0) : x = 0 := by
  obtain ⟨y, hy⟩ := hx
  exact hy.symm

private theorem tail_boundary_zero (B : KBicomplex K) (p : ℕ)
    {x : B.obj p 1} (hx : x ∈ (tailColumn B p).boundaries 0) : x = 0 := by
  obtain ⟨y, hy⟩ := hx
  exact hy.symm

private theorem tail_boundary_to_column (B : KBicomplex K) (p q : ℕ)
    {x : B.obj p (q + 1)} (hx : x ∈ (tailColumn B p).boundaries q) :
    x ∈ (KBicomplexHom.colComplex B p).boundaries (Int.ofNat (q + 1)) := by
  cases q with
  | zero => rw [tail_boundary_zero B p hx]; exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨y, hy⟩ := ((tailColumn B p).mem_boundaries_succ_iff (q : ℤ) x).mp hx
    exact ((KBicomplexHom.colComplex B p).mem_boundaries_succ_iff (q + 1 : ℕ) x).mpr ⟨y, hy⟩

/-- A comparison of augmented columns is a quasi-isomorphism if its tail is,
and its augmentation and first coefficient maps are respectively bijective
and injective. -/
private theorem colMap_qis_of_tail {B C : KBicomplex K} (f : KBicomplexHom B C) (p : ℕ)
    (h0 : Function.Bijective (f.map p 0)) (h1 : Function.Injective (f.map p 1))
    (htail : (tailColumnMap f p).IsQuasiIso) : (f.colMap p).IsQuasiIso := by
  apply qis_of_cycles
  · intro n x hx hfx
    cases n with
    | negSucc _ =>
      have hz : x = 0 := Subsingleton.elim (α := PUnit) _ _
      rw [hz]; exact Submodule.zero_mem _
    | ofNat n =>
      cases n with
      | zero =>
        have hz : x = 0 := h0.1 ((boundary_zero C p hfx).trans (map_zero _).symm)
        rw [hz]; exact Submodule.zero_mem _
      | succ q =>
        change B.obj p (q + 1) at x
        cases q with
        | zero =>
          obtain ⟨b, hb⟩ := ((KBicomplexHom.colComplex C p).mem_boundaries_succ_iff 0 _).mp hfx
          obtain ⟨a, ha⟩ := h0.2 b
          have hcycle : B.dV p 1 (x - B.dV p 0 a) = 0 := by
            rw [map_sub, B.dV_dV_apply, sub_zero]; exact hx
          have hmap : (tailColumnMap f p).f 0 (x - B.dV p 0 a) = 0 := by
            change f.map p 1 (x - B.dV p 0 a) = 0
            rw [map_sub, f.commV, ha]
            exact sub_eq_zero.mpr hb.symm
          have hz := tail_boundary_zero B p
            (qis_detect_boundary htail 0 _ hcycle (hmap ▸ Submodule.zero_mem _))
          exact ((KBicomplexHom.colComplex B p).mem_boundaries_succ_iff 0 _).mpr
            ⟨a, (sub_eq_zero.mp hz).symm⟩
        | succ q =>
          obtain ⟨y, hy⟩ := ((KBicomplexHom.colComplex C p).mem_boundaries_succ_iff
            (q + 1 : ℕ) _).mp hfx
          exact tail_boundary_to_column B p (q + 1)
            (qis_detect_boundary htail (Int.ofNat (q + 1)) x hx
              (((tailColumn C p).mem_boundaries_succ_iff (q : ℤ) _).mpr ⟨y, hy⟩))
  · intro n y hy
    cases n with
    | negSucc _ => exact ⟨0, rfl, Submodule.zero_mem _⟩
    | ofNat n =>
      cases n with
      | zero =>
        obtain ⟨x, hx⟩ := h0.2 y
        have hc : B.dV p 0 x = 0 := h1 ((f.commV p 0 x).trans (hx.symm ▸ hy.trans (map_zero _).symm))
        exact ⟨x, hc, (sub_eq_zero.mpr hx).symm ▸ Submodule.zero_mem _⟩
      | succ q =>
        obtain ⟨x, hx, hxy⟩ := qis_lift_cycle htail q y hy
        exact ⟨x, hx, tail_boundary_to_column C p q hxy⟩

private def liftH2 {N : Type} [AddCommGroup N] [Module K N] (C : KComplex K)
    (f : C.obj 2 →ₗ[K] N) (hf : ∀ x : C.obj 2, x ∈ C.boundaries 2 → f x = 0) :
    C.H 2 →ₗ[K] N :=
  Submodule.liftQ (C.boundariesInCycles 2) (f.comp (C.cycles 2).subtype) fun x hx =>
    LinearMap.mem_ker.mpr (hf x.1 ((KComplex.mkH_eq_zero_iff C 2 x.1 x.2).mp
      ((Submodule.Quotient.mk_eq_zero (C.boundariesInCycles 2)).mpr hx)))

private theorem liftH2_injective {N : Type} [AddCommGroup N] [Module K N] (C : KComplex K)
    (f : C.obj 2 →ₗ[K] N) (hf : ∀ x : C.obj 2, x ∈ C.boundaries 2 → f x = 0)
    (hinj : ∀ x : C.obj 2, f x = 0 → x ∈ C.boundaries 2) :
    Function.Injective (liftH2 C f hf) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro z hz
  induction z using Submodule.Quotient.induction_on with | H x =>
  exact (KComplex.mkH_eq_zero_iff C 2 x.1 x.2).mpr (hinj x.1 (LinearMap.mem_ker.mp hz))

end Augmentation

section AlgTailIso

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

private def algOrderedToTailAlg (t : Fin 3 → A) (p : ℕ) :
    KChainMap (tailColumn (algCechDeRhamBicomplex K A t) p)
      (tailColumn (algebraicBicomplex (K := K) t) p) where
  f n := match n with
    | .ofNat _ => LinearMap.id
    | .negSucc _ => 0
  comm n := match n with
    | .ofNat _ => LinearMap.ext fun _ => rfl
    | .negSucc 0 => LinearMap.ext fun _ => rfl
    | .negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private theorem algOrderedToTailAlg_isQuasiIso (t : Fin 3 → A) (p : ℕ) :
    (algOrderedToTailAlg (K := K) t p).IsQuasiIso :=
  KChainMap.isQuasiIso_of_bijective _ fun n => by
    cases n with
    | ofNat _ => exact Function.bijective_id
    | negSucc _ =>
      exact ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _,
             fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩

end AlgTailIso

section PrincipalAugmented

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) (t : Fin 3 → Sec s W)

private def tailAugToFamily (p : ℕ) :
    KChainMap (tailColumn (augFixedBicomplex s (basicOpenFam s t) W) p)
      (KBicomplexHom.colComplex (familyBicomplex s (fixedFamily (basicOpenFam s t) W)) p) where
  f n := match n with
    | .ofNat _ => LinearMap.id
    | .negSucc _ => 0
  comm n := match n with
    | .ofNat _ => LinearMap.ext fun _ => rfl
    | .negSucc 0 => LinearMap.ext fun _ => rfl
    | .negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- The full augmented coefficient comparison is a quasi-isomorphism. -/
theorem principalAugColumnToAlgebraic_isQuasiIso (p : ℕ) :
    (principalAugColumnToAlgebraic s hW t p).IsQuasiIso := by
  apply colMap_qis_of_tail
  · rw [principalAugToAlgebraic_zero]
    exact Function.bijective_id
  · intro x y hxy
    apply (principalUnfixEquiv s t p 0).injective
    exact (principalAlt_left s hW t p 0 ⟨principalUnfixEquiv s t p 0 x, isAltCech_zero s _ p _⟩).symm.trans <|
      (congrArg (cechAltOfOrd s hW t p 0) hxy).trans
        (principalAlt_left s hW t p 0 ⟨principalUnfixEquiv s t p 0 y, isAltCech_zero s _ p _⟩)
  · refine tailColumnMap_isQuasiIso_of_factor (principalAugToAlgebraic s hW t) p
      (tailAugToFamily s t p)
      (KChainMap.isQuasiIso_of_bijective _ fun n => by
        cases n with
        | ofNat _ => exact Function.bijective_id
        | negSucc _ => exact ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _, fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩)
      ((principalCechToOrdered s hW t p).comp ((principalUnfixBicomplex s t).colMap p))
      ((principalCechToOrdered_isQuasiIso s hW t p).comp (principalUnfix_isQuasiIso s t p))
      (algOrderedToTailAlg t p)
      (algOrderedToTailAlg_isQuasiIso t p)
      fun _ _ => rfl

end PrincipalAugmented

section FractionWedge

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {r : ℕ} (t : Fin r → A)

private theorem fractionForm_wedge (p a : ℕ) (ω : deRhamModule K A a)
    (y : Localization.Away (∏ i, t i) ⊗[A] deRhamModule K A p) :
    fractionFormEquiv t (p + a)
        ((((deRhamWedge K A p a).flip ω).lTensor (Localization.Away (∏ i, t i))) y) =
      deRhamWedge K (LocFull A t) p a (fractionFormEquiv t p y)
        (deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) a ω) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul z η =>
    change LocFull A t at z
    change deRhamModuleBaseChange K A (LocFull A t) (p + a)
      (z ⊗ₜ[A] deRhamWedge K A p a η ω) =
      deRhamWedge K (LocFull A t) p a
        (deRhamModuleBaseChange K A (LocFull A t) p (z ⊗ₜ[A] η)) _
    simp only [deRhamModuleBaseChange_tmul, deRhamMap_wedge, map_smul, LinearMap.smul_apply]

private theorem coherentQuotient_rightWedge (p a : ℕ) (ω : deRhamModule K A a)
    (x : deRhamModule K (LocFull A t) p) :
    coherentQuotient t (p + a) (deRhamWedge K (LocFull A t) p a x
        (deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) a ω)) =
      rightWedgeGenFrac t p a (coherentQuotient t p x) ω := by
  obtain ⟨y, rfl⟩ := (fractionFormEquiv t p).surjective x
  have h1 : coherentQuotient t (p + a) (fractionFormEquiv t (p + a)
      ((((deRhamWedge K A p a).flip ω).lTensor (Localization.Away (∏ i, t i))) y)) =
      (fractionBoundaries (deRhamModule K A (p + a)) t).mkQ
        ((((deRhamWedge K A p a).flip ω).lTensor (Localization.Away (∏ i, t i))) y) :=
    (coherentFractionEquiv t (p + a)).symm_apply_apply
      ((fractionBoundaries (deRhamModule K A (p + a)) t).mkQ _)
  have h2 : coherentQuotient t p (fractionFormEquiv t p y) =
      (fractionBoundaries (deRhamModule K A p) t).mkQ y :=
    (coherentFractionEquiv t p).symm_apply_apply
      ((fractionBoundaries (deRhamModule K A p) t).mkQ y)
  exact (congrArg (coherentQuotient t (p + a)) (fractionForm_wedge t p a ω y).symm).trans <|
    h1.trans (congrArg (fun z => rightWedgeGenFrac t p a z ω) h2.symm)

private theorem topRowProjection_rightWedge (p a : ℕ) (ω : deRhamModule K A a)
    (x : algCechDeRhamObj K t p r) :
    topRowProjection t (p + a)
      (fun α => deRhamWedge K _ p a (x α)
        (deRhamMap (IsScalarTower.toAlgHom K A _) a ω)) =
      rightWedgeGenFrac t p a (topRowProjection t p x) ω := by
  have hf : (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (ordRefl r)))).comp
      (IsScalarTower.toAlgHom K A _) = IsScalarTower.toAlgHom K A (LocFull A t) :=
    AlgHom.ext fun z => (locSubMap t (Finset.subset_univ (ordFinset (ordRefl r)))).commutes z
  exact (congrArg (coherentQuotient t (p + a)) <|
      (deRhamMap_wedge _ p a _ _).trans <|
        congrArg (deRhamWedge K (LocFull A t) p a _) <|
          (deRhamMap_comp_apply _ _ a ω).symm.trans (congrArg (fun φ => deRhamMap φ a ω) hf)).trans
    (coherentQuotient_rightWedge t p a ω _)

private def orderedTopMap (t : Fin 3 → A) (p : ℕ) :
    (tailColumn (algCechDeRhamBicomplex K A t) p).H 2 →ₗ[K] GenFrac (deRhamModule K A p) t :=
  liftH2 (tailColumn (algCechDeRhamBicomplex K A t) p) (topRowProjection (K := K) t p)
    fun x hx => (topRowProjection_eq_zero_iff t p x).mpr
      (((tailColumn (algCechDeRhamBicomplex K A t) p).mem_boundaries_succ_iff 1 x).mp hx)

private theorem orderedTopMap_injective (t : Fin 3 → A) (p : ℕ) :
    Function.Injective (orderedTopMap (K := K) t p) :=
  liftH2_injective _ _ _ fun x hx =>
    ((tailColumn (algCechDeRhamBicomplex K A t) p).mem_boundaries_succ_iff 1 x).mpr
      ((topRowProjection_eq_zero_iff t p x).mp hx)

private theorem orderedTopMap_mkH (t : Fin 3 → A) (p : ℕ)
    (x : algCechDeRhamObj K t p 3)
    (hx : (tailColumn (algCechDeRhamBicomplex K A t) p).d 2 x = 0) :
    orderedTopMap (K := K) t p
      ((tailColumn (algCechDeRhamBicomplex K A t) p).mkH 2 x hx) =
      topRowProjection t p x := rfl

private theorem algebraicToOriginal_top_mkH (t : Fin 3 → A) (p : ℕ)
    (x : algCechDeRhamObj K t p 3) (hx : (algebraicColumn (K := K) t p).d 3 x = 0) :
    algebraicColumnToFraction t p
      (((algebraicToOriginal (K := K) t).colMap p).mapH 3
        ((algebraicColumn (K := K) t p).mkH 3 x hx)) = topRowProjection t p x := rfl

private theorem algebraicColumnToFraction_normalized (t : Fin 3 → A) (p : ℕ)
    (x : GenFrac (deRhamModule K A p) t) :
    algebraicColumnToFraction t p
        (((algebraicToOriginal t).colMap p).mapH 3 (fractionToNormalizedColumn t p x)) = x := by
  have h1 : ((algebraicToOriginal t).colMap p).mapH 3 (fractionToNormalizedColumn t p x) =
      fractionToAlgebraicColumn t p x :=
    ((algebraicToOriginal_isQuasiIso t p).equiv 3).apply_symm_apply _
  exact (congrArg (algebraicColumnToFraction t p) h1).trans
    ((fractionToAlgebraicColumn t p).symm_apply_apply x)

end FractionWedge

section PrincipalNaturality

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) (t : Fin 3 → Sec s W)

private def principalToFrac (p : ℕ) :
    (cechCohomComplex s (basicOpenFam s t) p).H 2 →ₗ[K] GenFrac (deRhamSec s W p) t :=
  (orderedTopMap t p).comp ((principalCechToOrdered s hW t p).mapH 2)

omit [CharZero K] [X.IsSeparated] in
private theorem principalToFrac_compare_H (p : ℕ)
    (z : (augFixedColumn s (basicOpenFam s t) p W).H 3) :
    principalToFrac s hW t p
        (((principalUnfix_isQuasiIso s t p).equiv 2) (augCoherentEquiv s (basicOpenFam s t) p W z)) =
      algebraicColumnToFraction t p
        (((algebraicToOriginal t).colMap p).mapH 3 ((principalAugColumnToAlgebraic s hW t p).mapH 3 z)) := by
  induction z using Submodule.Quotient.induction_on with | H z =>
  exact (orderedTopMap_mkH t p _ _).trans (algebraicToOriginal_top_mkH t p _ _).symm

private theorem principalToFrac_apply (p : ℕ) (x : GenFrac (deRhamSec s W p) t) :
    principalToFrac s hW t p
      (principalFractionEquivOfQuasiIso s hW t p
        (principalAugColumnToAlgebraic_isQuasiIso s hW t p) x) = x :=
  (principalToFrac_compare_H s hW t p _).trans <|
    (congrArg (fun w => algebraicColumnToFraction t p (((algebraicToOriginal t).colMap p).mapH 3 w))
      (((principalAugColumnToAlgebraic_isQuasiIso s hW t p).equiv 3).apply_symm_apply _)).trans
      (algebraicColumnToFraction_normalized t p x)

omit [CharZero K] [X.IsSeparated] in
private theorem principalToFrac_rightWedge (p a : ℕ) (ω : deRhamSec s W a)
    (x : (cechCohomComplex s (basicOpenFam s t) p).H 2) :
    principalToFrac s hW t (p + a)
        ((familyOperatorMap (basicOpenFam s t) (basicOpenFam_le s t)
          (rightWedgeOperator s W p a ω)).mapH 2 x) =
      rightWedgeGenFrac t p a (principalToFrac s hW t p x) ω := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  exact (congrArg (topRowProjection t (p + a))
    (principalCoefficientRestriction_rightWedge s hW t p a 2 x.1 ω)).trans
      (topRowProjection_rightWedge t p a ω (principalCoefficientRestriction s hW t p 2 x.1))

end PrincipalNaturality

section FractionRestriction

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] {r : ℕ}

private def fractionLocMap (φ : A →ₐ[K] B) (t : Fin r → A)
    (J : Finset (Fin r)) : LocSub A t J →ₐ[K] LocSub B (φ ∘ t) J :=
  IsLocalization.Away.liftAlgHom (prodSub t J)
    (f := (IsScalarTower.toAlgHom K B (LocSub B (φ ∘ t) J)).comp φ)
    (by
      change IsUnit (algebraMap B (LocSub B (φ ∘ t) J) (φ (prodSub t J)))
      have h : φ (prodSub t J) = prodSub (φ ∘ t) J := by
        simp only [prodSub_eq, map_prod, Function.comp_apply]
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit _)

private theorem fractionLocMap_base (φ : A →ₐ[K] B) (t : Fin r → A)
    (J : Finset (Fin r)) (a : A) :
    fractionLocMap φ t J (algebraMap A _ a) = algebraMap B _ (φ a) := by
  simp only [fractionLocMap, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
  rfl

private theorem fractionLocMap_face (φ : A →ₐ[K] B) (t : Fin r → A)
    {I J : Finset (Fin r)} (h : I ⊆ J) :
    (fractionLocMap φ t J).comp (locSubMapK (K := K) t h) =
      (locSubMapK (K := K) (φ ∘ t) h).comp (fractionLocMap φ t I) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t I))
  ext a
  change fractionLocMap φ t J (locSubMap t h (algebraMap A _ a)) =
    locSubMap (φ ∘ t) h (fractionLocMap φ t I (algebraMap A _ a))
  rw [(locSubMap t h).commutes, fractionLocMap_base,
    fractionLocMap_base, (locSubMap (φ ∘ t) h).commutes]

private theorem genFracMap_coherentQuotient (φ : A →ₐ[K] B) (t : Fin r → A)
    (p : ℕ) (x : deRhamModule K (LocFull A t) p) :
    genFracMap φ t p (coherentQuotient t p x) =
      coherentQuotient (φ ∘ t) p (deRhamMap (fractionLocMap φ t Finset.univ) p x) := by
  have he : coherentFractionEquiv t p (coherentQuotient t p x) =
      (localDeRhamSub K A t p).mkQ x :=
    (coherentFractionEquiv t p).apply_symm_apply _
  unfold genFracMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he]
  rfl

private theorem topRowProjection_res_alg (φ : A →ₐ[K] B) (t : Fin 3 → A)
    (p : ℕ) (x : algCechDeRhamObj K t p 3) :
    topRowProjection (φ ∘ t) p
        (fun α => deRhamMap (fractionLocMap φ t (ordFinset α)) p (x α)) =
      genFracMap φ t p (topRowProjection t p x) :=
  (congrArg (coherentQuotient (φ ∘ t) p) <|
      (deRhamMap_comp_apply _ _ p (x (ordRefl 3))).symm.trans <|
        (congrArg (fun f => deRhamMap f p (x (ordRefl 3))) (fractionLocMap_face φ t _).symm).trans
          (deRhamMap_comp_apply _ _ p (x (ordRefl 3)))).trans
    (genFracMap_coherentQuotient φ t p _).symm

end FractionRestriction

section PrincipalRestriction

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {W W' : X.Opens}
variable (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ W)
variable (t : Fin 3 → Sec s W)

omit [CharZero K] [X.IsSeparated] in
private theorem basicOpenFam_res (i : Fin 3) :
    basicOpenFam s ((secRes s h) ∘ t) i ≤ basicOpenFam s t i :=
  (X.basicOpen_res (secToΓ s W (t i)) (homOfLE h).op).le.trans inf_le_right

private def principalCechRes (p : ℕ) :
    KChainMap (cechCohomComplex s (basicOpenFam s t) p)
      (cechCohomComplex s (basicOpenFam s ((secRes s h) ∘ t)) p) :=
  familyCechRestrictionMap s _ _ id (basicOpenFam_res s h t) p

omit [CharZero K] [X.IsSeparated] in
private theorem principalInter_res {q : ℕ} (α : Fin (q + 1) ↪o Fin 3) :
    opensInter (basicOpenFam s ((secRes s h) ∘ t)) α ≤ opensInter (basicOpenFam s t) α :=
  le_iInf fun i => (opensInter_le _ α i).trans (basicOpenFam_res s h t (α i))

omit [CharZero K] [X.IsSeparated] in
private theorem localizationToIntersection_res {q : ℕ} (α : Fin (q + 1) ↪o Fin 3) :
    (secRes s (principalInter_res s h t α)).comp (localizationToIntersection s hW t α).toAlgHom =
      (localizationToIntersection s hW' ((secRes s h) ∘ t) α).toAlgHom.comp
        (fractionLocMap (secRes s h) t (ordFinset α)) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset α)))
  ext a
  change secRes s _ (localizationToIntersection s hW t α (algebraMap (Sec s W) _ a)) =
    localizationToIntersection s hW' ((secRes s h) ∘ t) α
      (fractionLocMap (secRes s h) t (ordFinset α) (algebraMap (Sec s W) _ a))
  rw [localizationToIntersection_algebraMap, fractionLocMap_base, localizationToIntersection_algebraMap]
  change ((secRes s _).comp (secRes s _)) a = ((secRes s _).comp (secRes s h)) a
  rw [secRes_comp, secRes_comp]

omit [CharZero K] [X.IsSeparated] in
private theorem principalCoefficientRestriction_res (p q : ℕ)
    (x : cechObj s (basicOpenFam s t) p q) :
    principalCoefficientRestriction s hW' ((secRes s h) ∘ t) p q
        ((principalCechRes s h t p).f q x) =
      fun α => deRhamMap (fractionLocMap (secRes s h) t (ordFinset α)) p
        (principalCoefficientRestriction s hW t p q x α) := funext fun α =>
  (deRhamMap_comp_apply _ _ p (x α)).symm.trans <|
    (congrArg (fun f => deRhamMap f p (x α))
      (algEquiv_symm_comp_eq (localizationToIntersection s hW t α)
        (localizationToIntersection s hW' ((secRes s h) ∘ t) α)
        (secRes s (principalInter_res s h t α))
        (fractionLocMap (secRes s h) t (ordFinset α))
        (localizationToIntersection_res s hW hW' h t α))).trans
      (deRhamMap_comp_apply _ _ p (x α))

omit [CharZero K] [X.IsSeparated] in
private theorem principalToFrac_res (p : ℕ)
    (x : (cechCohomComplex s (basicOpenFam s t) p).H 2) :
    principalToFrac s hW' ((secRes s h) ∘ t) p ((principalCechRes s h t p).mapH 2 x) =
      genFracMap (secRes s h) t p (principalToFrac s hW t p x) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  exact (congrArg (topRowProjection ((secRes s h) ∘ t) p)
    (principalCoefficientRestriction_res s hW hW' h t p 2 x.1)).trans
      (topRowProjection_res_alg (secRes s h) t p (principalCoefficientRestriction s hW t p 2 x.1))

end PrincipalRestriction

section CoverAugmentation

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}

private def augClass {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, V i ≤ W)
    (p : ℕ) (x : deRhamSec s W p) : (cechCohomComplex s V p).H 0 :=
  (cechCohomComplex s V p).mkH 0 (cechAug s V W hV p x)
    (LinearMap.congr_fun (cechDiff_comp_cechAug s V W hV p) x)

private theorem cechH0_inj {m : ℕ} (V : Fin m → X.Opens) (p : ℕ)
    (x y : cechObj s V p 0) (hx : cechDiff s V p 0 x = 0)
    (hy : cechDiff s V p 0 y = 0)
    (h : (cechCohomComplex s V p).mkH 0 x hx = (cechCohomComplex s V p).mkH 0 y hy) :
    x = y := by
  obtain ⟨_, hz⟩ := ((cechCohomComplex s V p).mkH_eq_mkH_iff 0 x y hx hy).mp h
  exact sub_eq_zero.mp hz.symm

private theorem coefficientCoverEquiv_aug [X.IsSeparated] {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hVa : ∀ i, IsAffineOpen (V i)) (hDa : ∀ i, IsAffineOpen (D i))
    (hcov : ⨆ i, V i = ⨆ j, D j) (hV : ∀ i, V i ≤ W) (hD : ∀ i, D i ≤ W)
    (p : ℕ) (x : deRhamSec s W p) :
    coefficientCoverEquiv s V D hVa hDa hcov p 0 (augClass s V hV p x) =
      augClass s D hD p x := by
  apply (commonCoverRow_isQuasiIso s V D hVa hDa hcov p 0).1
  rw [coefficientCoverEquiv_common]
  apply mkH_congr (pureDoubleCech s V D p).tot 0
  funext a b h
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h.down
  funext α β
  exact (secFormRes_comp_apply s _ _ p x).trans <|
    (secFormRes_comp_apply s _ _ p x).symm.trans (one_zsmul _).symm

end CoverAugmentation

section Concentration

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
variable (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U)
variable (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)

include hV hW hcov ht in
/-- Concentration of the actual fixed augmented geometric column. -/
theorem augFixedColumn_concentrated_of_regular {d : ℕ}
    (b : Module.Basis (Fin d) (Sec s W) (KaehlerDifferential K (Sec s W)))
    (hreg : IsPermRegular (Sec s W) t) (p : ℕ) (q : ℤ) (hq : q ≠ 3) :
    Subsingleton ((augFixedColumn s V p W).H q) := by
  have hp : ∀ n : ℤ, n ≠ 3 →
      Subsingleton ((augFixedColumn s (basicOpenFam s t) p W).H n) := fun n hn => by
    have := QcrGysinBTGlobalCurveGysinBridge.algebraicColumn_concentrated t b hreg p n hn
    exact ((principalAugColumnToAlgebraic_isQuasiIso s hW t p).equiv n).injective.subsingleton
  let D := fixedFamily (basicOpenFam s t) W
  let hDW : ∀ i, D i ≤ W := fun _ => inf_le_left
  have hD : ∀ i, IsAffineOpen (D i) := fun i => hW.inf (hW.basicOpen (secToΓ s W (t i)))
  have hE : ⨆ i, fixedFamily V W i = ⨆ j, D j := by
    dsimp only [D]
    rw [fixedPrincipalFamily_eq]
    exact (fixedFamily_union V hcov).trans ht
  let e := coefficientCoverEquiv s (fixedFamily V W) D
    (fun i => hW.inf (hV i)) hD hE p 0
  have haug : ∀ x : deRhamSec s W p,
      e (augClass s (fixedFamily V W) (fun _ => inf_le_left) p x) =
        augClass s D hDW p x :=
    coefficientCoverEquiv_aug s _ _ _ _ _ _ _ p
  cases q with
  | negSucc n => exact columnH_neg _ p n
  | ofNat q =>
    cases q with
    | zero =>
      apply (KComplex.H_subsingleton_iff _ _).mpr
      intro x hx
      have hclass : augClass s D hDW p x = 0 :=
        (haug x).symm.trans <|
          (congrArg e ((KComplex.mkH_eq_zero_iff _ _ _ _).mpr (hx.symm ▸ Submodule.zero_mem _))).trans
            (map_zero e)
      have hcycle : (augFixedColumn s (basicOpenFam s t) p W).d 0 x = 0 :=
        cechH0_inj s D p _ 0 _ (map_zero _) hclass
      have hx0 : x = 0 := boundary_zero (augFixedBicomplex s (basicOpenFam s t) W) p
        ((KComplex.H_subsingleton_iff _ 0).mp (hp 0 (by decide)) hcycle)
      exact hx0.symm ▸ Submodule.zero_mem _
    | succ q =>
      cases q with
      | zero =>
        apply (KComplex.H_subsingleton_iff _ _).mpr
        intro y hy
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective
          ((cechCohomComplex s D p).boundariesInCycles 0)
          (e ((cechCohomComplex s (fixedFamily V W) p).mkH 0 y hy))
        obtain ⟨x, hx⟩ := ((augFixedColumn s (basicOpenFam s t) p W).mem_boundaries_succ_iff 0 _).mp
          ((KComplex.H_subsingleton_iff _ 1).mp (hp 1 (by decide)) z.2)
        exact ((augFixedColumn s V p W).mem_boundaries_succ_iff 0 y).mpr ⟨x,
          cechH0_inj s (fixedFamily V W) p _ y _ hy <| e.injective <|
            (haug x).trans <| (congrArg Submodule.Quotient.mk (Subtype.ext hx)).trans hz⟩
      | succ q =>
        have hpd := hp (Int.ofNat (q + 2)) hq
        have hDc : Subsingleton ((cechCohomComplex s D p).H (Int.ofNat (q + 1))) :=
          (KComplex.H_subsingleton_iff _ _).mpr fun x hx =>
            let ⟨y, hy⟩ := ((augFixedColumn s (basicOpenFam s t) p W).mem_boundaries_succ_iff
              (Int.ofNat (q + 1)) x).mp ((KComplex.H_subsingleton_iff _ _).mp hpd hx)
            ((cechCohomComplex s D p).mem_boundaries_succ_iff (q : ℤ) x).mpr ⟨y, hy⟩
        have hVc : Subsingleton ((cechCohomComplex s (fixedFamily V W) p).H (Int.ofNat (q + 1))) :=
          (coefficientCoverEquiv s (fixedFamily V W) D
            (fun i => hW.inf (hV i)) hD hE p (Int.ofNat (q + 1))).injective.subsingleton
        exact (KComplex.H_subsingleton_iff _ _).mpr fun x hx =>
          let ⟨y, hy⟩ := ((cechCohomComplex s (fixedFamily V W) p).mem_boundaries_succ_iff
            (q : ℤ) x).mp ((KComplex.H_subsingleton_iff _ _).mp hVc hx)
          ((augFixedColumn s V p W).mem_boundaries_succ_iff (Int.ofNat (q + 1)) x).mpr ⟨y, hy⟩

end Concentration

section Coherent

attribute [local irreducible] KComplex.boundariesInCycles

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
variable (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U)
variable (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)

/-- The unconditional unsigned coefficient comparison. -/
def genFracToCoherentTwo (p : ℕ) :
    GenFrac (deRhamSec s W p) t ≃ₗ[K] coherentTwo s V p W :=
  genFracToCoherentTwoOfQuasiIso s V hV hW hcov t ht p
    (principalAugColumnToAlgebraic_isQuasiIso s hW t p)

/-- The unsigned coefficient comparison introduces no derivative sign. -/
theorem genFracToCoherentTwo_d_row (p : ℕ) (x : GenFrac (deRhamSec s W p) t) :
    genFracToCoherentTwo s V hV hW hcov t ht (p + 1) (d_row t p x) =
      coherentD s V p W (genFracToCoherentTwo s V hV hW hcov t ht p x) :=
  genFracToCoherentTwoOfQuasiIso_d_row s V hV hW hcov t ht p
    (principalAugColumnToAlgebraic_isQuasiIso s hW t) x

/-- The coefficient equivalence is a right module map over ambient forms. -/
theorem genFracToCoherentTwo_rightWedge (p a : ℕ) (ω : deRhamSec s W a)
    (x : GenFrac (deRhamSec s W p) t) :
    genFracToCoherentTwo s V hV hW hcov t ht (p + a) (rightWedgeGenFrac t p a x ω) =
      coherentRightWedge s V W p a ω (genFracToCoherentTwo s V hV hW hcov t ht p x) :=
  (congrArg (principalToCoherentTwo s V hV hW hcov t ht (p + a)) <|
    ((orderedTopMap_injective t (p + a)).comp (principalCechToOrdered_isQuasiIso s hW t (p + a) 2).1) <|
      (principalToFrac_apply s hW t (p + a) _).trans <|
        ((principalToFrac_rightWedge s hW t p a ω _).trans
          (congrArg (fun z => rightWedgeGenFrac t p a z ω) (principalToFrac_apply s hW t p x))).symm).trans
    (principalToCoherentTwo_rightWedge s V hV hW hcov t ht p a ω _)

/-- The coefficient equivalence commutes with restriction of the ambient chart. -/
theorem genFracToCoherentTwo_restrict {W' : X.Opens}
    (hW' : IsAffineOpen W') (h : W' ≤ W)
    (ht' : W' ⊓ U = ⨆ i, basicOpenFam s ((secRes s h) ∘ t) i)
    (p : ℕ) (x : GenFrac (deRhamSec s W p) t) :
    genFracToCoherentTwo s V hV hW' hcov ((secRes s h) ∘ t) ht' p
        (genFracMap (secRes s h) t p x) =
      coherentRes s V p h (genFracToCoherentTwo s V hV hW hcov t ht p x) :=
  (congrArg (principalToCoherentTwo s V hV hW' hcov ((secRes s h) ∘ t) ht' p) <|
    ((orderedTopMap_injective ((secRes s h) ∘ t) p).comp
        (principalCechToOrdered_isQuasiIso s hW' ((secRes s h) ∘ t) p 2).1) <|
      (principalToFrac_apply s hW' ((secRes s h) ∘ t) p _).trans <|
        ((principalToFrac_res s hW hW' h t p _).trans
          (congrArg (genFracMap (secRes s h) t p) (principalToFrac_apply s hW t p x))).symm).trans <|
    coefficientCoverEquiv_familyMap s (basicOpenFam s t) (fixedFamily V W)
      (basicOpenFam s ((secRes s h) ∘ t)) (fixedFamily V W') id id
      (basicOpenFam_res s h t) (fun _ => inf_le_inf_right _ h)
      (fun i => hW.basicOpen (secToΓ s W (t i))) (fun i => hW.inf (hV i))
      (fun i => hW'.basicOpen (secToΓ s W' (((secRes s h) ∘ t) i))) (fun i => hW'.inf (hV i))
      (ht.symm.trans (fixedFamily_union V hcov).symm)
      (ht'.symm.trans (fixedFamily_union V hcov).symm) p 2 _

private def coherentCoefficientEquiv (p : ℕ) :
    GenFrac (deRhamSec s W p) t ≃ₗ[K] (augFixedColumn s V p W).H 3 :=
  (genFracToCoherentTwo s V hV hW hcov t ht p).trans (augCoherentEquiv s V p W).symm

omit [CharZero K] [X.IsSeparated] in
private theorem augCoherentEquiv_symm_d (p : ℕ) (x : coherentTwo s V p W) :
    (augCoherentEquiv s V (p + 1) W).symm (coherentD s V p W x) =
      rowD (augFixedBicomplex s V W) 3 p ((augCoherentEquiv s V p W).symm x) :=
  (augCoherentEquiv s V (p + 1) W).injective <|
    ((augCoherentEquiv s V (p + 1) W).apply_symm_apply _).trans <|
      (congrArg (coherentD s V p W) ((augCoherentEquiv s V p W).apply_symm_apply x)).symm.trans
        (LinearMap.congr_fun (augCoherentEquiv_derivative s V p W) ((augCoherentEquiv s V p W).symm x))

/-- The coefficient equivalences assemble into a comparison of the surviving rows. -/
def genFracToCoherentRow :
    KBicomplexHom (coherentRowBicomplex (K := K) t)
      (cohomologyRow (augFixedBicomplex s V W) 3) where
  map p q := (LinearEquiv.piCongrRight fun _ : PLift (q = 3) =>
    coherentCoefficientEquiv s V hV hW hcov t ht p).toLinearMap
  commH p _ x := funext fun e =>
    (congrArg (augCoherentEquiv s V (p + 1) W).symm
      (genFracToCoherentTwo_d_row s V hV hW hcov t ht p (x e))).trans
        (augCoherentEquiv_symm_d s V (W := W) p _)
  commV p _ _ := funext fun _ => map_zero (coherentCoefficientEquiv s V hV hW hcov t ht p)

private def coherentRowTotEquiv (n : ℕ) :
    (coherentRowBicomplex (K := K) t).totObj n ≃ₗ[K]
      (cohomologyRow (augFixedBicomplex s V W) 3).totObj n :=
  LinearEquiv.piCongrRight fun p => LinearEquiv.piCongrRight fun _q =>
    LinearEquiv.piCongrRight fun _ => LinearEquiv.piCongrRight fun _ =>
      coherentCoefficientEquiv s V hV hW hcov t ht p

theorem genFracToCoherentRow_isQuasiIso :
    (genFracToCoherentRow s V hV hW hcov t ht).totMap.IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  cases n with
  | negSucc _ =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat n => exact (coherentRowTotEquiv s V hV hW hcov t ht n).bijective

end Coherent

section UnitRepresentative

open QcrGysinBTCoherentRowCompat

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (t : Fin 3 → A)

private def normalUnitSource : (normalRowSourceComplex (K := K) t).obj 6 :=
  fun p q h e => by
    have hp : p = 0 := Nat.add_right_cancel (h.down.trans (congrArg (0 + ·) e.down).symm)
    subst p
    exact deRhamOne

private theorem normalUnitSource_cycle :
    (normalRowSourceComplex (K := K) t).d 6 (normalUnitSource t) = 0 := by
  change (quotientDeRhamRow (K := K) t).totD 3 (normalUnitSource t) = 0
  funext p q h e
  have hq : q = 3 := e.down
  have hp : p = 1 := Nat.add_right_cancel (h.down.trans (by rw [hq]))
  subst p; subst q
  erw [KBicomplex.totD_succ_succ]
  change deRhamDiff K _ 0 deRhamOne + (-1 : ℤ) ^ 1 • 0 = 0
  rw [deRhamOne_closed, smul_zero, add_zero]

private theorem normalSourceH_one :
    normalSourceH t 0 deRhamOneClass =
      (normalRowSourceComplex (K := K) t).mkH 6 (normalUnitSource t) (normalUnitSource_cycle t) := by
  apply mkH_congr (normalRowSourceComplex (K := K) t) 6
  funext p q h e
  have hp : p = 0 := Nat.add_right_cancel (h.down.trans (congrArg (0 + ·) e.down).symm)
  subst p
  rfl

private def positiveFractionUnitCochain : (coherentRowComplex K t).obj 6 :=
  -(normalRowChainMap t).f 6 (normalUnitSource t)

private theorem positiveFractionUnitCochain_cycle :
    (coherentRowComplex K t).d 6 (positiveFractionUnitCochain t) = 0 := by
  change (coherentRowComplex K t).d 6 (-((normalRowChainMap t).f 6 (normalUnitSource t))) = 0
  rw [map_neg, (normalRowChainMap t).comm_apply, normalUnitSource_cycle, map_zero, neg_zero]

private theorem positiveFractionUnitCochain_slot :
    positiveFractionUnitCochain (K := K) t 3 3 ⟨rfl⟩ ⟨rfl⟩ =
      positiveNormalRowMap t 0 (deRhamOne (K := K)) := rfl

end UnitRepresentative

section GeometricUnit

attribute [local irreducible] Sec Sec.commRing Sec.algebra cechDiff

open QcrGysinBTCoherentRowCompat

variable {K : Type} [Field K] [CharZero K]
variable {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated] [IsAffine Z]
variable (s : X ⟶ Spec (CommRingCat.of K)) (sZ : Z ⟶ Spec (CommRingCat.of K))
variable {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, IsAffineOpen (V i))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) {U : X.Opens}
variable (hcov : ⨆ i, V i = U) (t : Fin 3 → Sec s ⊤)
variable (ht : ⊤ ⊓ U = ⨆ i, basicOpenFam s t i) {d : ℕ}
variable (b : Module.Basis (Fin d) (Sec s ⊤) (KaehlerDifferential K (Sec s ⊤)))
variable (hreg : IsPermRegular (Sec s ⊤) t)
variable (eZ : Sec sZ ⊤ ≃ₐ[K] (Sec s ⊤ ⧸ Ideal.span (Set.range t)))
variable (hX : Nonempty (FinAffineCover X))
variable (hOff : Nonempty (FinAffineCover (basicOpenSup s t).toScheme))
variable (hZ : Nonempty (FinAffineCover Z))

/-- Geometric supported cohomology expressed in the actual fixed coherent row.
This uses the frozen geometric support comparison and the coefficient equivalence. -/
def affineSupportCoherentEquiv (n : ℤ) :
    H_dR_support (j := (basicOpenSup s t).ι) (sX := s) rfl hX hOff n ≃ₗ[K]
      (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.H n :=
  (affineSupportRowEquiv s hTop b t hreg hX hOff n).trans
    ((genFracToCoherentRow_isQuasiIso s V hV hTop hcov t ht).equiv n)

/-- The normal unit in the fixed coherent row, with the positive normalization. -/
def positiveCoherentUnitClass : (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.H 6 :=
  -(genFracToCoherentRow s V hV hTop hcov t ht).totMap.mapH 6
    (normalGysinH t 0 deRhamOneClass)

/-- A closed representative of the positive unit in the surviving coherent row. -/
def positiveCoherentUnitCochain : (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.obj 6 :=
  (genFracToCoherentRow s V hV hTop hcov t ht).totMap.f 6 (positiveFractionUnitCochain t)

private theorem positiveCoherentUnitCochain_cycle :
    (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.d 6
      (positiveCoherentUnitCochain s V hV hTop hcov t ht) = 0 :=
  ((genFracToCoherentRow s V hV hTop hcov t ht).totMap.comm_apply 6
    (positiveFractionUnitCochain t)).trans
    ((congrArg ((genFracToCoherentRow s V hV hTop hcov t ht).totMap.f 7)
      (positiveFractionUnitCochain_cycle t)).trans (map_zero _))

/-- Its coefficient is precisely the requested image of the positive normal row unit. -/
theorem positiveCoherentUnitCochain_coefficient :
    positiveCoherentUnitCochain s V hV hTop hcov t ht 3 3 ⟨rfl⟩ ⟨rfl⟩ =
      genFracToCoherentTwo s V hV hTop hcov t ht 3
        (positiveNormalRowMap t 0 (deRhamOne (K := K))) :=
  congrArg (genFracToCoherentTwo s V hV hTop hcov t ht 3) (positiveFractionUnitCochain_slot t)

/-- This is the actual cohomology class of that coefficient representative. -/
theorem positiveCoherentUnitClass_representative :
    positiveCoherentUnitClass s V hV hTop hcov t ht =
      (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot.mkH 6
        (positiveCoherentUnitCochain s V hV hTop hcov t ht)
        (positiveCoherentUnitCochain_cycle s V hV hTop hcov t ht) := by
  unfold positiveCoherentUnitClass normalGysinH
  rw [LinearMap.comp_apply, normalSourceH_one]
  apply mkH_congr (cohomologyRow (augFixedBicomplex s V ⊤) 3).tot 6
  exact (map_neg ((genFracToCoherentRow s V hV hTop hcov t ht).totMap.f 6)
    ((normalRowChainMap t).f 6 (normalUnitSource t))).symm

section GeometricSign

attribute [local irreducible] KComplex.boundariesInCycles
attribute [local irreducible] affineSupportRowEquiv normalGysinH deRhamComplexMap

include eZ hZ in
/-- The geometric sign is positive: the positive coherent normal unit realizes
exactly the frozen local regular-immersion fundamental class. -/
theorem positiveCoherentUnitClass_geometric :
    (affineSupportCoherentEquiv s V hV hTop hcov t ht b hreg hX hOff 6).symm
      (positiveCoherentUnitClass s V hV hTop hcov t ht) =
      localRegularImmersionClass s hTop t hX hOff :=
  geometric_unit_aux
    (affineSupportRowEquiv s hTop b t hreg hX hOff 6)
    ((genFracToCoherentRow_isQuasiIso s V hV hTop hcov t ht).equiv 6)
    (normalGysinH t 0)
    (positiveLocalNormalGysin_one s sZ hTop b t hreg eZ hX hOff hZ)
    (localNormalGysin_row s sZ hTop b t hreg eZ hX hOff hZ 0
      ((affineDeRhamEquiv sZ hZ 0).symm deRhamOneClass))
    ((congrArg ((deRhamComplexMap eZ.toAlgHom).mapH (Int.ofNat 0))
      ((affineDeRhamEquiv sZ hZ 0).apply_symm_apply deRhamOneClass)).trans
      (deRhamComplexMap_oneClass eZ.toAlgHom))

end GeometricSign

end GeometricUnit

end QcrGysinBTGlobalCurveGysinQuasiIso
