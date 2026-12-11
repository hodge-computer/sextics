import Proposal.QcrGysinBTHodge
import Proposal.QcrGysinBTCoherentRow
import Proposal.QcrGysinBTCurveMVSign

/-!
# Fixed-cover coherent rows and their smart-truncation roof

The fixed-family laws and truncation constructions follow Astra's verified
Block A. The augmented columns retain the support degree before totalization.
Affine covers of the same union are compared at fixed form degree through the
double Čech complex. Complement charts have acyclic augmented columns.

The regular-sequence concentration theorem and generalized-fraction comparison
on charts meeting the curve are still required. The global normal map, support
descent roof and geometric projection formula are not constructed here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTHodge

namespace QcrGysinBTGlobalCurveGysin

variable {K : Type} [CommRing K]
def columnDerivative (B : KBicomplex K) (p : ℕ) :
    KChainMap (KBicomplexHom.colComplex B p) (KBicomplexHom.colComplex B (p + 1)) where
  f n := match n with
    | Int.ofNat q => B.dH p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => B.comm p q
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl
theorem columnDerivative_comp (B : KBicomplex K) (p : ℕ) :
    (columnDerivative B (p + 1)).comp (columnDerivative B p) =
      KChainMap.zero (KBicomplexHom.colComplex B p) (KBicomplexHom.colComplex B (p + 2)) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat q => exact B.dH_dH p q

theorem mapH_zero {A B : KComplex K} (n : ℤ) :
    (KChainMap.zero A B).mapH n = 0 :=
  LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x (fun _ ↦ rfl)

def rowD (B : KBicomplex K) (r : ℤ) (p : ℕ) :
    (KBicomplexHom.colComplex B p).H r →ₗ[K]
      (KBicomplexHom.colComplex B (p + 1)).H r :=
  (columnDerivative B p).mapH r

theorem rowD_comp (B : KBicomplex K) (r : ℤ) (p : ℕ) :
    (rowD B r (p + 1)).comp (rowD B r p) = 0 := by
  rw [rowD, rowD, ← KChainMap.mapH_comp, columnDerivative_comp, mapH_zero]

def rowComplex (B : KBicomplex K) (r : ℤ) : KComplex K :=
  KComplex.ofNat (fun p ↦ (KBicomplexHom.colComplex B p).H r)
    (rowD B r) (rowD_comp B r)

theorem derivative_natural {B C : KBicomplex K} (f : KBicomplexHom B C) (p : ℕ) :
    (columnDerivative C p).comp (f.colMap p) =
      (f.colMap (p + 1)).comp (columnDerivative B p) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat q => exact LinearMap.ext fun x ↦ (f.commH p q x).symm
theorem rowD_natural {B C : KBicomplex K} (f : KBicomplexHom B C) (r : ℤ) (p : ℕ) :
    (rowD C r p).comp ((f.colMap p).mapH r) =
      ((f.colMap (p + 1)).mapH r).comp (rowD B r p) := by
  rw [rowD, rowD, ← KChainMap.mapH_comp, ← KChainMap.mapH_comp, derivative_natural]
def totalRoofEquiv {A B R : KBicomplex K}
    (i : KBicomplexHom A B) (p : KBicomplexHom A R)
    (hi : ∀ k, (i.colMap k).IsQuasiIso)
    (hp : ∀ k, (p.colMap k).IsQuasiIso) (n : ℤ) :
    B.tot.H n ≃ₗ[K] R.tot.H n :=
  ((KBicomplexHom.totMap_isQuasiIso_of_col i hi).equiv n).symm.trans
    ((KBicomplexHom.totMap_isQuasiIso_of_col p hp).equiv n)

def cutSlot (B : KBicomplex K) (r p q : ℕ) : Submodule K (B.obj p q) where
  carrier := {x | (q = r → B.dV p q x = 0) ∧ (r < q → x = 0)}
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ ↦ rfl⟩
  add_mem' hx hy := ⟨fun h ↦ (map_add _ _ _).trans
    (by rw [hx.1 h, hy.1 h, add_zero]), fun h ↦ by rw [hx.2 h, hy.2 h, add_zero]⟩
  smul_mem' a x hx := ⟨fun h ↦ (map_smul _ _ _).trans
    (by rw [hx.1 h, smul_zero]), fun h ↦ by rw [hx.2 h, smul_zero]⟩

def cutH (B : KBicomplex K) (r p q : ℕ) :
    cutSlot B r p q →ₗ[K] cutSlot B r (p + 1) q :=
  (B.dH p q).restrict fun x hx ↦
    ⟨fun h ↦ (B.comm_apply p q x).trans ((congrArg (B.dH p (q + 1)) (hx.1 h)).trans (map_zero _)),
      fun h ↦ (congrArg (B.dH p q) (hx.2 h)).trans (map_zero _)⟩

def cutV (B : KBicomplex K) (r p q : ℕ) :
    cutSlot B r p q →ₗ[K] cutSlot B r p (q + 1) :=
  (B.dV p q).restrict fun x hx ↦
    ⟨fun _ ↦ B.dV_dV_apply p q x, fun h ↦ by
      by_cases he : q = r
      · exact hx.1 he
      · exact (congrArg (B.dV p q) (hx.2 (by omega))).trans (map_zero _)⟩

def smartTrunc (B : KBicomplex K) (r : ℕ) : KBicomplex K where
  obj p q := cutSlot B r p q
  dH := cutH B r
  dV := cutV B r
  dH_dH p q := LinearMap.ext fun x ↦ Subtype.ext (B.dH_dH_apply p q x.val)
  dV_dV p q := LinearMap.ext fun x ↦ Subtype.ext (B.dV_dV_apply p q x.val)
  comm p q := LinearMap.ext fun x ↦ Subtype.ext (B.comm_apply p q x.val)

def smartTruncIncl (B : KBicomplex K) (r : ℕ) : KBicomplexHom (smartTrunc B r) B where
  map p q := (cutSlot B r p q).subtype
  commH _ _ _ := rfl
  commV _ _ _ := rfl

def cohomologyRow (B : KBicomplex K) (r : ℕ) : KBicomplex K where
  obj p q := PLift (q = r) → (KBicomplexHom.colComplex B p).H r
  dH p _ :=
    { toFun := fun x h ↦ rowD B r p (x h)
      map_add' := fun x y ↦ funext fun h ↦ map_add _ (x h) (y h)
      map_smul' := fun a x ↦ funext fun h ↦ map_smul _ a (x h) }
  dV _ _ := 0
  dH_dH p _ := LinearMap.ext fun x ↦ funext fun h ↦
    LinearMap.congr_fun (rowD_comp B r p) (x h)
  dV_dV _ _ := LinearMap.ext fun _ ↦ rfl
  comm p _ := LinearMap.ext fun _ ↦ funext fun _ ↦ (map_zero (rowD B r p)).symm

def smartProjectionSlot (B : KBicomplex K) (r p q : ℕ) :
    (smartTrunc B r).obj p q →ₗ[K] (cohomologyRow B r).obj p q where
  toFun x e := by
    obtain ⟨rfl⟩ := e
    exact (KBicomplexHom.colComplex B p).mkH q x.val (x.property.1 rfl)
  map_add' x y := by
    funext e
    obtain ⟨rfl⟩ := e
    rfl
  map_smul' a x := by
    funext e
    obtain ⟨rfl⟩ := e
    rfl

def smartProjection (B : KBicomplex K) (r : ℕ) :
    KBicomplexHom (smartTrunc B r) (cohomologyRow B r) where
  map := smartProjectionSlot B r
  commH p q x := by
    funext e
    obtain ⟨rfl⟩ := e
    rfl
  commV p q x := by
    funext e
    obtain ⟨rfl⟩ := e
    apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
    exact ((KBicomplexHom.colComplex B p).mem_boundaries_succ_iff (q : ℤ) _).mpr ⟨x.val, rfl⟩

variable {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
def fixedFamily (W : X.Opens) : Fin m → X.Opens := fun i ↦ W ⊓ V i
def fixedColumn (p : ℕ) (W : X.Opens) : KComplex K :=
  cechCohomComplex s (fixedFamily V W) p
def fixedRes (p : ℕ) {W U : X.Opens} (h : U ≤ W) :
    KChainMap (fixedColumn s V p W) (fixedColumn s V p U) :=
  familyCechRestrictionMap s (fixedFamily V W) (fixedFamily V U) id
    (fun i ↦ inf_le_inf_right (V i) h) p
theorem fixedRes_id (p : ℕ) (W : X.Opens) :
    fixedRes s V p (le_refl W) = KChainMap.id (fixedColumn s V p W) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    exact LinearMap.ext fun x ↦ funext fun α ↦
      LinearMap.congr_fun (deRhamSecRes_id s (opensInter (fixedFamily V W) α) p) (x α)

theorem fixedRes_comp (p : ℕ) {W U T : X.Opens} (h : U ≤ W) (h' : T ≤ U) :
    (fixedRes s V p h').comp (fixedRes s V p h) = fixedRes s V p (h'.trans h) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    exact LinearMap.ext fun x ↦ funext fun α ↦ deRhamSecRes_comp_apply s _ _ p (x α)
def fixedSystem (p : ℕ) : KComplexRestrictionSystem K X.Opens where
  obj := fixedColumn s V p
  res := fixedRes s V p
  res_id := fixedRes_id s V p
  res_comp := fixedRes_comp s V p
abbrev coherentTwo (p : ℕ) (W : X.Opens) := (fixedColumn s V p W).H 2
def coherentRes (p : ℕ) {W U : X.Opens} (h : U ≤ W) :
    coherentTwo s V p W →ₗ[K] coherentTwo s V p U :=
  (fixedSystem s V p).resH h 2
theorem coherentRes_id (p : ℕ) (W : X.Opens) (x : coherentTwo s V p W) :
    coherentRes s V p (le_refl W) x = x :=
  (fixedSystem s V p).resH_id W 2 x
theorem coherentRes_comp (p : ℕ) {W U T : X.Opens} (h : U ≤ W) (h' : T ≤ U)
    (x : coherentTwo s V p W) :
    coherentRes s V p h' (coherentRes s V p h x) =
      coherentRes s V p (h'.trans h) x :=
  (fixedSystem s V p).resH_comp h h' 2 x

def familyDH (p q : ℕ) : cechObj s V p q →ₗ[K] cechObj s V (p + 1) q where
  toFun x α := deRhamDiff K (Sec s (opensInter V α)) p (x α)
  map_add' x y := funext fun α ↦ map_add _ (x α) (y α)
  map_smul' a x := funext fun α ↦ map_smul _ a (x α)

def familyBicomplex : KBicomplex K where
  obj p q := cechObj s V p q
  dH := familyDH s V
  dV := cechDiff s V
  dH_dH p q := LinearMap.ext fun x ↦ funext fun α ↦
    LinearMap.congr_fun (deRhamDiff_comp_eq_zero K (Sec s (opensInter V α)) p) (x α)
  dV_dV := cechDiff_comp_cechDiff s V
  comm p q := by
    apply LinearMap.ext
    intro x
    funext α
    change (∑ k : Fin (q + 2), (-1 : ℤ)^k.val •
      deRhamMap (secRes s (opensInter_le_face V α k)) (p + 1)
        (deRhamDiff K _ p (x (α ∘ k.succAbove)))) =
      deRhamDiff K _ p (∑ k : Fin (q + 2), (-1 : ℤ)^k.val •
        deRhamMap (secRes s (opensInter_le_face V α k)) p (x (α ∘ k.succAbove)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul, deRhamMap_diff]

def fixedBicomplexRes {W U : X.Opens} (h : U ≤ W) :
    KBicomplexHom (familyBicomplex s (fixedFamily V W)) (familyBicomplex s (fixedFamily V U)) where
  map p q := familyCechRestriction s (fixedFamily V W) (fixedFamily V U) id
    (fun i ↦ inf_le_inf_right (V i) h) p q
  commH p _ _ := funext fun _ ↦ deRhamMap_diff _ p _
  commV p q x := (familyCechRestriction_diff s _ _ id
    (fun i ↦ inf_le_inf_right (V i) h) p q x).symm

def coherentD (p : ℕ) (W : X.Opens) :
    coherentTwo s V p W →ₗ[K] coherentTwo s V (p + 1) W :=
  rowD (familyBicomplex s (fixedFamily V W)) 2 p

theorem coherentD_comp (p : ℕ) (W : X.Opens) :
    (coherentD s V (p + 1) W).comp (coherentD s V p W) = 0 :=
  rowD_comp (familyBicomplex s (fixedFamily V W)) 2 p

theorem coherentD_res (p : ℕ) {W U : X.Opens} (h : U ≤ W) :
    (coherentD s V p U).comp (coherentRes s V p h) =
      (coherentRes s V (p + 1) h).comp (coherentD s V p W) :=
  rowD_natural (fixedBicomplexRes s V h) 2 p

/-! The augmented column has the ambient forms in degree zero. -/

def augFixedObj (p : ℕ) (W : X.Opens) : ℕ → Type
  | 0 => deRhamSec s W p
  | q + 1 => cechObj s (fixedFamily V W) p q

instance (p : ℕ) (W : X.Opens) : ∀ q, AddCommGroup (augFixedObj s V p W q)
  | 0 => inferInstanceAs (AddCommGroup (deRhamSec s W p))
  | _ + 1 => inferInstanceAs (AddCommGroup (cechObj s (fixedFamily V W) p _))

instance (p : ℕ) (W : X.Opens) : ∀ q, Module K (augFixedObj s V p W q)
  | 0 => inferInstanceAs (Module K (deRhamSec s W p))
  | _ + 1 => inferInstanceAs (Module K (cechObj s (fixedFamily V W) p _))

def augFixedDV (p : ℕ) (W : X.Opens) :
    ∀ q, augFixedObj s V p W q →ₗ[K] augFixedObj s V p W (q + 1)
  | 0 => cechAug s (fixedFamily V W) W (fun _ ↦ inf_le_left) p
  | q + 1 => cechDiff s (fixedFamily V W) p q

theorem augFixedDV_comp (p : ℕ) (W : X.Opens) :
    ∀ q, (augFixedDV s V p W (q + 1)).comp (augFixedDV s V p W q) = 0
  | 0 => cechDiff_comp_cechAug s (fixedFamily V W) W (fun _ ↦ inf_le_left) p
  | q + 1 => cechDiff_comp_cechDiff s (fixedFamily V W) p q

def augFixedDH (W : X.Opens) (p : ℕ) :
    ∀ q, augFixedObj s V p W q →ₗ[K] augFixedObj s V (p + 1) W q
  | 0 => deRhamDiff K (Sec s W) p
  | q + 1 => familyDH s (fixedFamily V W) p q

def augFixedBicomplex (W : X.Opens) : KBicomplex K where
  obj p q := augFixedObj s V p W q
  dH := augFixedDH s V W
  dV := fun p ↦ augFixedDV s V p W
  dH_dH p q := by
    cases q with
    | zero => exact deRhamDiff_comp_eq_zero K (Sec s W) p
    | succ q => exact (familyBicomplex s (fixedFamily V W)).dH_dH p q
  dV_dV p := augFixedDV_comp s V p W
  comm p q := by
    cases q with
    | zero => exact LinearMap.ext fun x ↦ funext fun _ ↦ deRhamMap_diff _ p x
    | succ q => exact (familyBicomplex s (fixedFamily V W)).comm p q

def augFixedColumn (p : ℕ) (W : X.Opens) : KComplex K :=
  KBicomplexHom.colComplex (augFixedBicomplex s V W) p

def augFixedBicomplexRes {W U : X.Opens} (h : U ≤ W) :
    KBicomplexHom (augFixedBicomplex s V W) (augFixedBicomplex s V U) where
  map p q := match q with
    | 0 => deRhamSecRes s h p
    | q + 1 => (fixedBicomplexRes s V h).map p q
  commH p q x := by
    cases q with
    | zero => exact deRhamMap_diff _ p x
    | succ q => exact (fixedBicomplexRes s V h).commH p q x
  commV p q x := by
    cases q with
    | zero =>
      funext α
      exact (deRhamSecRes_comp_apply s _ _ p x).trans
        (deRhamSecRes_comp_apply s _ _ p x).symm
    | succ q => exact (fixedBicomplexRes s V h).commV p q x

theorem augFixedColumn_acyclic_of_exact (p : ℕ) (W : X.Opens)
    (hex : CechAugExact s (fixedFamily V W) W (fun _ ↦ inf_le_left) p) (n : ℤ) :
    Subsingleton ((augFixedColumn s V p W).H n) := by
  apply (KComplex.H_subsingleton_iff _ _).mpr
  intro x hx
  cases n with
  | negSucc _ =>
    have hz : x = 0 := Subsingleton.elim (α := PUnit) _ _
    rw [hz]
    exact Submodule.zero_mem _
  | ofNat q =>
    cases q with
    | zero =>
      have hz : x = 0 := hex.inj ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
      rw [hz]
      exact Submodule.zero_mem _
    | succ q =>
      apply ((augFixedColumn s V p W).mem_boundaries_succ_iff (q : ℤ) x).mpr
      cases q with
      | zero => exact hex.exact0 x hx
      | succ q => exact hex.exactSucc q x hx

theorem coherentTwo_eq_zero_of_exact (p : ℕ) (W : X.Opens)
    (hex : CechAugExact s (fixedFamily V W) W (fun _ ↦ inf_le_left) p)
    (x : coherentTwo s V p W) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
    exact ((fixedColumn s V p W).mem_boundaries_succ_iff 1 _).mpr
      (hex.exactSucc 1 x.val x.property)

theorem fixedFamily_covers {U W : X.Opens} (hcov : ⨆ i, V i = U) (hWU : W ≤ U) :
    ⨆ i, fixedFamily V W i = W := by
  change ⨆ i, W ⊓ V i = W
  rw [← inf_iSup_eq, hcov, inf_eq_left.mpr hWU]

theorem fixedAugExact_of_affine [X.IsSeparated] (p : ℕ) {U W : X.Opens}
    (hW : IsAffineOpen W) (hV : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i, V i = U) (hWU : W ≤ U) :
    CechAugExact s (fixedFamily V W) W (fun _ ↦ inf_le_left) p :=
  cechAugExact_of_affine s hW (fixedFamily V W) (fun i ↦ hW.inf (hV i))
    (fixedFamily_covers V hcov hWU) p

theorem augFixedColumn_acyclic_of_affine [X.IsSeparated] (p : ℕ) {U W : X.Opens}
    (hW : IsAffineOpen W) (hV : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i, V i = U) (hWU : W ≤ U) (n : ℤ) :
    Subsingleton ((augFixedColumn s V p W).H n) :=
  augFixedColumn_acyclic_of_exact s V p W
    (fixedAugExact_of_affine s V p hW hV hcov hWU) n

theorem coherentTwo_eq_zero_of_affine [X.IsSeparated] (p : ℕ) {U W : X.Opens}
    (hW : IsAffineOpen W) (hV : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i, V i = U) (hWU : W ≤ U) (x : coherentTwo s V p W) : x = 0 :=
  coherentTwo_eq_zero_of_exact s V p W (fixedAugExact_of_affine s V p hW hV hcov hWU) x

theorem columnH_neg (B : KBicomplex K) (p m : ℕ) :
    Subsingleton ((KBicomplexHom.colComplex B p).H (Int.negSucc m)) := by
  apply (KComplex.H_subsingleton_iff _ _).mpr
  intro x _
  have hz : x = 0 := Subsingleton.elim (α := PUnit) _ _
  rw [hz]
  exact Submodule.zero_mem _

theorem smartTruncIncl_col_injective (B : KBicomplex K) (r p : ℕ) (n : ℤ) :
    Function.Injective (((smartTruncIncl B r).colMap p).mapH n) := by
  cases n with
  | negSucc m =>
    have := columnH_neg (smartTrunc B r) p m
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  | ofNat q =>
    suffices hk : ∀ z, ((smartTruncIncl B r).colMap p).mapH (Int.ofNat q) z = 0 → z = 0 from
      fun x y h ↦ sub_eq_zero.mp (hk (x - y) (by rw [map_sub, h, sub_self]))
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      change (KBicomplexHom.colComplex (smartTrunc B r) p).mkH _ x.val x.property = 0
      apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
      by_cases hq : r < q
      · have hx : x.val = 0 := Subtype.ext (x.val.property.2 hq)
        rw [hx]
        exact Submodule.zero_mem _
      · have hb : x.val.val ∈ (KBicomplexHom.colComplex B p).boundaries (Int.ofNat q) :=
          (KComplex.mkH_eq_zero_iff _ _ _ _).mp hz
        cases q with
        | zero =>
          obtain ⟨y, hy⟩ := hb
          have hx : x.val = 0 := Subtype.ext hy.symm
          rw [hx]
          exact Submodule.zero_mem _
        | succ q =>
          obtain ⟨y, hy⟩ := ((KBicomplexHom.colComplex B p).mem_boundaries_succ_iff
            (Int.ofNat q) _).mp hb
          apply ((KBicomplexHom.colComplex (smartTrunc B r) p).mem_boundaries_succ_iff
            (Int.ofNat q) _).mpr
          refine ⟨⟨y, ⟨fun he ↦ ?_, fun ht ↦ ?_⟩⟩, Subtype.ext hy⟩
          · omega
          · omega

theorem smartTruncIncl_col_isQuasiIso (B : KBicomplex K) (r p : ℕ)
    (h : ∀ q : ℕ, r < q → Subsingleton ((KBicomplexHom.colComplex B p).H q)) :
    ((smartTruncIncl B r).colMap p).IsQuasiIso := by
  intro n
  refine ⟨smartTruncIncl_col_injective B r p n, ?_⟩
  cases n with
  | negSucc m =>
    have := columnH_neg B p m
    exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  | ofNat q =>
    by_cases hq : r < q
    · have := h q hq
      exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
    · intro z
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        refine ⟨(KBicomplexHom.colComplex (smartTrunc B r) p).mkH (Int.ofNat q)
          ⟨x.val, ⟨fun _ ↦ x.property, fun ht ↦ (hq ht).elim⟩⟩
          (Subtype.ext x.property), rfl⟩

private theorem rowColumn_dEq_zero (B : KBicomplex K) (r p : ℕ)
    {i j : ℤ} (h : i + 1 = j) :
    (KBicomplexHom.colComplex (cohomologyRow B r) p).dEq h = 0 := by
  subst j
  cases i <;> rfl

theorem cohomologyRow_colH_off (B : KBicomplex K) (r p q : ℕ) (hq : q ≠ r) :
    Subsingleton ((KBicomplexHom.colComplex (cohomologyRow B r) p).H q) := by
  apply (KComplex.H_subsingleton_iff _ _).mpr
  intro x _
  have hx : x = 0 := funext fun e ↦ (hq e.down).elim
  rw [hx]
  exact Submodule.zero_mem _

theorem smartProjection_col_isQuasiIso (B : KBicomplex K) (r p : ℕ)
    (h : ∀ q : ℕ, q ≠ r → Subsingleton ((KBicomplexHom.colComplex B p).H q)) :
    ((smartProjection B r).colMap p).IsQuasiIso := by
  intro n
  cases n with
  | negSucc m =>
    have := columnH_neg (smartTrunc B r) p m
    have := columnH_neg (cohomologyRow B r) p m
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat q =>
    by_cases hq : q = r
    · subst q
      have hk : ∀ z, ((smartProjection B r).colMap p).mapH (Int.ofNat r) z = 0 → z = 0 := by
        intro z hz
        apply smartTruncIncl_col_injective B r p (Int.ofNat r)
        rw [map_zero]
        induction z using Submodule.Quotient.induction_on with
        | H x =>
          have hb := (KComplex.mkH_eq_zero_iff _ _ _ _).mp hz
          obtain ⟨y, hy⟩ := hb
          rw [rowColumn_dEq_zero, LinearMap.zero_apply] at hy
          exact (congrFun hy ⟨rfl⟩).symm
      refine ⟨fun x y hxy ↦ sub_eq_zero.mp (hk (x - y) (by rw [map_sub, hxy, sub_self])), ?_⟩
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H y =>
        obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_surjective
          ((KBicomplexHom.colComplex B p).boundariesInCycles r)) (y.val ⟨rfl⟩)
        refine ⟨(KBicomplexHom.colComplex (smartTrunc B r) p).mkH (Int.ofNat r)
          ⟨x.val, ⟨fun _ ↦ x.property, fun ht ↦ (Nat.lt_irrefl _ ht).elim⟩⟩
          (Subtype.ext x.property), ?_⟩
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        exact funext fun _ ↦ hx
    · have := h q hq
      have := (smartTruncIncl_col_injective B r p (Int.ofNat q)).subsingleton
      have := cohomologyRow_colH_off B r p q hq
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

theorem commonCoverCol_isQuasiIso [X.IsSeparated] {k : ℕ} (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (p : ℕ) :
    (pureDoubleCechColMap s V D p).IsQuasiIso := by
  apply pureDoubleCechColMap_isQuasiIso
  intro a α
  have hA : IsAffineOpen (opensInter V α) := IsAffineOpen.iInf fun i ↦ hV (α i)
  apply cechAugExact_of_affine s hA _ (fun j ↦ hA.inf (hD j))
  rw [← inf_iSup_eq, ← hcov, inf_eq_left.mpr]
  exact (opensInter_le V α 0).trans (le_iSup V (α 0))

theorem commonCoverRow_isQuasiIso [X.IsSeparated] {k : ℕ} (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (p : ℕ) :
    (pureDoubleCechRowMap s V D p).IsQuasiIso := by
  apply pureDoubleCechRowMap_isQuasiIso
  intro b β
  have hA : IsAffineOpen (opensInter D β) := IsAffineOpen.iInf fun j ↦ hD (β j)
  apply cechAugExact_of_affine s hA _ (fun i ↦ (hV i).inf hA)
  rw [← iSup_inf_eq, hcov, inf_eq_right.mpr]
  exact (opensInter_le D β 0).trans (le_iSup D (β 0))

/-- Coefficient-level cover comparison through the double Čech complex.
The union need not be affine and neither family need refine the other. -/
def coefficientCoverEquiv [X.IsSeparated] {k : ℕ} (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (p : ℕ) (n : ℤ) :
    (cechCohomComplex s V p).H n ≃ₗ[K] (cechCohomComplex s D p).H n :=
  ((commonCoverCol_isQuasiIso s V D hV hD hcov p).equiv n).trans
    ((commonCoverRow_isQuasiIso s V D hV hD hcov p).equiv n).symm

theorem coefficientCoverEquiv_common [X.IsSeparated] {k : ℕ} (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (p : ℕ) (n : ℤ)
    (x : (cechCohomComplex s V p).H n) :
    (pureDoubleCechRowMap s V D p).mapH n
        (coefficientCoverEquiv s V D hV hD hcov p n x) =
      (pureDoubleCechColMap s V D p).mapH n x :=
  ((commonCoverRow_isQuasiIso s V D hV hD hcov p).equiv n).apply_symm_apply _

/-- The augmented support degree three is the unaugmented coherent degree two. -/
def augCoherentEquiv (p : ℕ) (W : X.Opens) :
    (augFixedColumn s V p W).H 3 ≃ₗ[K] coherentTwo s V p W :=
  LinearEquiv.refl K _

theorem augCoherentEquiv_derivative (p : ℕ) (W : X.Opens) :
    (coherentD s V p W).comp (augCoherentEquiv s V p W).toLinearMap =
      (augCoherentEquiv s V (p + 1) W).toLinearMap.comp
        (rowD (augFixedBicomplex s V W) 3 p) := rfl

def smartTruncMap {B C : KBicomplex K} (f : KBicomplexHom B C) (r : ℕ) :
    KBicomplexHom (smartTrunc B r) (smartTrunc C r) where
  map p q := (f.map p q).restrict fun x hx ↦
    ⟨fun he ↦ ((f.commV p q x).symm.trans (congrArg (f.map p (q + 1))
      (hx.1 he))).trans (map_zero _),
      fun ht ↦ (congrArg (f.map p q) (hx.2 ht)).trans (map_zero _)⟩
  commH p q x := Subtype.ext (f.commH p q x.val)
  commV p q x := Subtype.ext (f.commV p q x.val)

def cohomologyRowMap {B C : KBicomplex K} (f : KBicomplexHom B C) (r : ℕ) :
    KBicomplexHom (cohomologyRow B r) (cohomologyRow C r) where
  map p _ :=
    { toFun := fun x h ↦ (f.colMap p).mapH r (x h)
      map_add' := fun x y ↦ funext fun h ↦ map_add _ (x h) (y h)
      map_smul' := fun a x ↦ funext fun h ↦ map_smul _ a (x h) }
  commH p _ x := funext fun h ↦ (LinearMap.congr_fun (rowD_natural f r p) (x h)).symm
  commV p _ _ := funext fun _ ↦ map_zero ((f.colMap p).mapH r)

theorem smartTruncIncl_natural {B C : KBicomplex K} (f : KBicomplexHom B C)
    (r p : ℕ) :
    (f.colMap p).comp ((smartTruncIncl B r).colMap p) =
      ((smartTruncIncl C r).colMap p).comp ((smartTruncMap f r).colMap p) := by
  apply KChainMap.ext
  intro n
  cases n <;> rfl

theorem smartProjection_natural {B C : KBicomplex K} (f : KBicomplexHom B C)
    (r p : ℕ) :
    ((cohomologyRowMap f r).colMap p).comp ((smartProjection B r).colMap p) =
      ((smartProjection C r).colMap p).comp ((smartTruncMap f r).colMap p) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext e
    obtain ⟨rfl⟩ := e
    rfl

theorem augCoherentEquiv_restrict (p : ℕ) {W U : X.Opens} (h : U ≤ W) :
    (coherentRes s V p h).comp (augCoherentEquiv s V p W).toLinearMap =
      (augCoherentEquiv s V p U).toLinearMap.comp
        (((augFixedBicomplexRes s V h).colMap p).mapH 3) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

def augFixedRes (p : ℕ) {W U : X.Opens} (h : U ≤ W) :
    KChainMap (augFixedColumn s V p W) (augFixedColumn s V p U) :=
  (augFixedBicomplexRes s V h).colMap p

theorem augFixedRes_id (p : ℕ) (W : X.Opens) :
    augFixedRes s V p (le_refl W) = KChainMap.id (augFixedColumn s V p W) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    cases q with
    | zero => exact deRhamSecRes_id s W p
    | succ q =>
      exact LinearMap.ext fun x ↦ funext fun α ↦
        LinearMap.congr_fun (deRhamSecRes_id s (opensInter (fixedFamily V W) α) p) (x α)

theorem augFixedRes_comp (p : ℕ) {W U T : X.Opens} (h : U ≤ W) (h' : T ≤ U) :
    (augFixedRes s V p h').comp (augFixedRes s V p h) =
      augFixedRes s V p (h'.trans h) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    cases q with
    | zero => exact deRhamSecRes_comp s h' h p
    | succ q =>
      exact LinearMap.ext fun x ↦ funext fun _ ↦ deRhamSecRes_comp_apply s _ _ p _

def augFixedSystem (p : ℕ) : KComplexRestrictionSystem K X.Opens where
  obj := augFixedColumn s V p
  res := augFixedRes s V p
  res_id := augFixedRes_id s V p
  res_comp := augFixedRes_comp s V p

/-- The geometric input to this equivalence is column concentration. -/
def concentratedTotalEquiv (B : KBicomplex K) (r : ℕ)
    (h : ∀ p q : ℕ, q ≠ r → Subsingleton ((KBicomplexHom.colComplex B p).H q))
    (n : ℤ) : B.tot.H n ≃ₗ[K] (cohomologyRow B r).tot.H n :=
  totalRoofEquiv (smartTruncIncl B r) (smartProjection B r)
    (fun p ↦ smartTruncIncl_col_isQuasiIso B r p (fun q hq ↦ h p q (by omega)))
    (fun p ↦ smartProjection_col_isQuasiIso B r p (h p)) n

open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal

section PositiveNormalization

variable {F A : Type} [Field F] [CommRing A] [Algebra F A]

private instance fractionGroup (t : Fin 3 → A) (p : ℕ) :
    AddCommGroup (GenFrac (deRhamModule F A p) t) := genFracAddCommGroup t

private instance fractionModule (t : Fin 3 → A) (p : ℕ) :
    Module F (GenFrac (deRhamModule F A p) t) := inferInstance

/-- Negating the raw signed row map gives the positive geometric normalization
under the frozen fiber-to-augmented comparison. -/
def positiveNormalRowMap (t : Fin 3 → A) (a : ℕ) :
    deRhamModule F (A ⧸ Ideal.span (Set.range t)) a →ₗ[F]
      GenFrac (deRhamModule F A (3 + a)) t :=
  -signedNormalRowMap t a

theorem positiveNormalRowMap_eq (t : Fin 3 → A) (a : ℕ) :
    positiveNormalRowMap (F := F) t a = -((-1 : ℤ) ^ (3 * a) • normalRowMap t a) := rfl

theorem positiveNormalRowMap_diff (t : Fin 3 → A) (a : ℕ)
    (η : deRhamModule F (A ⧸ Ideal.span (Set.range t)) a) :
    d_row t (3 + a) (positiveNormalRowMap t a η) =
      positiveNormalRowMap t (a + 1) (deRhamDiff F _ a η) := by
  change d_row t (3 + a) (-signedNormalRowMap t a η) = -signedNormalRowMap t (a + 1) _
  rw [map_neg, d_row_signedNormalRowMap]

theorem positiveNormalRowMap_one (t : Fin 3 → A) :
    positiveNormalRowMap t 0 (deRhamOne (K := F)) = -genFrac (normalWedge t) t := by
  change -signedNormalRowMap t 0 deRhamOne = -genFrac (normalWedge t) t
  rw [signedNormalRowMap_one]

theorem positiveNormalRowMap_projection (t : Fin 3 → A) (a : ℕ) (ω : deRhamModule F A a) :
    positiveNormalRowMap t a
        (deRhamMap (Ideal.Quotient.mkₐ F (Ideal.span (Set.range t))) a ω) =
      -((-1 : ℤ) ^ (3 * a) • rightWedgeGenFrac t 3 a
        (normalRowMap t 0 (deRhamOne (K := F))) ω) := by
  change -signedNormalRowMap t a _ = _
  rw [signedNormalRowMap_projection]

theorem outerSign_shift_six (a : ℕ) : (-1 : ℤ) ^ (a + 6) = (-1 : ℤ) ^ a := by
  rw [pow_add]
  norm_num

end PositiveNormalization

def augFixedRoofEquiv_of_affine_le [X.IsSeparated] {U W : X.Opens}
    (hW : IsAffineOpen W) (hV : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i, V i = U) (hWU : W ≤ U) (n : ℤ) :
    (augFixedBicomplex s V W).tot.H n ≃ₗ[K]
      (cohomologyRow (augFixedBicomplex s V W) 3).tot.H n :=
  concentratedTotalEquiv (augFixedBicomplex s V W) 3
    (fun p q _ ↦ augFixedColumn_acyclic_of_affine s V p hW hV hcov hWU q) n

open QcrGysinClass

theorem ambientAugFixedColumn_acyclic_of_le (p : ℕ) {W : ambientXL.Opens}
    (hW : IsAffineOpen W) (hWU : W ≤ U_C) (n : ℤ) :
    Subsingleton ((augFixedColumn sAmbientXL CW.toAmbient p W).H n) :=
  augFixedColumn_acyclic_of_affine sAmbientXL CW.toAmbient p hW
    CW.toAmbient_isAffine CW.toAmbient_iSup hWU n

theorem ambientCoherentTwo_eq_zero_of_le (p : ℕ) {W : ambientXL.Opens}
    (hW : IsAffineOpen W) (hWU : W ≤ U_C)
    (x : coherentTwo sAmbientXL CW.toAmbient p W) : x = 0 :=
  coherentTwo_eq_zero_of_affine sAmbientXL CW.toAmbient p hW
    CW.toAmbient_isAffine CW.toAmbient_iSup hWU x

end QcrGysinBTGlobalCurveGysin
