import Proposal.QcrGysinBTGlobalCurveGysinBridge
import Proposal.QcrGysinBTGlobalSupportEnlarge

/-!
# Matrix transitions in coefficient Čech cohomology

All constructions below keep the form degree fixed. The ordered normal
orientation is `(0, 1, 2)` and the determinant transition has positive sign.
The minor cocycle is the chart-relative version of
`QcrGysinBTGlobalSupportEnlarge`; the ordered realization follows the
coefficient construction in `QcrGysinBTMVSourceGlue`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose QcrGysinBTCoherentRowGlobal
open QcrGysinBTMonicFractions
open scoped BigOperators TensorProduct

namespace QcrGysinBTMatrixUnionDet

attribute [local irreducible] coefficientCoverEquiv

section PrincipalUnions

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}

private theorem basicOpen_le_union_of_mem {r : ℕ} (t : Fin r → Sec s W)
    {a : Sec s W} (ha : a ∈ Ideal.span (Set.range t)) :
    X.basicOpen (secToΓ s W a) ≤ ⨆ k, basicOpenFam s t k := by
  let I : Ideal (Sec s W) := {
    carrier := {a | X.basicOpen (secToΓ s W a) ≤ ⨆ k, basicOpenFam s t k}
    zero_mem' := by simp only [map_zero, X.basicOpen_zero, Set.mem_ofPred_eq]; exact bot_le
    add_mem' := fun ha hb ↦ by
      change X.basicOpen (secToΓ s W (_ + _)) ≤ _
      rw [map_add]
      exact (X.basicOpen_add_le _ _).trans (sup_le ha hb)
    smul_mem' := fun r a ha ↦ by
      change X.basicOpen (secToΓ s W (r * a)) ≤ _
      rw [map_mul, X.basicOpen_mul]
      exact inf_le_right.trans ha }
  have hI : Ideal.span (Set.range t) ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact le_iSup (basicOpenFam s t) i
  exact hI ha

/-- Invertible changes of generators preserve the principal union on any chart. -/
theorem basicOpenFam_iSup_mulVec {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Sec s W)) (hM : IsUnit M.det)
    (t : Fin r → Sec s W) :
    (⨆ k, basicOpenFam s (M.mulVec t) k) = ⨆ k, basicOpenFam s t k := by
  have h := span_mulVec_eq M hM t
  apply le_antisymm
  · exact iSup_le fun i ↦ basicOpen_le_union_of_mem s t
      (h ▸ Ideal.subset_span (Set.mem_range_self i))
  · exact iSup_le fun i ↦ basicOpen_le_union_of_mem s (M.mulVec t)
      (h.symm ▸ Ideal.subset_span (Set.mem_range_self i))

end PrincipalUnions

local instance differentialGroup {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

local instance differentialBaseModule {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

local instance differentialSectionModule {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (p : ℕ) : Module A (deRhamModule K A p) := inferInstance

local instance differentialTower {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (p : ℕ) : IsScalarTower K A (deRhamModule K A p) := inferInstance

local instance differentialComm {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (p : ℕ) : SMulCommClass K A (deRhamModule K A p) := inferInstance

section CoefficientCocycles

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}

private theorem principal_res_isUnit {U : X.Opens} (a : Sec s W)
    (hU : U ≤ X.basicOpen (secToΓ s W a)) : IsUnit (secRes s (hU.trans (X.basicOpen_le _)) a) := by
  have h : IsUnit (secRes s (X.basicOpen_le (secToΓ s W a)) a) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ s W a)
  have h' := h.map (secRes s hU).toRingHom
  change IsUnit (secRes s hU (secRes s (X.basicOpen_le (secToΓ s W a)) a)) at h'
  rw [← AlgHom.comp_apply, secRes_comp] at h'
  exact h'

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap secRes

private def principalFraction {n : ℕ} (U : X.Opens) (hU : U ≤ W) (d : Fin n → Sec s W)
    (a : Sec s W) {p : ℕ} (ω : deRhamSec s W p) : deRhamSec s U p :=
  (secRes s hU a *
    ∏ i, Ring.inverse (secRes s hU (d i))) •
    deRhamSecRes s hU p ω

private theorem principalFraction_res {n : ℕ} {U V : X.Opens} (h : U ≤ V) (hV : V ≤ W)
    (d : Fin n → Sec s W) (a : Sec s W) {p : ℕ} (ω : deRhamSec s W p)
    (hd : ∀ i, V ≤ X.basicOpen (secToΓ s W (d i))) :
    deRhamSecRes s h p (principalFraction s V hV d a ω) = principalFraction s U (h.trans hV) d a ω := by
  unfold principalFraction
  rw [deRhamSecRes_smul, map_mul, map_prod, deRhamSecRes_comp_apply]
  simp_rw [(principal_res_isUnit s _ (hd _)).map_ringInverse (secRes s h),
    ← AlgHom.comp_apply, secRes_comp]

/-- The maximal-minor first-power cochain on the principal family specified
by the rows of `R`. Taking `R` to consist of the identity rows followed by
the rows of a change matrix gives the finite union-cover construction. -/
def determinantCechCochain {k q : ℕ}
    (R : Matrix (Fin k) (Fin (q + 1)) (Sec s W)) (f : Fin (q + 1) → Sec s W)
    {p : ℕ} (ω : deRhamSec s W p) :
    cechObj s (basicOpenFam s (R.mulVec f)) p q :=
  fun α ↦ principalFraction s (opensInter (basicOpenFam s (R.mulVec f)) α)
    (opensInter_le_of_le (basicOpenFam_le s (R.mulVec f)) α)
    (fun i ↦ (R.mulVec f) (α i)) (R.submatrix α id).det ω

/-- The first-power fraction with its alternating orientation. -/
def firstPowerCechCochain {q : ℕ} (f : Fin (q + 1) → Sec s W)
    {p : ℕ} (ω : deRhamSec s W p) : cechObj s (basicOpenFam s f) p q :=
  fun α ↦ principalFraction s (opensInter (basicOpenFam s f) α)
    (opensInter_le_of_le (basicOpenFam_le s f) α) (f ∘ α)
    ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).submatrix α id).det ω

/-- On the square new-row subfamily the numerator is multiplied by `det M`,
including on repeated and permuted Čech tuples. -/
theorem determinantCechCochain_square {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W))
    (f : Fin (q + 1) → Sec s W) {p : ℕ} (ω : deRhamSec s W p) :
    determinantCechCochain s M f ω = firstPowerCechCochain s (M.mulVec f) (M.det • ω) := by
  funext α
  unfold determinantCechCochain firstPowerCechCochain principalFraction
  rw [determinant_submatrix_rows, map_mul, deRhamSecRes_smul, ← mul_smul]
  simp only [Function.comp_apply]
  congr 1
  ring

/-- The first-power determinant construction is an actual algebraic Čech cocycle. -/
theorem determinantCechCochain_closed {k q : ℕ}
    (R : Matrix (Fin k) (Fin (q + 1)) (Sec s W)) (f : Fin (q + 1) → Sec s W)
    {p : ℕ} (ω : deRhamSec s W p) :
    cechDiff s (basicOpenFam s (R.mulVec f)) p q
      (determinantCechCochain s R f ω) = 0 := by
  funext α
  let V := basicOpenFam s (R.mulVec f)
  let U := opensInter V α
  let hU : U ≤ W := opensInter_le_of_le (basicOpenFam_le s (R.mulVec f)) α
  let φ : Sec s W →+* Sec s U := (secRes s hU).toRingHom
  let R' : Matrix (Fin (q + 2)) (Fin (q + 1)) (Sec s U) := (R.submatrix α id).map φ
  have hg (i : Fin (q + 2)) : R'.mulVec (φ ∘ f) i = φ ((R.mulVec f) (α i)) := by
    simp [R', Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hu (i : Fin (q + 2)) : IsUnit (φ ((R.mulVec f) (α i))) :=
    principal_res_isUnit s _ (opensInter_le V α i)
  have hc := determinant_fraction_cocycle R' (φ ∘ f)
    (fun i ↦ (hg i).symm ▸ hu i) (deRhamSecRes s hU p ω)
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    deRhamSecRes s (opensInter_le_face V α i) p
      (principalFraction s (opensInter V (α ∘ i.succAbove))
        (opensInter_le_of_le (basicOpenFam_le s (R.mulVec f)) (α ∘ i.succAbove))
        (fun j ↦ (R.mulVec f) (α (i.succAbove j)))
        (R.submatrix (α ∘ i.succAbove) id).det ω)) = 0
  have hres (i : Fin (q + 2)) := principalFraction_res s (opensInter_le_face V α i)
    (opensInter_le_of_le (basicOpenFam_le s (R.mulVec f)) (α ∘ i.succAbove))
    (fun j ↦ (R.mulVec f) (α (i.succAbove j)))
    (R.submatrix (α ∘ i.succAbove) id).det ω
    (fun j ↦ opensInter_le V (α ∘ i.succAbove) j)
  refine (Finset.sum_congr rfl (fun i _ ↦
    congrArg (fun x ↦ (-1 : ℤ) ^ i.val • x) (hres i))).trans ?_
  have hdet (i : Fin (q + 2)) : (R'.submatrix i.succAbove id).det =
      φ ((R.submatrix (α ∘ i.succAbove) id).det) := by
    exact (φ.map_det _).symm
  simp_rw [hg, hdet] at hc
  exact hc

theorem firstPowerCechCochain_closed {q : ℕ} (f : Fin (q + 1) → Sec s W)
    {p : ℕ} (ω : deRhamSec s W p) :
    cechDiff s (basicOpenFam s f) p q (firstPowerCechCochain s f ω) = 0 := by
  have hc : ∀ g : Fin (q + 1) → Sec s W,
      g = (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).mulVec f →
      cechDiff s (basicOpenFam s g) p q
        (fun α ↦ principalFraction s (opensInter (basicOpenFam s g) α)
          (opensInter_le_of_le (basicOpenFam_le s g) α) (g ∘ α)
          ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).submatrix α id).det ω) = 0 := by
    intro g hg
    subst g
    exact determinantCechCochain_closed s
      (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)) f ω
  exact hc f (Matrix.one_mulVec f).symm

/-- Restricting the determinant cocycle selects the corresponding matrix rows. -/
theorem determinantCechCochain_restrict {a b q : ℕ}
    (R : Matrix (Fin a) (Fin (q + 1)) (Sec s W))
    (S : Matrix (Fin b) (Fin (q + 1)) (Sec s W)) (f : Fin (q + 1) → Sec s W)
    (ρ : Fin b → Fin a) (hrows : ∀ i, R (ρ i) = S i)
    (hρ : ∀ i, basicOpenFam s (S.mulVec f) i ≤ basicOpenFam s (R.mulVec f) (ρ i))
    {p : ℕ} (ω : deRhamSec s W p) :
    familyCechRestriction s (basicOpenFam s (R.mulVec f)) (basicOpenFam s (S.mulVec f))
      ρ hρ p q (determinantCechCochain s R f ω) = determinantCechCochain s S f ω := by
  funext α
  change deRhamSecRes s _ p (principalFraction s _ _ _ _ ω) = principalFraction s _ _ _ _ ω
  erw [principalFraction_res s _ _ _ _ ω
    (fun j ↦ opensInter_le (basicOpenFam s (R.mulVec f)) (ρ ∘ α) j)]
  have hd : (fun j ↦ (R.mulVec f) (ρ (α j))) = (fun j ↦ (S.mulVec f) (α j)) := by
    funext j
    exact congrArg (fun r ↦ r ⬝ᵥ f) (hrows (α j))
  have hn : R.submatrix (ρ ∘ α) id = S.submatrix α id := by
    ext i j
    exact congrFun (hrows (α i)) j
  simp only [Function.comp_apply]
  rw [hd, hn]

/-- The class of the finite maximal-minor cocycle in the existing Čech complex. -/
def determinantCechClass {k : ℕ}
    (R : Matrix (Fin k) (Fin 3) (Sec s W)) (f : Fin 3 → Sec s W)
    {p : ℕ} (ω : deRhamSec s W p) :
    (cechCohomComplex s (basicOpenFam s (R.mulVec f)) p).H 2 :=
  (cechCohomComplex s (basicOpenFam s (R.mulVec f)) p).mkH 2
    (determinantCechCochain s R f ω) (determinantCechCochain_closed s R f ω)

/-- The degree-two class of an oriented three-generator first-power fraction. -/
def firstPowerCechClass (f : Fin 3 → Sec s W)
    {p : ℕ} (ω : deRhamSec s W p) :
    (cechCohomComplex s (basicOpenFam s f) p).H 2 :=
  (cechCohomComplex s (basicOpenFam s f) p).mkH 2
    (firstPowerCechCochain s f ω) (firstPowerCechCochain_closed s f ω)

end CoefficientCocycles

private theorem signed_three {T : Type} [AddCommGroup T] (x y z : T) :
    (-1 : ℤ) ^ (0 : Fin 3).val • x + (-1 : ℤ) ^ (1 : Fin 3).val • y +
      (-1 : ℤ) ^ (2 : Fin 3).val • z = x - y + z := by
  norm_num
  exact (sub_eq_add_neg x y).symm

private theorem signed_two {T : Type} [AddCommGroup T] (x y : T) :
    (-1 : ℤ) ^ (0 : Fin 2).val • x + (-1 : ℤ) ^ (1 : Fin 2).val • y = x - y := by
  norm_num
  exact (sub_eq_add_neg x y).symm

private theorem four_term_eq_zero {T : Type} [AddCommGroup T]
    {a b c d a' b' c' d' : T} (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d')
    (hz : a' - b' + c' - d' = 0) : a - b + c - d = 0 := by
  simpa only [h0, h1, h2, h3] using hz

private theorem rotate_four {T : Type} [AddCommGroup T] {a b c d : T}
    (h : a - b + c - d = 0) : b - c + d - a = 0 := by
  calc
    _ = -(a - b + c - d) := by abel
    _ = 0 := by rw [h, neg_zero]

private theorem signed_sum_three {T : Type} [AddCommGroup T] (f : Fin 3 → T) :
    (∑ i, (-1 : ℤ) ^ i.val • f i) = f 0 - f 1 + f 2 := by
  rw [Fin.sum_univ_three, signed_three]

private theorem signed_sum_two {T : Type} [AddCommGroup T] (f : Fin 2 → T) :
    (∑ i, (-1 : ℤ) ^ i.val • f i) = f 0 - f 1 := by
  rw [Fin.sum_univ_two, signed_two]

private theorem pair_four_term_eq_zero {T : Type} [AddCommGroup T]
    {a b c d a' b' c' d' : T} (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d')
    (hz : a' - b' + c' - d' = 0) : (a - b) + (c - d) = 0 := by
  rw [← add_sub_assoc]
  exact four_term_eq_zero h0 h1 h2 h3 hz

private theorem tot_two_ext {K : Type} [CommRing K] {B : KBicomplex K}
    {u v : B.totObj 2}
    (h20 : u 2 0 ⟨rfl⟩ = v 2 0 ⟨rfl⟩)
    (h11 : u 1 1 ⟨rfl⟩ = v 1 1 ⟨rfl⟩)
    (h02 : u 0 2 ⟨rfl⟩ = v 0 2 ⟨rfl⟩) : u = v := by
  funext a b h
  have hab : a + b = 2 := h.down
  have hcases : a = 2 ∧ b = 0 ∨ a = 1 ∧ b = 1 ∨ a = 0 ∧ b = 2 := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h20
  · exact h11
  · exact h02

section AbstractBoundary

variable {K : Type} [CommRing K] (B : KBicomplex K) (x : B.obj 1 0) (y : B.obj 0 1)

private def boundaryOne : B.totObj 1 :=
  B.totSingle (by decide : 1 + 0 = 1) x - B.totSingle (by decide : 0 + 1 = 1) y

private theorem boundaryOne_d20 (h : PLift (2 + 0 = 1 + 1)) :
    B.totD 1 (boundaryOne B x y) 2 0 h = B.dH 1 0 x := by
  rw [KBicomplex.totD_succ_zero]
  simp [boundaryOne, KBicomplex.totSingle]

private theorem boundaryOne_d11 (h : PLift (1 + 1 = 1 + 1)) :
    B.totD 1 (boundaryOne B x y) 1 1 h = -(B.dH 0 1 y) - B.dV 1 0 x := by
  rw [KBicomplex.totD_succ_succ]
  simp [boundaryOne, KBicomplex.totSingle, sub_eq_add_neg]

private theorem boundaryOne_d02 (h : PLift (0 + 2 = 1 + 1)) :
    B.totD 1 (boundaryOne B x y) 0 2 h = -(B.dV 0 1 y) := by
  rw [KBicomplex.totD_zero_succ]
  simp [boundaryOne, KBicomplex.totSingle]

private theorem boundaryOne_eq_aug
    (A A' : ℕ → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (A' n)] [∀ n, Module K (A' n)]
    (dA : ∀ n, A n →ₗ[K] A (n + 1)) (hdA : ∀ n, (dA (n + 1)).comp (dA n) = 0)
    (ε : ∀ n, A n →ₗ[K] B.obj n 0)
    (hεH : ∀ n, (B.dH n 0).comp (ε n) = (ε (n + 1)).comp (dA n))
    (hεV : ∀ n, (B.dV n 0).comp (ε n) = 0)
    (dA' : ∀ n, A' n →ₗ[K] A' (n + 1)) (hdA' : ∀ n, (dA' (n + 1)).comp (dA' n) = 0)
    (ε' : ∀ n, A' n →ₗ[K] B.obj 0 n)
    (hεV' : ∀ n, (B.dV 0 n).comp (ε' n) = (ε' (n + 1)).comp (dA' n))
    (hεH' : ∀ n, (B.dH 0 n).comp (ε' n) = 0)
    (c : A 2) (c' : A' 2)
    (h20 : B.dH 1 0 x = ε 2 c)
    (h11 : B.dH 0 1 y + B.dV 1 0 x = 0)
    (h02 : B.dV 0 1 y = ε' 2 c') :
    B.totD 1 (boundaryOne B x y) =
      (B.augToTot A dA hdA ε hεH hεV).f 2 c -
      (B.augRowToTot A' dA' hdA' ε' hεV' hεH').f 2 c' := by
  apply tot_two_ext
  · refine (boundaryOne_d20 B x y ⟨rfl⟩).trans ?_
    change B.dH 1 0 x = ε 2 c - (-1 : ℤ) ^ (2 * 0) • 0
    simpa only [smul_zero, sub_zero] using h20
  · refine (boundaryOne_d11 B x y ⟨rfl⟩).trans ?_
    change -(B.dH 0 1 y) - B.dV 1 0 x = 0 - (-1 : ℤ) • 0
    simp only [smul_zero, sub_zero]
    rw [sub_eq_add_neg, ← neg_add, neg_eq_zero]
    exact h11
  · refine (boundaryOne_d02 B x y ⟨rfl⟩).trans ?_
    change -(B.dV 0 1 y) = 0 - (1 : ℤ) • ε' 2 c'
    simpa only [zero_sub, one_smul] using congrArg Neg.neg h02

end AbstractBoundary

private def coeffInter {L : Type} [CompleteLattice L] {m q : ℕ}
    (V : Fin m → L) (α : Fin (q + 1) → Fin m) : L := ⨅ i, V (α i)

private theorem coeffInter_le {L : Type} [CompleteLattice L] {m q : ℕ}
    (V : Fin m → L) (α : Fin (q + 1) → Fin m) (i : Fin (q + 1)) :
    coeffInter V α ≤ V (α i) := iInf_le _ i

private theorem coeffInter_le_face {L : Type} [CompleteLattice L] {m q : ℕ}
    (V : Fin m → L) (α : Fin (q + 2) → Fin m) (i : Fin (q + 2)) :
    coeffInter V α ≤ coeffInter V (α ∘ i.succAbove) :=
  le_iInf fun j ↦ coeffInter_le V α (i.succAbove j)

/- The union-cover calculation only uses an additive coefficient presheaf.  Keeping
its coefficients abstract also keeps the resulting proof terms small. -/
private theorem le_coeffInter_three {L : Type} [CompleteLattice L] {r : ℕ}
    (R : Fin r → L) (i j k : Fin r) {T : L}
    (hi : T ≤ R i) (hj : T ≤ R j) (hk : T ≤ R k) :
    T ≤ coeffInter R ![i, j, k] :=
  le_iInf (Fin.cases hi (Fin.cases hj (Fin.cases hk (fun i ↦ Fin.elim0 i))))

private theorem le_coeffInter_four {L : Type} [CompleteLattice L] {r : ℕ}
    (R : Fin r → L) (i j k l : Fin r) {T : L}
    (hi : T ≤ R i) (hj : T ≤ R j) (hk : T ≤ R k) (hl : T ≤ R l) :
    T ≤ coeffInter R ![i, j, k, l] :=
  le_iInf (Fin.cases hi (Fin.cases hj (Fin.cases hk (Fin.cases hl (fun i ↦ Fin.elim0 i)))))

private theorem vec_three_eq {A : Type} (f g : Fin 3 → A)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext (Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun i ↦ Fin.elim0 i))))

private structure Coefficients (L : Type) [CompleteLattice L] where
  obj : L → Type
  [group : ∀ T, AddCommGroup (obj T)]
  res : ∀ {T T' : L}, T ≤ T' → obj T' →+ obj T
  res_comp : ∀ {T T' T'' : L} (h : T ≤ T') (h' : T' ≤ T'') (x : obj T''),
    res h (res h' x) = res (h.trans h') x

attribute [instance] Coefficients.group

private abbrev coeffCechObj {L : Type} [CompleteLattice L] (P : Coefficients L) {r : ℕ}
    (R : Fin r → L) (q : ℕ) :=
  (α : Fin (q + 1) → Fin r) → P.obj (coeffInter R α)

private def coeffDiff {L : Type} [CompleteLattice L] (P : Coefficients L) {r : ℕ}
    (R : Fin r → L) (q : ℕ) (c : coeffCechObj P R q) : coeffCechObj P R (q + 1) :=
  fun α ↦ ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    P.res (coeffInter_le_face R α i) (c (α ∘ i.succAbove))

private abbrev coeffDoubleObj {L : Type} [CompleteLattice L] (P : Coefficients L) {m k : ℕ}
    (V : Fin m → L) (D : Fin k → L) (a b : ℕ) :=
  (α : Fin (a + 1) → Fin m) → (β : Fin (b + 1) → Fin k) →
    P.obj (coeffInter V α ⊓ coeffInter D β)

private def coeffDH {L : Type} [CompleteLattice L] (P : Coefficients L) {m k : ℕ}
    (V : Fin m → L) (D : Fin k → L) (a b : ℕ)
    (x : coeffDoubleObj P V D a b) : coeffDoubleObj P V D (a + 1) b :=
  fun α β ↦ ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val •
    P.res (inf_le_inf_right (coeffInter D β) (coeffInter_le_face V α i))
      (x (α ∘ i.succAbove) β)

private def coeffDV {L : Type} [CompleteLattice L] (P : Coefficients L) {m k : ℕ}
    (V : Fin m → L) (D : Fin k → L) (a b : ℕ)
    (x : coeffDoubleObj P V D a b) : coeffDoubleObj P V D a (b + 1) :=
  fun α β ↦ ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val •
    P.res (inf_le_inf_left (coeffInter V α) (coeffInter_le_face D β i))
      (x α (β ∘ i.succAbove))

section AdditiveCommonCover

variable {L : Type} [CompleteLattice L] (P : Coefficients L)
variable {r m k : ℕ} (R : Fin r → L) (V : Fin m → L)
variable (D : Fin k → L) (ρ : Fin m → Fin r) (σ : Fin k → Fin r)
variable (hρ : ∀ i, V i ≤ R (ρ i)) (hσ : ∀ i, D i ≤ R (σ i))

private def cechValue {q : ℕ} (c : coeffCechObj P R q) {T : L}
    (γ : Fin (q + 1) → Fin r) (hT : T ≤ coeffInter R γ) : P.obj T :=
  P.res hT (c γ)

private theorem res_cechValue {q : ℕ} (c : coeffCechObj P R q) {T T' : L}
    (γ : Fin (q + 1) → Fin r) (h : T ≤ T') (hT' : T' ≤ coeffInter R γ) :
    P.res h (cechValue P R c γ hT') = cechValue P R c γ (h.trans hT') :=
  P.res_comp h hT' (c γ)

private theorem cechValue_congr {q : ℕ} (c : coeffCechObj P R q) {T : L}
    {γ γ' : Fin (q + 1) → Fin r} (he : γ = γ')
    (hT : T ≤ coeffInter R γ) (hT' : T ≤ coeffInter R γ') :
    cechValue P R c γ hT = cechValue P R c γ' hT' := by
  subst γ'
  rfl

attribute [local irreducible] cechValue

include hρ hσ in
private theorem mixed10_le (α : Fin 2 → Fin m) (β : Fin 1 → Fin k) :
    coeffInter V α ⊓ coeffInter D β ≤ coeffInter R ![ρ (α 0), ρ (α 1), σ (β 0)] := by
  exact le_coeffInter_three R _ _ _
    (inf_le_left.trans ((coeffInter_le V α 0).trans (hρ _)))
    (inf_le_left.trans ((coeffInter_le V α 1).trans (hρ _)))
    (inf_le_right.trans ((coeffInter_le D β 0).trans (hσ _)))

include hρ hσ in
private theorem mixed01_le (α : Fin 1 → Fin m) (β : Fin 2 → Fin k) :
    coeffInter V α ⊓ coeffInter D β ≤ coeffInter R ![ρ (α 0), σ (β 0), σ (β 1)] := by
  exact le_coeffInter_three R _ _ _
    (inf_le_left.trans ((coeffInter_le V α 0).trans (hρ _)))
    (inf_le_right.trans ((coeffInter_le D β 0).trans (hσ _)))
    (inf_le_right.trans ((coeffInter_le D β 1).trans (hσ _)))

private def mixed10 (c : coeffCechObj P R 2) : coeffDoubleObj P V D 1 0 :=
  fun α β ↦ cechValue P R c ![ρ (α 0), ρ (α 1), σ (β 0)]
    (mixed10_le R V D ρ σ hρ hσ α β)

private def mixed01 (c : coeffCechObj P R 2) : coeffDoubleObj P V D 0 1 :=
  fun α β ↦ cechValue P R c ![ρ (α 0), σ (β 0), σ (β 1)]
    (mixed01_le R V D ρ σ hρ hσ α β)

private theorem restrict_cocycle (c : coeffCechObj P R 2) (hc : coeffDiff P R 2 c = 0)
    {T : L} (γ : Fin 4 → Fin r) (hT : T ≤ coeffInter R γ) :
    (∑ i : Fin 4, (-1 : ℤ) ^ i.val •
      cechValue P R c (γ ∘ i.succAbove) (hT.trans (coeffInter_le_face R γ i))) = 0 := by
  unfold cechValue
  have h := congrArg (P.res hT) (congrFun hc γ)
  change P.res hT (∑ i : Fin 4, (-1 : ℤ) ^ i.val •
    P.res (coeffInter_le_face R γ i) (c (γ ∘ i.succAbove))) =
    P.res hT 0 at h
  simpa only [map_sum, map_zsmul, Coefficients.res_comp, map_zero] using h

private theorem face4_0 {A : Type} (γ : Fin 4 → A) :
    γ ∘ (0 : Fin 4).succAbove = ![γ 1, γ 2, γ 3] := by
  exact vec_three_eq _ _ rfl rfl rfl

private theorem face4_1 {A : Type} (γ : Fin 4 → A) :
    γ ∘ (1 : Fin 4).succAbove = ![γ 0, γ 2, γ 3] := by
  exact vec_three_eq _ _ rfl rfl rfl

private theorem face4_2 {A : Type} (γ : Fin 4 → A) :
    γ ∘ (2 : Fin 4).succAbove = ![γ 0, γ 1, γ 3] := by
  exact vec_three_eq _ _ rfl rfl rfl

private theorem face4_3 {A : Type} (γ : Fin 4 → A) :
    γ ∘ (3 : Fin 4).succAbove = ![γ 0, γ 1, γ 2] := by
  exact vec_three_eq _ _ rfl rfl rfl

private theorem triple_le {T : L} (γ : Fin 4 → Fin r)
    (hT : T ≤ coeffInter R γ) (i j k : Fin 4) :
    T ≤ coeffInter R ![γ i, γ j, γ k] := by
  exact le_coeffInter_three R _ _ _
    (hT.trans (coeffInter_le R γ i))
    (hT.trans (coeffInter_le R γ j))
    (hT.trans (coeffInter_le R γ k))

private theorem restrict_cocycle_four (c : coeffCechObj P R 2) (hc : coeffDiff P R 2 c = 0)
    {T : L} (γ : Fin 4 → Fin r) (hT : T ≤ coeffInter R γ) :
    cechValue P R c ![γ 1, γ 2, γ 3] (triple_le R γ hT 1 2 3) -
    cechValue P R c ![γ 0, γ 2, γ 3] (triple_le R γ hT 0 2 3) +
    cechValue P R c ![γ 0, γ 1, γ 3] (triple_le R γ hT 0 1 3) -
    cechValue P R c ![γ 0, γ 1, γ 2] (triple_le R γ hT 0 1 2) = 0 := by
  have hz := restrict_cocycle P R c hc γ hT
  rw [Fin.sum_univ_four] at hz
  rw [cechValue_congr P R c (face4_0 γ) _ (triple_le R γ hT 1 2 3),
    cechValue_congr P R c (face4_1 γ) _ (triple_le R γ hT 0 2 3),
    cechValue_congr P R c (face4_2 γ) _ (triple_le R γ hT 0 1 3),
    cechValue_congr P R c (face4_3 γ) _ (triple_le R γ hT 0 1 2)] at hz
  norm_num only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, neg_one_sq,
    show (-1 : ℤ) ^ 3 = -1 by decide, one_smul, neg_smul] at hz
  simpa only [sub_eq_add_neg] using hz

private theorem dh_apply (a b : ℕ) (x : coeffDoubleObj P V D a b)
    (α : Fin (a + 2) → Fin m) (β : Fin (b + 1) → Fin k) :
    coeffDH P V D a b x α β =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • P.res
        (inf_le_inf_right (coeffInter D β) (coeffInter_le_face V α i))
          (x (α ∘ i.succAbove) β) := rfl

private theorem refinement_le {a b q : ℕ} (E : Fin a → L) (F : Fin b → L)
    (τ : Fin b → Fin a) (hτ : ∀ i, F i ≤ E (τ i)) (α : Fin (q + 1) → Fin b) :
    coeffInter F α ≤ coeffInter E (τ ∘ α) :=
  le_iInf fun i ↦ (coeffInter_le F α i).trans (hτ (α i))

private theorem dv_apply (a b : ℕ) (x : coeffDoubleObj P V D a b)
    (α : Fin (a + 1) → Fin m) (β : Fin (b + 2) → Fin k) :
    coeffDV P V D a b x α β =
      ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.val • P.res
        (inf_le_inf_left (coeffInter V α) (coeffInter_le_face D β i))
          (x α (β ∘ i.succAbove)) := rfl

private theorem dh10_formula (c : coeffCechObj P R 2) (α : Fin 3 → Fin m) (β : Fin 1 → Fin k) :
    coeffDH P V D 1 0 (mixed10 P R V D ρ σ hρ hσ c) α β =
      ∑ i : Fin 3, (-1 : ℤ) ^ i.val •
        cechValue P R c ![ρ (α (i.succAbove 0)), ρ (α (i.succAbove 1)), σ (β 0)]
          ((inf_le_inf_right (coeffInter D β) (coeffInter_le_face V α i)).trans
            (mixed10_le R V D ρ σ hρ hσ (α ∘ i.succAbove) β)) := by
  refine (dh_apply P V D 1 0 (mixed10 P R V D ρ σ hρ hσ c) α β).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x ↦ (-1 : ℤ) ^ i.val • x)
    (res_cechValue P R c _ _ _)

private theorem dh01_formula (c : coeffCechObj P R 2) (α : Fin 2 → Fin m) (β : Fin 2 → Fin k) :
    coeffDH P V D 0 1 (mixed01 P R V D ρ σ hρ hσ c) α β =
      ∑ i : Fin 2, (-1 : ℤ) ^ i.val •
        cechValue P R c ![ρ (α (i.succAbove 0)), σ (β 0), σ (β 1)]
          ((inf_le_inf_right (coeffInter D β) (coeffInter_le_face V α i)).trans
            (mixed01_le R V D ρ σ hρ hσ (α ∘ i.succAbove) β)) := by
  refine (dh_apply P V D 0 1 (mixed01 P R V D ρ σ hρ hσ c) α β).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x ↦ (-1 : ℤ) ^ i.val • x)
    (res_cechValue P R c _ _ _)

private theorem dv10_formula (c : coeffCechObj P R 2) (α : Fin 2 → Fin m) (β : Fin 2 → Fin k) :
    coeffDV P V D 1 0 (mixed10 P R V D ρ σ hρ hσ c) α β =
      ∑ i : Fin 2, (-1 : ℤ) ^ i.val •
        cechValue P R c ![ρ (α 0), ρ (α 1), σ (β (i.succAbove 0))]
          ((inf_le_inf_left (coeffInter V α) (coeffInter_le_face D β i)).trans
            (mixed10_le R V D ρ σ hρ hσ α (β ∘ i.succAbove))) := by
  refine (dv_apply P V D 1 0 (mixed10 P R V D ρ σ hρ hσ c) α β).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x ↦ (-1 : ℤ) ^ i.val • x)
    (res_cechValue P R c _ _ _)

private theorem dv01_formula (c : coeffCechObj P R 2) (α : Fin 1 → Fin m) (β : Fin 3 → Fin k) :
    coeffDV P V D 0 1 (mixed01 P R V D ρ σ hρ hσ c) α β =
      ∑ i : Fin 3, (-1 : ℤ) ^ i.val •
        cechValue P R c ![ρ (α 0), σ (β (i.succAbove 0)), σ (β (i.succAbove 1))]
          ((inf_le_inf_left (coeffInter V α) (coeffInter_le_face D β i)).trans
            (mixed01_le R V D ρ σ hρ hσ α (β ∘ i.succAbove))) := by
  refine (dv_apply P V D 0 1 (mixed01 P R V D ρ σ hρ hσ c) α β).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x ↦ (-1 : ℤ) ^ i.val • x)
    (res_cechValue P R c _ _ _)

private theorem res_refinement_value {a b q : ℕ} (E : Fin a → L) (F : Fin b → L)
    (τ : Fin b → Fin a) (hτ : ∀ i, F i ≤ E (τ i))
    (c : coeffCechObj P E q) (α : Fin (q + 1) → Fin b) {T : L} (h : T ≤ coeffInter F α) :
    P.res h (P.res (refinement_le E F τ hτ α) (c (τ ∘ α))) =
      cechValue P E c (τ ∘ α) (h.trans (refinement_le E F τ hτ α)) :=
  by
    unfold cechValue
    exact P.res_comp h (refinement_le E F τ hτ α) (c (τ ∘ α))

attribute [local irreducible] mixed10 mixed01 coeffDH coeffDV coeffDiff

private theorem mixed_d20 (c : coeffCechObj P R 2) (hc : coeffDiff P R 2 c = 0)
    (α : Fin 3 → Fin m) (β : Fin 1 → Fin k) :
    coeffDH P V D 1 0 (mixed10 P R V D ρ σ hρ hσ c) α β =
      P.res inf_le_left (P.res (refinement_le R V ρ hρ α) (c (ρ ∘ α))) := by
  let γ : Fin 4 → Fin r := ![ρ (α 0), ρ (α 1), ρ (α 2), σ (β 0)]
  have hγ : coeffInter V α ⊓ coeffInter D β ≤ coeffInter R γ := by
    exact le_coeffInter_four R _ _ _ _
      (inf_le_left.trans ((coeffInter_le V α 0).trans (hρ _)))
      (inf_le_left.trans ((coeffInter_le V α 1).trans (hρ _)))
      (inf_le_left.trans ((coeffInter_le V α 2).trans (hρ _)))
      (inf_le_right.trans ((coeffInter_le D β 0).trans (hσ _)))
  have hz := restrict_cocycle_four P R c hc γ hγ
  have he := (dh10_formula P R V D ρ σ hρ hσ c α β).trans (signed_sum_three _)
  refine he.trans (sub_eq_zero.mp ?_)
  have hα : ρ ∘ α = ![γ 0, γ 1, γ 2] := by exact vec_three_eq _ _ rfl rfl rfl
  have h0 : ![ρ ((α ∘ (0 : Fin 3).succAbove) 0),
      ρ ((α ∘ (0 : Fin 3).succAbove) 1), σ (β 0)] = ![γ 1, γ 2, γ 3] := by
    exact vec_three_eq _ _ rfl rfl rfl
  have h1 : ![ρ ((α ∘ (1 : Fin 3).succAbove) 0),
      ρ ((α ∘ (1 : Fin 3).succAbove) 1), σ (β 0)] = ![γ 0, γ 2, γ 3] := by
    exact vec_three_eq _ _ rfl rfl rfl
  have h2 : ![ρ ((α ∘ (2 : Fin 3).succAbove) 0),
      ρ ((α ∘ (2 : Fin 3).succAbove) 1), σ (β 0)] = ![γ 0, γ 1, γ 3] := by
    exact vec_three_eq _ _ rfl rfl rfl
  exact four_term_eq_zero
    (cechValue_congr P R c h0 _ (triple_le R γ hγ 1 2 3))
    (cechValue_congr P R c h1 _ (triple_le R γ hγ 0 2 3))
    (cechValue_congr P R c h2 _ (triple_le R γ hγ 0 1 3))
    ((res_refinement_value P R V ρ hρ c α inf_le_left).trans
      (cechValue_congr P R c hα _ (triple_le R γ hγ 0 1 2))) hz

private theorem mixed_d11 (c : coeffCechObj P R 2) (hc : coeffDiff P R 2 c = 0)
    (α : Fin 2 → Fin m) (β : Fin 2 → Fin k) :
    coeffDH P V D 0 1 (mixed01 P R V D ρ σ hρ hσ c) α β +
      coeffDV P V D 1 0 (mixed10 P R V D ρ σ hρ hσ c) α β = 0 := by
  let γ : Fin 4 → Fin r := ![ρ (α 0), ρ (α 1), σ (β 0), σ (β 1)]
  have hγ : coeffInter V α ⊓ coeffInter D β ≤ coeffInter R γ := by
    exact le_coeffInter_four R _ _ _ _
      (inf_le_left.trans ((coeffInter_le V α 0).trans (hρ _)))
      (inf_le_left.trans ((coeffInter_le V α 1).trans (hρ _)))
      (inf_le_right.trans ((coeffInter_le D β 0).trans (hσ _)))
      (inf_le_right.trans ((coeffInter_le D β 1).trans (hσ _)))
  have hz := restrict_cocycle_four P R c hc γ hγ
  have hh := (dh01_formula P R V D ρ σ hρ hσ c α β).trans (signed_sum_two _)
  have hv := (dv10_formula P R V D ρ σ hρ hσ c α β).trans (signed_sum_two _)
  refine (congrArg₂ (fun x y : P.obj (coeffInter V α ⊓ coeffInter D β) ↦ x + y) hh hv).trans ?_
  have h0 : ![ρ ((α ∘ (0 : Fin 2).succAbove) 0), σ (β 0), σ (β 1)] =
      ![γ 1, γ 2, γ 3] := by exact vec_three_eq _ _ rfl rfl rfl
  have h1 : ![ρ ((α ∘ (1 : Fin 2).succAbove) 0), σ (β 0), σ (β 1)] =
      ![γ 0, γ 2, γ 3] := by exact vec_three_eq _ _ rfl rfl rfl
  have h2 : ![ρ (α 0), ρ (α 1), σ ((β ∘ (0 : Fin 2).succAbove) 0)] =
      ![γ 0, γ 1, γ 3] := by exact vec_three_eq _ _ rfl rfl rfl
  have h3 : ![ρ (α 0), ρ (α 1), σ ((β ∘ (1 : Fin 2).succAbove) 0)] =
      ![γ 0, γ 1, γ 2] := by exact vec_three_eq _ _ rfl rfl rfl
  exact pair_four_term_eq_zero
    (cechValue_congr P R c h0 _ (triple_le R γ hγ 1 2 3))
    (cechValue_congr P R c h1 _ (triple_le R γ hγ 0 2 3))
    (cechValue_congr P R c h2 _ (triple_le R γ hγ 0 1 3))
    (cechValue_congr P R c h3 _ (triple_le R γ hγ 0 1 2)) hz

private theorem mixed_d02 (c : coeffCechObj P R 2) (hc : coeffDiff P R 2 c = 0)
    (α : Fin 1 → Fin m) (β : Fin 3 → Fin k) :
    coeffDV P V D 0 1 (mixed01 P R V D ρ σ hρ hσ c) α β =
      P.res inf_le_right (P.res (refinement_le R D σ hσ β) (c (σ ∘ β))) := by
  let γ : Fin 4 → Fin r := ![ρ (α 0), σ (β 0), σ (β 1), σ (β 2)]
  have hγ : coeffInter V α ⊓ coeffInter D β ≤ coeffInter R γ := by
    exact le_coeffInter_four R _ _ _ _
      (inf_le_left.trans ((coeffInter_le V α 0).trans (hρ _)))
      (inf_le_right.trans ((coeffInter_le D β 0).trans (hσ _)))
      (inf_le_right.trans ((coeffInter_le D β 1).trans (hσ _)))
      (inf_le_right.trans ((coeffInter_le D β 2).trans (hσ _)))
  have hz := rotate_four (restrict_cocycle_four P R c hc γ hγ)
  have he := (dv01_formula P R V D ρ σ hρ hσ c α β).trans (signed_sum_three _)
  refine he.trans (sub_eq_zero.mp ?_)
  have hβ : σ ∘ β = ![γ 1, γ 2, γ 3] := by exact vec_three_eq _ _ rfl rfl rfl
  have h0 : ![ρ (α 0), σ ((β ∘ (0 : Fin 3).succAbove) 0),
      σ ((β ∘ (0 : Fin 3).succAbove) 1)] = ![γ 0, γ 2, γ 3] := by
    exact vec_three_eq _ _ rfl rfl rfl
  have h1 : ![ρ (α 0), σ ((β ∘ (1 : Fin 3).succAbove) 0),
      σ ((β ∘ (1 : Fin 3).succAbove) 1)] = ![γ 0, γ 1, γ 3] := by
    exact vec_three_eq _ _ rfl rfl rfl
  have h2 : ![ρ (α 0), σ ((β ∘ (2 : Fin 3).succAbove) 0),
      σ ((β ∘ (2 : Fin 3).succAbove) 1)] = ![γ 0, γ 1, γ 2] := by
    exact vec_three_eq _ _ rfl rfl rfl
  exact four_term_eq_zero
    (cechValue_congr P R c h0 _ (triple_le R γ hγ 0 2 3))
    (cechValue_congr P R c h1 _ (triple_le R γ hγ 0 1 3))
    (cechValue_congr P R c h2 _ (triple_le R γ hγ 0 1 2))
    ((res_refinement_value P R D σ hσ c β inf_le_right).trans
      (cechValue_congr P R c hβ _ (triple_le R γ hγ 1 2 3))) hz
end AdditiveCommonCover

section CommonCoverBoundary

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap secRes

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))
variable {r m k p : ℕ} (R : Fin r → X.Opens) (V : Fin m → X.Opens)
variable (D : Fin k → X.Opens) (ρ : Fin m → Fin r) (σ : Fin k → Fin r)
variable (hρ : ∀ i, V i ≤ R (ρ i)) (hσ : ∀ i, D i ≤ R (σ i))

private def formCoefficients (p : ℕ) : Coefficients X.Opens where
  obj T := deRhamSec s T p
  res h := (deRhamSecRes s h p).toAddMonoidHom
  res_comp h h' ω := deRhamSecRes_comp_apply s h h' p ω

private def commonBoundary (c : cechObj s R p 2) : (pureDoubleCech s V D p).totObj 1 :=
  boundaryOne (pureDoubleCech s V D p)
    (mixed10 (formCoefficients s p) R V D ρ σ hρ hσ c)
    (mixed01 (formCoefficients s p) R V D ρ σ hρ hσ c)

attribute [local irreducible] mixed10 mixed01 boundaryOne

private theorem commonBoundary_d (c : cechObj s R p 2) (hc : cechDiff s R p 2 c = 0) :
    (pureDoubleCech s V D p).tot.d 1 (commonBoundary s R V D ρ σ hρ hσ c) =
      (pureDoubleCechColMap s V D p).f 2
        (familyCechRestriction s R V ρ hρ p 2 c) -
      (pureDoubleCechRowMap s V D p).f 2
        (familyCechRestriction s R D σ hσ p 2 c) := by
  apply boundaryOne_eq_aug (pureDoubleCech s V D p)
    (mixed10 (formCoefficients s p) R V D ρ σ hρ hσ c)
    (mixed01 (formCoefficients s p) R V D ρ σ hρ hσ c)
    (cechObj s V p) (cechObj s D p)
    (cechDiff s V p) (cechDiff_comp_cechDiff s V p)
    (pureDoubleCechAugV s V D p)
    _ _
    (cechDiff s D p) (cechDiff_comp_cechDiff s D p)
    (pureDoubleCechAugD s V D p)
    _ _
    (familyCechRestriction s R V ρ hρ p 2 c)
    (familyCechRestriction s R D σ hσ p 2 c)
  · funext α β
    exact mixed_d20 (formCoefficients s p) R V D ρ σ hρ hσ c hc α β
  · funext α β
    exact mixed_d11 (formCoefficients s p) R V D ρ σ hρ hσ c hc α β
  · funext α β
    exact mixed_d02 (formCoefficients s p) R V D ρ σ hρ hσ c hc α β

attribute [local irreducible] KChainMap.mapH

/-- The two restrictions of a union cocycle agree in the canonical coefficient comparison. -/
theorem coefficientCoverEquiv_union_class [X.IsSeparated]
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ i, IsAffineOpen (D i))
    (hcov : ⨆ i, V i = ⨆ i, D i)
    (c : cechObj s R p 2) (hc : cechDiff s R p 2 c = 0) :
    coefficientCoverEquiv s V D hV hD hcov p 2
      ((familyCechRestrictionMap s R V ρ hρ p).mapH 2
        ((cechCohomComplex s R p).mkH 2 c hc)) =
      (familyCechRestrictionMap s R D σ hσ p).mapH 2
        ((cechCohomComplex s R p).mkH 2 c hc) := by
  apply (commonCoverRow_isQuasiIso s V D hV hD hcov p 2).injective
  rw [coefficientCoverEquiv_common]
  erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH]
  apply (KComplex.mkH_eq_mkH_iff _ _ _ _ _ _).mpr
  exact (KComplex.mem_boundaries_succ_iff _ 1 _).mpr
    ⟨commonBoundary s R V D ρ σ hρ hσ c, commonBoundary_d s R V D ρ σ hρ hσ c hc⟩

end CommonCoverBoundary

private theorem compare_transport {A B C : Type} (F : A → C) (G : B → C)
    {a a' : A} {b b' : B} {w : C} (hF : F a' = w) (hG : G b' = w)
    (ha : a' = a) (hb : b' = b) : F a = G b :=
  (congrArg F ha.symm).trans (hF.trans (hG.symm.trans (congrArg G hb)))

section MatrixTransition

attribute [local irreducible] Sec Sec.commRing Sec.algebra

attribute [local irreducible] KChainMap.mapH

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W)

private theorem unionRows_left {A : Type} [CommRing A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    matrixUnionRows M (finSumFinEquiv (Sum.inl i)) = (1 : Matrix (Fin n) (Fin n) A) i := by
  simp only [matrixUnionRows, Equiv.symm_apply_apply]
  rfl

private theorem unionRows_right {A : Type} [CommRing A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    matrixUnionRows M (finSumFinEquiv (Sum.inr i)) = M i := by
  simp only [matrixUnionRows, Equiv.symm_apply_apply]
  rfl

attribute [local irreducible] matrixUnionRows

omit [X.IsSeparated] in
private theorem rowOpen_le {a b n : ℕ}
    (R : Matrix (Fin a) (Fin n) (Sec s W)) (S : Matrix (Fin b) (Fin n) (Sec s W))
    (t : Fin n → Sec s W) (ρ : Fin b → Fin a) (hrows : ∀ i, R (ρ i) = S i) (i : Fin b) :
    basicOpenFam s (S.mulVec t) i ≤ basicOpenFam s (R.mulVec t) (ρ i) :=
  le_of_eq (congrArg (fun a ↦ X.basicOpen (secToΓ s W a))
    (congrArg (fun r ↦ r ⬝ᵥ t) (hrows i).symm))

omit [X.IsSeparated] in
private theorem oldRow_le (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (t : Fin 3 → Sec s W) :
    ∀ i, basicOpenFam s t i ≤ basicOpenFam s ((matrixUnionRows M).mulVec t)
      (finSumFinEquiv (Sum.inl i)) := by
  simpa only [Matrix.one_mulVec] using
    rowOpen_le s (matrixUnionRows M) (1 : Matrix (Fin 3) (Fin 3) (Sec s W)) t _ (unionRows_left M)

omit [X.IsSeparated] in
private theorem newRow_le (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (t : Fin 3 → Sec s W) :
    ∀ i, basicOpenFam s (M.mulVec t) i ≤ basicOpenFam s ((matrixUnionRows M).mulVec t)
      (finSumFinEquiv (Sum.inr i)) :=
  rowOpen_le s (matrixUnionRows M) M t _ (unionRows_right M)

omit [X.IsSeparated] in
/-- The identity-row restriction of the six-open coefficient cocycle. -/
theorem matrixUnionCechClass_old (M : Matrix (Fin 3) (Fin 3) (Sec s W))
    (t : Fin 3 → Sec s W) {p : ℕ} (ω : deRhamSec s W p) :
    (familyCechRestrictionMap s (basicOpenFam s ((matrixUnionRows M).mulVec t)) (basicOpenFam s t)
      (fun i ↦ finSumFinEquiv (Sum.inl i)) (oldRow_le s M t) p).mapH 2
      (determinantCechClass s (matrixUnionRows M) t ω) = firstPowerCechClass s t ω := by
  let R := matrixUnionRows M
  let E := basicOpenFam s (R.mulVec t)
  let I : Matrix (Fin 3) (Fin 3) (Sec s W) := 1
  unfold determinantCechClass firstPowerCechClass
  erw [KChainMap.mapH_mkH]
  congr 1
  funext α
  change deRhamSecRes s _ p (principalFraction s _ _ _ _ ω) =
    principalFraction s _ _ _ _ ω
  erw [principalFraction_res s _ _ _ _ ω
    (fun j ↦ opensInter_le E ((fun i ↦ finSumFinEquiv (Sum.inl i)) ∘ α) j)]
  have hd : (fun j ↦ R.mulVec t (finSumFinEquiv (Sum.inl (α j)))) = t ∘ α := by
    funext j
    change (matrixUnionRows M (finSumFinEquiv (Sum.inl (α j)))) ⬝ᵥ t = t (α j)
    rw [unionRows_left]
    exact congrFun (Matrix.one_mulVec t) (α j)
  have hn : R.submatrix ((fun i ↦ finSumFinEquiv (Sum.inl i)) ∘ α) id =
      I.submatrix α id := by
    ext i j
    exact congrFun (unionRows_left M (α i)) j
  simp only [Function.comp_apply]
  rw [hd, hn]

omit [X.IsSeparated] in
/-- The matrix-row restriction has the determinant in its numerator. -/
theorem matrixUnionCechClass_new (M : Matrix (Fin 3) (Fin 3) (Sec s W))
    (t : Fin 3 → Sec s W) {p : ℕ} (ω : deRhamSec s W p) :
    (familyCechRestrictionMap s (basicOpenFam s ((matrixUnionRows M).mulVec t))
      (basicOpenFam s (M.mulVec t)) (fun i ↦ finSumFinEquiv (Sum.inr i)) (newRow_le s M t) p).mapH 2
      (determinantCechClass s (matrixUnionRows M) t ω) =
      firstPowerCechClass s (M.mulVec t) (M.det • ω) := by
  unfold determinantCechClass firstPowerCechClass
  erw [KChainMap.mapH_mkH]
  congr 1
  exact (determinantCechCochain_restrict s (matrixUnionRows M) M t _
    (unionRows_right M) (newRow_le s M t) ω).trans (determinantCechCochain_square s M t ω)

attribute [local irreducible] cechCohomComplex

/-- The coefficient-level determinant transition, with the determinant placed
in the new numerator. This is the unsigned first-power generalized fraction law. -/
theorem coefficientCoverEquiv_mulVec_genFrac
    (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (hM : IsUnit M.det)
    (t : Fin 3 → Sec s W) (p : ℕ) (ω : deRhamSec s W p) :
    coefficientCoverEquiv s (basicOpenFam s (M.mulVec t)) (basicOpenFam s t)
      (fun i ↦ hW.basicOpen (secToΓ s W (M.mulVec t i)))
      (fun i ↦ hW.basicOpen (secToΓ s W (t i)))
      (basicOpenFam_iSup_mulVec s M hM t) p 2
      (firstPowerCechClass s (M.mulVec t) (M.det • ω)) = firstPowerCechClass s t ω := by
  let R := matrixUnionRows M
  let E := basicOpenFam s (R.mulVec t)
  have hOld := oldRow_le s M t
  have hNew := newRow_le s M t
  have hold := matrixUnionCechClass_old s M t ω
  have hnew := matrixUnionCechClass_new s M t ω
  have h := coefficientCoverEquiv_union_class s E
    (basicOpenFam s (M.mulVec t)) (basicOpenFam s t)
    (fun i ↦ finSumFinEquiv (Sum.inr i)) (fun i ↦ finSumFinEquiv (Sum.inl i)) hNew hOld
    (fun i ↦ hW.basicOpen (secToΓ s W (M.mulVec t i)))
    (fun i ↦ hW.basicOpen (secToΓ s W (t i)))
    (basicOpenFam_iSup_mulVec s M hM t)
    (determinantCechCochain s R t ω) (determinantCechCochain_closed s R t ω)
  change coefficientCoverEquiv s (basicOpenFam s (M.mulVec t)) (basicOpenFam s t)
    _ _ _ p 2 ((familyCechRestrictionMap s E (basicOpenFam s (M.mulVec t))
      (fun i ↦ finSumFinEquiv (Sum.inr i)) hNew p).mapH 2 (determinantCechClass s R t ω)) =
      (familyCechRestrictionMap s E (basicOpenFam s t)
        (fun i ↦ finSumFinEquiv (Sum.inl i)) hOld p).mapH 2 (determinantCechClass s R t ω) at h
  exact compare_transport
    (coefficientCoverEquiv s (basicOpenFam s (M.mulVec t)) (basicOpenFam s t)
      (fun i ↦ hW.basicOpen (secToΓ s W (M.mulVec t i)))
      (fun i ↦ hW.basicOpen (secToΓ s W (t i)))
      (basicOpenFam_iSup_mulVec s M hM t) p 2) id h rfl hnew hold

end MatrixTransition

attribute [local irreducible] determinantCechClass firstPowerCechClass matrixUnionRows

private theorem map_signed_sum {K A B ι : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B] [Fintype ι]
    (F : A →ₗ[K] B) (f : ι → A) (g : ι → B) (z : ι → ℤ)
    (h : ∀ i, F (f i) = g i) :
    F (∑ i, z i • f i) = ∑ i, z i • g i := by
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ z i • x) (h i)

private theorem normalized_sum_single {K T ι : Type} [Field K]
    [AddCommGroup T] [Module K T] [Fintype ι] [DecidableEq ι]
    (r : K) (hr : r ≠ 0) (f : ι → T) (i : ι) (hf : ∀ j, j ≠ i → f j = 0) :
    r • (r⁻¹ • ∑ j, f j) = f i := by
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  exact Finset.sum_eq_single i (fun j _ hj ↦ hf j hj) (fun hi ↦ (hi (Finset.mem_univ i)).elim)

private theorem signed_map_zero {T T' : Type} [AddCommGroup T] [AddCommGroup T']
    (f : T →+ T') (z : ℤ) {x : T} (hx : x = 0) : z • f x = 0 := by
  rw [hx, map_zero, smul_zero]

private theorem linear_dite_apply_pos {K A B : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    {P : Prop} [Decidable P] (F : P → A →ₗ[K] B) (h : P) (x : A) :
    (if hp : P then F hp else 0) x = F h x := by
  rw [dite_eq_left h]

private theorem linear_dite_apply_neg {K A B : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    {P : Prop} [Decidable P] (F : P → A →ₗ[K] B) (h : ¬P) (x : A) :
    (if hp : P then F hp else 0) x = 0 := by
  rw [dite_eq_right h]
  rfl

section OrderedExtension

attribute [local irreducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin c → Sec s W)

private def orderedSectionMap {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    LocSub (Sec s W) t (ordFinset α) →ₐ[K] Sec s (opensInter (basicOpenFam s t) α) :=
  (localizationToIntersection s hW t α).toAlgHom

private theorem orderedSectionMap_face {q : ℕ} (α : Fin (q + 2) ↪o Fin c) (i : Fin (q + 2)) :
    (secRes s (opensInter_le_face (basicOpenFam s t) α i)).comp
        (orderedSectionMap s hW t (ordFace i α)) =
      (orderedSectionMap s hW t α).comp
        (locSubMapK (K := K) t (ordFinset_ordFace_subset i α)) :=
  localizationToIntersection_face s hW t α i

private def rawOrderedCechLinear (p q : ℕ) :
    algCechDeRhamObj K t p (q + 1) →ₗ[K] cechObj s (basicOpenFam s t) p q :=
  LinearMap.pi fun γ =>
    if hγ : StrictMono γ then
      (deRhamMap (orderedSectionMap s hW t (OrderEmbedding.ofStrictMono γ hγ)) p).comp
        (LinearMap.proj (OrderEmbedding.ofStrictMono γ hγ))
    else 0

private theorem rawOrderedCech_ord {p q : ℕ}
    (g : algCechDeRhamObj K t p (q + 1)) (α : Fin (q + 1) ↪o Fin c) :
    rawOrderedCechLinear s hW t p q g α =
      deRhamMap (orderedSectionMap s hW t α) p (g α) := by
  exact linear_dite_apply_pos (K := K) (A := algCechDeRhamObj K t p (q + 1))
    (B := deRhamSec s (opensInter (basicOpenFam s t) α) p)
    (fun hγ ↦ (deRhamMap (orderedSectionMap s hW t
      (OrderEmbedding.ofStrictMono α hγ)) p).comp
        (LinearMap.proj (OrderEmbedding.ofStrictMono α hγ))) α.strictMono g

private theorem rawOrderedCech_nonmono {p q : ℕ}
    (g : algCechDeRhamObj K t p (q + 1)) (γ : Fin (q + 1) → Fin c)
    (hγ : ¬ StrictMono γ) : rawOrderedCechLinear s hW t p q g γ = 0 := by
  exact linear_dite_apply_neg (K := K) (A := algCechDeRhamObj K t p (q + 1))
    (B := deRhamSec s (opensInter (basicOpenFam s t) γ) p)
    (fun h ↦ (deRhamMap (orderedSectionMap s hW t
      (OrderEmbedding.ofStrictMono γ h)) p).comp
        (LinearMap.proj (OrderEmbedding.ofStrictMono γ h))) hγ g

attribute [local irreducible] rawOrderedCechLinear

variable [CharZero K]

private def orderedCechRawLinear (p q : ℕ) :
    algCechDeRhamObj K t p (q + 1) →ₗ[K] cechObj s (basicOpenFam s t) p q :=
  ((q + 1).factorial : K) •
    (cechAltProj s (basicOpenFam s t) p q).comp (rawOrderedCechLinear s hW t p q)

private def orderedCech (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    cechObj s (basicOpenFam s t) p q := orderedCechRawLinear s hW t p q g

private def orderedCechLinear (p q : ℕ) :
    algCechDeRhamObj K t p (q + 1) →ₗ[K] cechObj s (basicOpenFam s t) p q where
  toFun := orderedCech s hW t p q
  map_add' := (orderedCechRawLinear s hW t p q).map_add
  map_smul' := (orderedCechRawLinear s hW t p q).map_smul

attribute [local irreducible] orderedCech

private theorem orderedCech_isAlt (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    IsAltCech s (basicOpenFam s t) (orderedCech s hW t p q g) := by
  unfold orderedCech orderedCechRawLinear
  exact (cechAltSubmodule s _ p q).smul_mem _ (cechAltProj_isAlt s _ p q _)

private theorem orderedCech_ord {p q : ℕ} (g : algCechDeRhamObj K t p (q + 1))
    (α : Fin (q + 1) ↪o Fin c) :
    orderedCech s hW t p q g α = deRhamMap (orderedSectionMap s hW t α) p (g α) := by
  unfold orderedCech orderedCechRawLinear
  change ((q + 1).factorial : K) • (((q + 1).factorial : K)⁻¹ •
    ∑ τ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign τ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm (basicOpenFam s t) α τ).symm) p
        (rawOrderedCechLinear s hW t p q g (α ∘ τ))) = _
  refine (normalized_sum_single ((q + 1).factorial : K)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (fun τ : Equiv.Perm (Fin (q + 1)) ↦ (Equiv.Perm.sign τ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm (basicOpenFam s t) α τ).symm) p
        (rawOrderedCechLinear s hW t p q g (α ∘ τ))) 1 ?_).trans ?_
  · intro τ hτ
    have hn : ¬ StrictMono ((α : Fin (q + 1) → Fin c) ∘ τ) := by
      intro h
      have hm : StrictMono (τ : Fin (q + 1) → Fin (q + 1)) :=
        fun _ _ hij => α.lt_iff_lt.mp (h hij)
      have he := ordEmb_fin_self_eq_refl (OrderEmbedding.ofStrictMono τ hm)
      apply hτ
      exact Equiv.ext fun i => congrArg (fun e : Fin (q + 1) ↪o Fin (q + 1) => e i) he
    have hz := rawOrderedCech_nonmono s hW t (p := p) (q := q) g (α ∘ τ) hn
    exact signed_map_zero
      (deRhamSecRes s
        (le_of_eq (opensInter_comp_perm (basicOpenFam s t) α τ).symm) p).toAddMonoidHom
      (Equiv.Perm.sign τ : ℤ) hz
  · simp only [map_one, Units.val_one, one_zsmul]
    change deRhamSecRes s (le_refl (opensInter (basicOpenFam s t) α)) p
      (rawOrderedCechLinear s hW t p q g α) = _
    exact (LinearMap.congr_fun
      (deRhamSecRes_id s (opensInter (basicOpenFam s t) α) p)
        (rawOrderedCechLinear s hW t p q g α)).trans (rawOrderedCech_ord s hW t g α)

attribute [local irreducible] cechAltProj

private theorem cechDiff_isAlt {p q : ℕ} {a : cechObj s (basicOpenFam s t) p q}
    (ha : IsAltCech s _ a) :
    IsAltCech s _ (cechDiff s (basicOpenFam s t) p q a) := by
  have h := LinearMap.congr_fun
    (cechAltProj_comm_cechDiff s (basicOpenFam s t) p q) a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cechAltProj_of_isAlt s _ p q a ha] at h
  exact h ▸ cechAltProj_isAlt s _ p (q + 1) _

private theorem orderedCech_diff_at (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1))
    (α : Fin (q + 2) ↪o Fin c) :
    orderedCech s hW t p (q + 1) (algCechDeRhamDV (K := K) t p (q + 1) g) α =
      cechDiff s (basicOpenFam s t) p q (orderedCech s hW t p q g) α := by
  refine (orderedCech_ord s hW t (p := p) (q := q + 1)
    (algCechDeRhamDV (K := K) t p (q + 1) g) α).trans ?_
  change deRhamMap (orderedSectionMap s hW t α) p
    (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset i α)) p
        (g (ordFace i α))) =
    ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s (opensInter_le_face (basicOpenFam s t) α i) p
        (orderedCech s hW t p q g (ordFace i α))
  apply map_signed_sum
  intro i
  exact (deRhamMap_comp_apply _ _ p (g (ordFace i α))).symm.trans
    ((congrArg (fun ψ ↦ deRhamMap ψ p (g (ordFace i α)))
      (orderedSectionMap_face s hW t α i).symm).trans
        ((deRhamMap_comp_apply _ _ p (g (ordFace i α))).trans
          (congrArg (deRhamSecRes s (opensInter_le_face (basicOpenFam s t) α i) p)
            (orderedCech_ord s hW t (p := p) (q := q) g (ordFace i α)).symm)))

end OrderedExtension

section TopFractionClasses

attribute [local irreducible] Sec Sec.commRing Sec.algebra

attribute [local irreducible] KChainMap.mapH deRhamMap

variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) (t : Fin 3 → Sec s W)

private theorem orderedCech_diff (p : ℕ) (g : algCechDeRhamObj K t p 2) :
    orderedCech s hW t p 2 (algCechDeRhamDV (K := K) t p 2 g) =
      cechDiff s (basicOpenFam s t) p 1 (orderedCech s hW t p 1 g) := by
  apply IsAltCech.ext_top s (basicOpenFam s t)
    (orderedCech_isAlt s hW t p 2 _)
    (cechDiff_isAlt s t (orderedCech_isAlt s hW t p 1 g))
  exact orderedCech_diff_at s hW t p 1 g (ordRefl 3)

private theorem orderedTop_closed (p : ℕ) (g : algCechDeRhamObj K t p 3) :
    cechDiff s (basicOpenFam s t) p 2 (orderedCech s hW t p 2 g) = 0 := by
  have h := cechDiff_isAlt s t (orderedCech_isAlt s hW t p 2 g)
  funext α
  apply h.1 α
  intro hinj
  have hcard := Fintype.card_le_of_injective α hinj
  norm_num at hcard

private def topCechClassLinear (p : ℕ) :
    algCechDeRhamObj K t p 3 →ₗ[K] (cechCohomComplex s (basicOpenFam s t) p).H 2 :=
  ((cechCohomComplex s (basicOpenFam s t) p).boundariesInCycles 2).mkQ.comp
    ((orderedCechLinear s hW t p 2).codRestrict
      ((cechCohomComplex s (basicOpenFam s t) p).cycles 2)
        (orderedTop_closed s hW t p))

private theorem topCechClassLinear_boundary (p : ℕ) (g : algCechDeRhamObj K t p 3)
    (hg : algCechDeRhamTopEval (K := K) t p g ∈ localDeRhamSub K (Sec s W) t p) :
    topCechClassLinear s hW t p g = 0 := by
  obtain ⟨b, hb⟩ := (algCechDeRhamTopEval_mem_localDeRhamSub_iff t p g).mp hg
  apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
  apply (KComplex.mem_boundaries_succ_iff _ 1 _).mpr
  exact ⟨orderedCech s hW t p 1 b,
    (orderedCech_diff s hW t p b).symm.trans (congrArg (orderedCech s hW t p 2) hb)⟩

attribute [local irreducible] topCechClassLinear

private theorem univ_subset_top_order (α : Fin 3 ↪o Fin 3) :
    Finset.univ ⊆ ordFinset α := by
  rw [ordEmb_fin_self_eq_refl α, ordFinset_refl]

private def fullFormCechLift (p : ℕ) :
    deRhamModule K (LocFull (Sec s W) t) p →ₗ[K] algCechDeRhamObj K t p 3 where
  toFun ω α := deRhamMap (locSubMapK (K := K) t (univ_subset_top_order α)) p ω
  map_add' a b := by funext α; exact map_add _ _ _
  map_smul' r a := by funext α; exact map_smul _ _ _

omit [CharZero K] in
private theorem fullFormCechLift_eval (p : ℕ) (ω : deRhamModule K (LocFull (Sec s W) t) p) :
    algCechDeRhamTopEval (K := K) t p (fullFormCechLift s t p ω) = ω := by
  change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
    (deRhamMap (locSubMapK (K := K) t (univ_subset_top_order (ordRefl 3))) p ω) = ω
  rw [← deRhamMap_comp_apply]
  have he : (locSubMapK (K := K) t (Finset.subset_univ _)).comp
      (locSubMapK (K := K) t (univ_subset_top_order (ordRefl 3))) = AlgHom.id K _ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (prodSub t Finset.univ))
    ext a
    change locSubMap t (Finset.subset_univ _)
      (locSubMap t (univ_subset_top_order (ordRefl 3)) (algebraMap (Sec s W) _ a)) =
      algebraMap (Sec s W) _ a
    rw [locSubMap_algebraMap, locSubMap_algebraMap]
  rw [he, deRhamMap_id]
  rfl

/-- Generalized fractions have a coefficient Čech realization, with the ordered
orientation and no de Rham closedness requirement. -/
def genFracToPrincipalCech (p : ℕ) :
    GenFrac (deRhamSec s W p) t →ₗ[K] (cechCohomComplex s (basicOpenFam s t) p).H 2 :=
  ((localDeRhamSub K (Sec s W) t p).liftQ
    ((topCechClassLinear s hW t p).comp (fullFormCechLift s t p))
    (by
      intro x hx
      apply topCechClassLinear_boundary s hW t p
      rw [fullFormCechLift_eval s t]
      exact hx)).comp (coherentFractionEquiv t p).toLinearMap

omit [CharZero K] in
private theorem firstPower_isAlt {p q : ℕ} (f : Fin (q + 1) → Sec s W)
    (ω : deRhamSec s W p) : IsAltCech s (basicOpenFam s f) (firstPowerCechCochain s f ω) := by
  classical
  refine ⟨?_, ?_⟩
  · intro α hα
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hα
    have hd : ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).submatrix α id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext k; exact congrArg (fun a => (1 :
        Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)) a k) hij)
    change (secRes s _ _ * ∏ i, Ring.inverse (secRes s _ (f (α i)))) •
      deRhamSecRes s _ p ω = 0
    rw [hd, map_zero, zero_mul, zero_smul]
  · intro α τ
    let hU := opensInter_le_of_le (basicOpenFam_le s f) (α ∘ τ)
    let hV := opensInter_le_of_le (basicOpenFam_le s f) α
    have hd : ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).submatrix
        (α ∘ τ) id).det = (Equiv.Perm.sign τ : ℤ) *
        ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).submatrix α id).det :=
      Matrix.det_permute τ ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).submatrix α id)
    change (secRes s hU _ * ∏ i, Ring.inverse (secRes s hU (f (α (τ i))))) •
        deRhamSecRes s hU p ω =
      (Equiv.Perm.sign τ : ℤ) • deRhamSecRes s
        (le_of_eq (opensInter_comp_perm (basicOpenFam s f) α τ)) p
        ((secRes s hV _ * ∏ i, Ring.inverse (secRes s hV (f (α i)))) •
          deRhamSecRes s hV p ω)
    rw [deRhamSecRes_smul, deRhamSecRes_comp_apply]
    rw [← Int.cast_smul_eq_zsmul (Sec s (opensInter (basicOpenFam s f) (α ∘ τ))), ← mul_smul]
    apply congrArg (fun a : Sec s (opensInter (basicOpenFam s f) (α ∘ τ)) => a • deRhamSecRes s hU p ω)
    rw [map_mul, map_prod]
    simp_rw [(principal_res_isUnit s (f (α _))
      (opensInter_le (basicOpenFam s f) α _)).map_ringInverse (secRes s _),
      ← AlgHom.comp_apply, secRes_comp]
    rw [hd, map_mul, map_intCast]
    have hp := Equiv.prod_comp τ (fun i : Fin (q + 1) => Ring.inverse (secRes s hU (f (α i))))
    rw [hp, mul_assoc]

omit [CharZero K] in
private theorem firstPower_id {p q : ℕ} (f : Fin (q + 1) → Sec s W)
    (ω : deRhamSec s W p) :
    firstPowerCechCochain s f ω id =
      (∏ i, Ring.inverse (secRes s (opensInter_le_of_le (basicOpenFam_le s f) id) (f i))) •
        deRhamSecRes s (opensInter_le_of_le (basicOpenFam_le s f) id) p ω := by
  have hd : ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s W)).submatrix id id).det = 1 := by
    rw [Matrix.submatrix_id_id, Matrix.det_one]
  change (secRes s _ _ * ∏ i, Ring.inverse (secRes s _ (f i))) • deRhamSecRes s _ p ω = _
  rw [hd, map_one, one_mul]

private instance fullProductLocalization :
    IsLocalization.Away (∏ i, t i) (LocFull (Sec s W) t) :=
  Localization.isLocalization (M := Submonoid.powers (prodSub t Finset.univ))

private instance fullFormallyEtale : Algebra.FormallyEtale (Sec s W) (LocFull (Sec s W) t) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (prodSub t Finset.univ))

private def fullSectionMap : LocFull (Sec s W) t →ₐ[K]
    Sec s (opensInter (basicOpenFam s t) (ordRefl 3)) :=
  (orderedSectionMap s hW t (ordRefl 3)).comp
    (locSubMapK (K := K) t (univ_subset_top_order (ordRefl 3)))

omit [CharZero K] in
private theorem fullSectionMap_algebraMap (a : Sec s W) :
    fullSectionMap s hW t (algebraMap (Sec s W) _ a) =
      secRes s (opensInter_le_of_le (basicOpenFam_le s t) (ordRefl 3)) a := by
  change localizationToIntersection s hW t (ordRefl 3)
    (locSubMap t (univ_subset_top_order (ordRefl 3)) (algebraMap (Sec s W) _ a)) = _
  rw [locSubMap_algebraMap, localizationToIntersection_algebraMap]

omit [CharZero K] in
private theorem fullSectionMap_inverse :
    fullSectionMap s hW t (IsLocalization.Away.invSelf (∏ i, t i)) =
      ∏ i, Ring.inverse (secRes s
        (opensInter_le_of_le (basicOpenFam_le s t) (ordRefl 3)) (t i)) := by
  let hI := opensInter_le_of_le (basicOpenFam_le s t) (ordRefl 3)
  have hu : ∀ i : Fin 3, IsUnit (secRes s hI (t i)) :=
    fun i ↦ principal_res_isUnit s (t i) (opensInter_le (basicOpenFam s t) (ordRefl 3) i)
  have hp : IsUnit (∏ i, secRes s hI (t i)) := IsUnit.prod_iff.mpr (fun i _ ↦ hu i)
  apply hp.mul_left_cancel
  have he := congrArg (fullSectionMap s hW t)
    (IsLocalization.Away.mul_invSelf (∏ i, t i) (S := LocFull (Sec s W) t))
  rw [map_mul, map_one, fullSectionMap_algebraMap, map_prod] at he
  rw [he, ← Finset.prod_mul_distrib]
  simp only [Ring.mul_inverse_cancel _ (hu _), Finset.prod_const_one]

private theorem orderedCech_firstPower (p : ℕ) (ω : deRhamSec s W p) :
    orderedCech s hW t p 2
      (fullFormCechLift s t p
        (IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull (Sec s W) t) •
          deRhamMap (IsScalarTower.toAlgHom K (Sec s W) (LocFull (Sec s W) t)) p ω)) =
      firstPowerCechCochain s t ω := by
  apply IsAltCech.ext_top s (basicOpenFam s t)
    (orderedCech_isAlt s hW t p 2 _) (firstPower_isAlt s t ω)
  change orderedCech s hW t p 2 _ (ordRefl 3) = _
  rw [orderedCech_ord (p := p) (q := 2)]
  change deRhamMap (orderedSectionMap s hW t (ordRefl 3)) p
    (deRhamMap (locSubMapK (K := K) t (univ_subset_top_order (ordRefl 3))) p _) = _
  rw [← deRhamMap_comp_apply]
  change deRhamMap (fullSectionMap s hW t) p
    (IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull (Sec s W) t) •
      deRhamMap (IsScalarTower.toAlgHom K (Sec s W) (LocFull (Sec s W) t)) p ω) = _
  erw [deRhamMap_smul]
  rw [fullSectionMap_inverse, ← deRhamMap_comp_apply]
  have he : (fullSectionMap s hW t).comp
      (IsScalarTower.toAlgHom K (Sec s W) (LocFull (Sec s W) t)) =
      secRes s (opensInter_le_of_le (basicOpenFam_le s t) (ordRefl 3)) := by
    ext a
    exact fullSectionMap_algebraMap s hW t a
  rw [he]
  exact (firstPower_id s t ω).symm

/-- The realization sends the first-denominator generalized fraction to the
oriented single-tuple top Čech class, without a sign change. -/
theorem genFracToPrincipalCech_genFrac (p : ℕ) (ω : deRhamSec s W p) :
    genFracToPrincipalCech s hW t p (genFrac ω t) = firstPowerCechClass s t ω := by
  change topCechClassLinear s hW t p
    (fullFormCechLift s t p (deRhamModuleBaseChange K (Sec s W) (LocFull (Sec s W) t) p
      (IsLocalization.Away.invSelf (∏ i, t i) ⊗ₜ[Sec s W] ω))) = _
  rw [deRhamModuleBaseChange_tmul]
  unfold topCechClassLinear firstPowerCechClass
  change (cechCohomComplex s (basicOpenFam s t) p).mkH 2 _ _ =
    (cechCohomComplex s (basicOpenFam s t) p).mkH 2 _ _
  congr 1
  exact orderedCech_firstPower s hW t p ω

end TopFractionClasses

attribute [local irreducible] genFracToPrincipalCech

section CoherentTransition

attribute [local irreducible] cechCohomComplex

attribute [local irreducible] Sec Sec.commRing Sec.algebra

attribute [local irreducible] KChainMap.mapH

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W)

omit [X.IsSeparated] in
private theorem matrixUnion_iSup (M : Matrix (Fin 3) (Fin 3) (Sec s W))
    (t : Fin 3 → Sec s W) :
    (⨆ i, basicOpenFam s ((matrixUnionRows M).mulVec t) i) = ⨆ i, basicOpenFam s t i := by
  apply le_antisymm
  · exact iSup_le fun i ↦ basicOpen_le_union_of_mem s t
      (span_range_mulVec_le (matrixUnionRows M) t (Ideal.subset_span (Set.mem_range_self i)))
  · exact iSup_le fun i ↦ (oldRow_le s M t i).trans
      (le_iSup (basicOpenFam s ((matrixUnionRows M).mulVec t)) _)

/-- The determinant law in the actual fixed-cover coherent coefficient row. -/
theorem principalToCoherentTwo_mulVec_firstPower {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U : X.Opens} (hcov : ⨆ i, V i = U)
    (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (hM : IsUnit M.det)
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (p : ℕ) (ω : deRhamSec s W p) :
    principalToCoherentTwo s V hV hW hcov (M.mulVec t)
      (ht.trans (basicOpenFam_iSup_mulVec s M hM t).symm) p
      (firstPowerCechClass s (M.mulVec t) (M.det • ω)) =
      principalToCoherentTwo s V hV hW hcov t ht p (firstPowerCechClass s t ω) := by
  let E := basicOpenFam s ((matrixUnionRows M).mulVec t)
  let D := fixedFamily V W
  have hE : ∀ i, IsAffineOpen (E i) := fun i ↦ hW.basicOpen _
  have hD : ∀ i, IsAffineOpen (D i) := fun i ↦ hW.inf (hV i)
  have hOld : (⨆ i, basicOpenFam s t i) = ⨆ i, D i :=
    ht.symm.trans (fixedFamily_union V hcov).symm
  have hNew : (⨆ i, basicOpenFam s (M.mulVec t) i) = ⨆ i, D i :=
    (basicOpenFam_iSup_mulVec s M hM t).trans hOld
  have hED : (⨆ i, E i) = ⨆ i, D i := (matrixUnion_iSup s M t).trans hOld
  let x := determinantCechClass s (matrixUnionRows M) t ω
  have hn := coefficientCoverEquiv_familyMap s E D (basicOpenFam s (M.mulVec t)) D
    (fun i ↦ finSumFinEquiv (Sum.inr i)) id (newRow_le s M t) (fun _ ↦ le_rfl)
    hE hD (fun i ↦ hW.basicOpen (secToΓ s W (M.mulVec t i))) hD hED hNew p 2 x
  have ho := coefficientCoverEquiv_familyMap s E D (basicOpenFam s t) D
    (fun i ↦ finSumFinEquiv (Sum.inl i)) id (oldRow_le s M t) (fun _ ↦ le_rfl)
    hE hD (fun i ↦ hW.basicOpen (secToΓ s W (t i))) hD hED hOld p 2 x
  exact compare_transport
    (principalToCoherentTwo s V hV hW hcov (M.mulVec t)
      (ht.trans (basicOpenFam_iSup_mulVec s M hM t).symm) p)
    (principalToCoherentTwo s V hV hW hcov t ht p) hn ho
    (matrixUnionCechClass_new s M t ω) (matrixUnionCechClass_old s M t ω)

end CoherentTransition

private theorem signed_linear_eq {K A B C : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module K A] [Module K B] [Module K C]
    (f : A →ₗ[K] C) (g : B →ₗ[K] C) (z : ℤ) (x : A) (y : B) (h : f x = g y) :
    f (-(z • x)) = g (-(z • y)) := by
  simpa only [map_neg, map_zsmul] using congrArg (fun w ↦ -(z • w)) h

section NormalCancellation

attribute [local irreducible] deRhamMap normalRowMap normalLiftMap

private theorem normalRowMap_cancel {K A C : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup C] [Module K C]
    (M : Matrix (Fin 3) (Fin 3) A) (hM : IsUnit M.det) (t : Fin 3 → A)
    (e : (A ⧸ Ideal.span (Set.range t)) ≃ₐ[K] (A ⧸ Ideal.span (Set.range (M.mulVec t))))
    (hecomp : e.toAlgHom.comp (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) =
      Ideal.Quotient.mkₐ K (Ideal.span (Set.range (M.mulVec t))))
    (a : ℕ) (f : GenFrac (deRhamModule K A (3 + a)) t →ₗ[K] C)
    (g : GenFrac (deRhamModule K A (3 + a)) (M.mulVec t) →ₗ[K] C)
    (hfg : ∀ ω : deRhamModule K A (3 + a),
      g (genFrac (M.det • ω) (M.mulVec t)) = f (genFrac ω t))
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) a) :
    g (positiveNormalRowMap (M.mulVec t) a (deRhamMap e.toAlgHom a η)) =
      f (positiveNormalRowMap t a η) := by
  revert η
  refine (QcrGysinBTCoherentGysinClose.deRhamMap_quotient_surjective
    (K := K) (Ideal.span (Set.range t)) a).forall.mpr ?_
  intro ω
  have he : deRhamMap e.toAlgHom a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω) =
      deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range (M.mulVec t)))) a ω := by
    exact (deRhamMap_comp_apply _ _ a ω).symm.trans
      (congrArg (fun φ ↦ deRhamMap φ a ω) hecomp)
  refine (congrArg (fun η ↦ g (positiveNormalRowMap (M.mulVec t) a η)) he).trans ?_
  change g (-((-1 : ℤ) ^ (3 * a) • normalRowMap (M.mulVec t) a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range (M.mulVec t)))) a ω))) =
    f (-((-1 : ℤ) ^ (3 * a) • normalRowMap t a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω)))
  apply signed_linear_eq
  exact (congrArg g (normalRowMap_of_matrix M hM t a ω)).trans
    ((hfg (deRhamWedge K A 3 a (normalWedge t) ω)).trans
      (congrArg f ((normalRowMap_map t a ω).trans (normalLiftMap_apply t a ω))).symm)

end NormalCancellation

section NormalRowTransition

attribute [local irreducible] cechCohomComplex

attribute [local irreducible] Sec Sec.commRing Sec.algebra

attribute [local irreducible] KChainMap.mapH

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} (hW : IsAffineOpen W)

/-- Realization of coefficient fractions in the fixed coherent row. -/
def genFracToCoherentTwo {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U : X.Opens} (hcov : ⨆ i, V i = U)
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) (p : ℕ) :
    GenFrac (deRhamSec s W p) t →ₗ[K] coherentTwo s V p W :=
  (principalToCoherentTwo s V hV hW hcov t ht p).toLinearMap.comp
    (genFracToPrincipalCech s hW t p)

private theorem genFracToCoherentTwo_genFrac {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U : X.Opens} (hcov : ⨆ i, V i = U)
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (p : ℕ) (ω : deRhamSec s W p) :
    genFracToCoherentTwo s hW V hV hcov t ht p (genFrac ω t) =
      principalToCoherentTwo s V hV hW hcov t ht p (firstPowerCechClass s t ω) :=
  congrArg (principalToCoherentTwo s V hV hW hcov t ht p)
    (genFracToPrincipalCech_genFrac s hW t p ω)

private theorem genFracToCoherentTwo_det {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U : X.Opens} (hcov : ⨆ i, V i = U)
    (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (hM : IsUnit M.det)
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (p : ℕ) (ω : deRhamSec s W p) :
    genFracToCoherentTwo s hW V hV hcov (M.mulVec t)
      (ht.trans (basicOpenFam_iSup_mulVec s M hM t).symm) p (genFrac (M.det • ω) (M.mulVec t)) =
      genFracToCoherentTwo s hW V hV hcov t ht p (genFrac ω t) :=
  (genFracToCoherentTwo_genFrac s hW V hV hcov (M.mulVec t)
    (ht.trans (basicOpenFam_iSup_mulVec s M hM t).symm) p (M.det • ω)).trans
      ((principalToCoherentTwo_mulVec_firstPower s hW V hV hcov M hM t ht p ω).trans
        (genFracToCoherentTwo_genFrac s hW V hV hcov t ht p ω).symm)

attribute [local irreducible] genFracToCoherentTwo

/-- The quotient algebras are identified using equality of the equation ideals. -/
def matrixQuotientEquiv (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (hM : IsUnit M.det)
    (t : Fin 3 → Sec s W) :
    (Sec s W ⧸ Ideal.span (Set.range t)) ≃ₐ[K]
      (Sec s W ⧸ Ideal.span (Set.range (M.mulVec t))) :=
  Ideal.quotientEquivAlgOfEq K (span_mulVec_eq M hM t).symm

omit [CharZero K] [X.IsSeparated] in
private theorem matrixQuotientEquiv_comp (M : Matrix (Fin 3) (Fin 3) (Sec s W))
    (hM : IsUnit M.det) (t : Fin 3 → Sec s W) :
    (matrixQuotientEquiv s M hM t).toAlgHom.comp
      (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) =
      Ideal.Quotient.mkₐ K (Ideal.span (Set.range (M.mulVec t))) := by
  ext x
  rfl

/-- Positive normal rows are exactly invariant after coefficient descent.
The determinant in the normal numerator cancels the determinant transition of
the denominator, in every degree and for every quotient differential form. -/
theorem coherentTwo_mulVec_normalRowMap {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U : X.Opens} (hcov : ⨆ i, V i = U)
    (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (hM : IsUnit M.det)
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (a : ℕ) (η : deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a) :
    genFracToCoherentTwo s hW V hV hcov (M.mulVec t)
      (ht.trans (basicOpenFam_iSup_mulVec s M hM t).symm) (3 + a)
      (positiveNormalRowMap (M.mulVec t) a
        (deRhamMap (matrixQuotientEquiv s M hM t).toAlgHom a η)) =
    genFracToCoherentTwo s hW V hV hcov t ht (3 + a) (positiveNormalRowMap t a η) := by
  exact normalRowMap_cancel M hM t (matrixQuotientEquiv s M hM t)
    (matrixQuotientEquiv_comp s M hM t) a
    (genFracToCoherentTwo s hW V hV hcov t ht (3 + a))
    (genFracToCoherentTwo s hW V hV hcov (M.mulVec t)
      (ht.trans (basicOpenFam_iSup_mulVec s M hM t).symm) (3 + a))
    (genFracToCoherentTwo_det s hW V hV hcov M hM t ht (3 + a)) η

end NormalRowTransition

end QcrGysinBTMatrixUnionDet
