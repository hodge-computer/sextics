import Proposal.QcrGysinBTDivisorNorm
import Proposal.QcrGysinBTCurveCoverMV
import Proposal.QcrGysinBTCoherentOverlapLift

/-!
# QcrGysinBTDivisorNormClose

Consolidated module combining: `QcrGysinBTDivisorNormClose`, `QcrGysinBTOverlapDivisorBridge`.
-/

set_option autoImplicit false

section

/-!
# Local logarithmic divisor comparison

The logarithmic inclusion into forms on the complement is `incl2`.
Regular forms enter the logarithmic complex through `incl1`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrHypersurfaceResidue QcrGysinBTFinal QcrGysinBTSealed QcrGysinBTDivisorNorm
open QcrGysinBTGlobalEnlargeDet

namespace QcrGysinBTDivisorNormClose

attribute [local irreducible] Sec Sec.commRing Sec.algebra

/-- Forget the empty first member of the four-open divisor cover. -/
def threeNormalIndex : Fin 4 → Fin 3 := Fin.cases 0 id

theorem threeNormalIndex_succ_of_ne_zero (k : Fin 4) (hk : k ≠ 0) :
    (threeNormalIndex k).succ = k := by
  revert hk
  exact Fin.cases (fun h ↦ (h rfl).elim) (fun _ _ ↦ rfl) k

section Totalization
variable {K : Type} [CommRing K]

/-- Evaluation of the induced map, keeping cohomology instances inside the definition. -/
def cohomologyMap {A B : KComplex K} (f : KChainMap A B) (n : ℤ) (x : A.H n) : B.H n :=
  f.mapH n x

/-- A chain map carrying one representative to another carries their classes. -/
theorem mapH_mkH_of_eq {A B : KComplex K} (f : KChainMap A B) (n : ℤ)
    (a : A.obj n) (ha : A.d n a = 0) (b : B.obj n) (hb : B.d n b = 0)
    (h : f.f n a = b) : cohomologyMap f n (A.mkH n a ha) = B.mkH n b hb := by
  subst b
  exact f.mapH_mkH n a ha

/-- The positive regular coordinate in the pure double fiber is closed. -/
theorem pureDouble_positive_closed {A B C D : KComplex K}
    (f : KChainMap A B) (k : KChainMap C D) (g : KChainMap A C) (h : KChainMap B D)
    (hsq : k.comp g = h.comp f) (a : C.obj 10) (lambda : D.obj 9)
    (ha : C.d 10 a = 0) (hl : D.d 9 lambda = -k.f 10 (-a)) :
    (KComplex.fib (KComplex.fibMap g h hsq)).d 11 ((0, 0), (a, lambda)) = 0 := by
  have hneg : C.d 10 (-a) = 0 := by rw [map_neg, ha, neg_zero]
  have hclosed := pureDouble_closed f k g h hsq (-a) lambda hneg hl
  simpa only [neg_neg] using hclosed

/-- Pointwise maps preserving zero commute with insertion into one bidegree. -/
theorem totSingle_pointwise (B C : KBicomplex K)
    (φ : ∀ p q, B.obj p q → C.obj p q) (hφ : ∀ p q, φ p q 0 = 0)
    {p q n : ℕ} (h : p + q = n) (x : B.obj p q) :
    (show C.totObj n from fun i j h' ↦ φ i j (B.totSingle h x i j h')) =
      C.totSingle h (φ p q x) := by
  funext i j h'
  unfold KBicomplex.totSingle
  split_ifs <;> subst_vars <;> first | rfl | exact hφ _ _

/-- A sign on a pure bidegree is the same sign on its total cochain. -/
theorem totSingle_neg (B : KBicomplex K) {p q n : ℕ} (h : p + q = n)
    (x : B.obj p q) : B.totSingle h (-x) = -B.totSingle h x := by
  exact (totSingle_pointwise B B (fun _ _ z ↦ -z) (fun _ _ ↦ neg_zero) h x).symm

/-- A row map lowering form degree by one preserves a pure total slot. -/
theorem totSingle_lower (B C : KBicomplex K)
    (φ : ∀ p q, B.obj (p + 1) q → C.obj p q) (hφ : ∀ p q, φ p q 0 = 0)
    (x : B.obj 7 2) :
    (show C.totObj 8 from fun p q h ↦ φ p q
      (B.totSingle (by decide : 7 + 2 = 9) x (p + 1) q
        ⟨by have := h.down; omega⟩)) =
      C.totSingle (by decide : 6 + 2 = 8) (φ 6 2 x) := by
  funext p q h
  by_cases hp : p = 6
  · subst p
    have hq : q = 2 := by have := h.down; omega
    subst q
    erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ (by omega), hφ,
      KBicomplex.totSingle_ne_p _ _ _ _ hp]

end Totalization

section FormOperations
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Pullback as a function, with the standard module instances retained internally. -/
abbrev formPullback (φ : A →ₐ[K] B) (p : ℕ) (θ : deRhamModule K A p) :
    deRhamModule K B p := deRhamMap φ p θ

/-- Wedge as a function, with the standard module instances retained internally. -/
abbrev formWedge (K A : Type) [Field K] [CommRing A] [Algebra K A]
    (p q : ℕ) (α : deRhamModule K A p) (β : deRhamModule K A q) :
    deRhamModule K A (p + q) := deRhamWedge K A p q α β

/-- Restriction as a function on forms. -/
abbrev formRestriction {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U ≤ V) (p : ℕ) (θ : deRhamSec s V p) : deRhamSec s U p :=
  deRhamSecRes s h p θ
end FormOperations

section LocalForms

variable {K A B : Type} [Field K]
variable [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {φ : A →ₐ[K] B} {f : A}

/-- The first logarithmic factor of the lift has positive sign. -/
theorem localDlogLift_threeNormal_wedge (hf : IsAlgLocAway φ f)
    (v : Fin 3 → Aˣ) (θ : deRhamModule K A 3) :
    (localDlogLift hf 6 (formWedge K A 3 3 (regularImmersionTheta v) θ)).1 =
      formWedge K B 4 3
        (regularImmersionMixedTheta hf.map_unit.unit
          (fun k ↦ Units.map φ.toMonoidHom (v k))) (formPullback φ 3 θ) := by
  change ((↑hf.map_unit.unit⁻¹ : B) •
    formPullback φ 7 (dtWedge f 6
      (formWedge K A 3 3 (regularImmersionTheta v) θ))) = _
  dsimp only [formPullback, formWedge]
  rw [deRhamMap_dtWedge, deRhamMap_wedge φ 3 3, regularImmersionTheta_map]
  apply Subtype.ext
  change (↑hf.map_unit.unit⁻¹ : B) •
    (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (φ f)) *
      ((regularImmersionTheta (fun k ↦ Units.map φ.toMonoidHom (v k))).val *
        (formPullback φ 3 θ).val)) =
    (regularImmersionMixedTheta hf.map_unit.unit
      (fun k ↦ Units.map φ.toMonoidHom (v k))).val * (formPullback φ 3 θ).val
  simp only [regularImmersionMixedTheta_val, regularImmersionDLog,
    hf.map_unit.unit_spec, map_smul, smul_mul_assoc, mul_assoc]
  rfl

/-- Equality of the normal units and right factors suffices for the mapped cups. -/
theorem threeNormal_mapped_cup_eq {C : Type} [CommRing C] [Algebra K C]
    (φA : A →ₐ[K] C) (φB : B →ₐ[K] C)
    (vA : Fin 3 → Aˣ) (vB : Fin 3 → Bˣ)
    (θA : deRhamModule K A 3) (θB : deRhamModule K B 3)
    (hv : ∀ k, Units.map φA.toMonoidHom (vA k) = Units.map φB.toMonoidHom (vB k))
    (hθ : formPullback φA 3 θA = formPullback φB 3 θB) :
    formPullback φA 6 (formWedge K A 3 3 (regularImmersionTheta vA) θA) =
      formPullback φB 6 (formWedge K B 3 3 (regularImmersionTheta vB) θB) := by
  have hn : formPullback φA 3 (regularImmersionTheta vA) =
      formPullback φB 3 (regularImmersionTheta vB) :=
    (regularImmersionTheta_map φA vA).trans
      ((congrArg (regularImmersionTheta (K := K)) (funext hv)).trans
        (regularImmersionTheta_map φB vB).symm)
  exact (deRhamMap_wedge φA 3 3 _ _).trans
    ((congrArg₂ (formWedge K C 3 3) hn hθ).trans
      (deRhamMap_wedge φB 3 3 _ _).symm)

/-- A commutative square compares units using their common global value. -/
theorem mapped_unit_eq_of_global_square {R C : Type} [CommRing R] [CommRing C]
    [Algebra K R] [Algebra K C]
    (φA : A →ₐ[K] C) (φB : B →ₐ[K] C) (ψA : R →ₐ[K] A) (ψC : R →ₐ[K] C)
    (u : Aˣ) (v : Bˣ) (x : R)
    (hu : (u : A) = ψA x) (hv : φB (v : B) = ψC x)
    (hsq : φA.comp ψA = ψC) :
    Units.map φA.toMonoidHom u = Units.map φB.toMonoidHom v := by
  apply Units.ext
  exact (congrArg φA hu).trans ((AlgHom.congr_fun hsq x).trans hv.symm)

/-- A square of section maps gives the same square on three-forms. -/
theorem deRhamMap_square {R C : Type} [CommRing R] [CommRing C]
    [Algebra K R] [Algebra K C]
    {φA : A →ₐ[K] C} {φB : B →ₐ[K] C} {ψA : R →ₐ[K] A} {ψB : R →ₐ[K] B}
    (h : φA.comp ψA = φB.comp ψB) (θ : deRhamModule K R 3) :
    formPullback φA 3 (formPullback ψA 3 θ) = formPullback φB 3 (formPullback ψB 3 θ) := by
  exact (deRhamMap_comp_apply φA ψA 3 θ).symm.trans
    ((congrArg (fun φ ↦ formPullback φ 3 θ) h).trans
      (deRhamMap_comp_apply φB ψB 3 θ))

end LocalForms

section RowComparison

variable {K : Type} [Field K] [CharZero K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)
variable (k₀ : Fin D.covM.m)
variable (v : ∀ α : Fin 3 → Fin D.covM.m, Fin 3 → (Sec sM (D.covM.inter α))ˣ)
variable (θ : cechObj sM D.covM.open_ 3 2)

/-- A residue comparison extends across empty members of a refining divisor cover. -/
theorem threeNormalLogCechLift_residue_refinement (C : FinAffineCover Z)
    (r : Fin D.covM.m → Fin C.m) (hr : ∀ k, D.covZ.open_ k ≤ C.open_ (r k))
    (z : cechObj sZ C.open_ 6 2)
    (hpos : ∀ α : Fin 3 → Fin D.covM.m, (∀ k, α k ≠ k₀) →
      formPullback (D.mapZ α) 6
        (formWedge K _ 3 3 (regularImmersionTheta (v α)) (θ α)) =
        formRestriction sZ
          (le_iInf fun k ↦ (opensInter_le D.covZ.open_ α k).trans (hr (α k))) 6 (z (r ∘ α)))
    (hvoid : ∀ (α : Fin 3 → Fin D.covM.m) k, α k = k₀ →
      Subsingleton (deRhamSec sZ (D.covZ.inter α) 6)) :
    logCechResidue D 6 2 (threeNormalLogCechLift D k₀ v θ) =
      fun (α : Fin 3 → Fin D.covM.m) ↦ formRestriction sZ
        (le_iInf fun k ↦ (opensInter_le D.covZ.open_ α k).trans (hr (α k))) 6 (z (r ∘ α)) := by
  rw [threeNormalLogCechLift_residue]
  funext α
  by_cases hα : ∀ k, α k ≠ k₀
  · erw [ite_eq_left hα]
    exact hpos α hα
  · erw [ite_eq_right hα]
    refine Classical.byContradiction fun hne ↦ ?_
    exact hα fun k hk ↦ hne ((hvoid α k hk).elim _ _)

omit [CharZero K] in
/-- Totalization preserves the literal complement-valued cochain. -/
theorem incl2_totSingle {p q n : ℕ} (h : p + q = n)
    (x : D.logBicomplex.obj p q) :
    D.incl2.f (Int.ofNat n) (D.logBicomplex.totSingle h x) =
      (cechDeRhamBicomplex sU D.covU).totSingle h x.val := by
  exact totSingle_pointwise D.logBicomplex (cechDeRhamBicomplex sU D.covU)
    (fun _ _ z ↦ z.val) (fun _ _ ↦ rfl) h x

/-- Residue lowers the form degree and retains the Čech degree, without a sign. -/
theorem resObj_totSingle_threeNormal (x : D.logBicomplex.obj 7 2) :
    D.resObj 8 (D.logBicomplex.totSingle (by decide : 7 + 2 = 9) x) =
      (cechDeRhamBicomplex sZ D.covZ).totSingle (by decide : 6 + 2 = 8)
        (logCechResidue D 6 2 x) := by
  exact totSingle_lower D.logBicomplex (cechDeRhamBicomplex sZ D.covZ)
    (fun p q c ↦ logCechResidue D p q c) (fun _ _ ↦ map_zero _) x

end RowComparison

section PositiveCycleClasses
variable {K : Type} [Field K] {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {j : Y ⟶ X}
attribute [local irreducible] H_dR H_dR_support H_dR_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

/-- Positive connecting applied to a cycle, keeping cohomology module instances abstract. -/
def positiveCycleClass (hj : j ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (C : FinAffineCover Y) (n : ℤ) (c : (cechDeRhamComplex sY C).cycles n) :
    H_dR_support hj hX hY (n + 1) :=
  positiveConnecting hj hX hY n
    (H_dR_equiv sY hY C n ((cechDeRhamComplex sY C).mkH n c.val c.property))

end PositiveCycleClasses

section GlobalThreeForms
variable {K : Type} [Field K]
variable {X Y : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {sY : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}

/-- Global pullback, with the degree-three module arguments kept abstract. -/
def globalThreePullback (hg : g ≫ sX = sY) (θ : deRhamSec sX ⊤ 3) : deRhamSec sY ⊤ 3 :=
  formPullback (secPullback hg (le_preimage_top g ⊤)) 3 θ

/-- The constant Čech family of a global three-form. -/
def globalThreeCech (s : X ⟶ Spec (CommRingCat.of K)) (C : FinAffineCover X)
    (q : ℕ) (θ : deRhamSec s ⊤ 3) : cechObj s C.open_ 3 q :=
  fun α ↦ formRestriction s (U := C.inter α) (V := ⊤) le_top 3 θ

/-- A closed Čech representative, packaged in a fixed total degree. -/
abbrev closedCechCycle (s : X ⟶ Spec (CommRingCat.of K)) (C : FinAffineCover X)
    {p q : ℕ} (n : ℤ) (hn : Int.ofNat (p + q) = n) (c : ClosedCech s C p q) :
    (cechDeRhamComplex s C).cycles n := by
  subst n
  exact ⟨c.toTotal, c.toTotal_closed⟩

/-- The cycle presentation agrees with the usual class of a closed Čech cochain. -/
theorem positiveCycleClass_closedCech [X.IsSeparated] [Y.IsSeparated]
    (hg : g ≫ sX = sY) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (C : FinAffineCover Y)
    {p q : ℕ} (c : ClosedCech sY C p q) :
    positiveCycleClass hg hX hY C (Int.ofNat (p + q))
      (closedCechCycle sY C (Int.ofNat (p + q)) rfl c) =
      positiveConnecting hg hX hY (Int.ofNat (p + q))
        (H_dR_equiv sY hY C (Int.ofNat (p + q)) c.toTotalClass) := rfl

end GlobalThreeForms

section GlobalPrincipalLift

variable {K : Type} [Field K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)
variable (a : Fin D.covM.m → Sec sM ⊤)
variable (ha : ∀ k, IsUnit (secRes sM (show D.covM.open_ k ≤ ⊤ from le_top) (a k)))

include ha in
/-- The normal generators remain units on the induced complement cover. -/
theorem principalOpenGenerators_isUnit (k : Fin D.covM.m) :
    IsUnit (secRes sU (show D.covU.open_ k ≤ ⊤ from le_top)
      (secPullback hj (le_preimage_top j ⊤) (a k))) := by
  have h := (ha k).map (secPullback hj (D.hUle k)).toRingHom
  exact (AlgHom.congr_fun (secRes_comp_secPullback hj
    (show D.covM.open_ k ≤ ⊤ from le_top) (show D.covU.open_ k ≤ ⊤ from le_top)
    (D.hUle k) (le_preimage_top j ⊤)) (a k)).symm ▸ h

/-- The actual ordered three-normal logarithmic lift of a global three-form. -/
def principalThreeNormalLogLift (e : Fin 4 ≃ Fin D.covM.m)
    (θ : deRhamSec sM ⊤ 3) : D.logBicomplex.obj 7 2 :=
  threeNormalLogCechLift D (e 0)
    (fun α ↦ logarithmicCechUnit sM D.covM a ha α)
    (globalThreeCech sM D.covM 2 θ)

/-- The lift equals the ordered primitive for a strictly principal equation. -/
theorem principalThreeNormalLogLift_val (e : Fin 4 ≃ Fin D.covM.m)
    (θ : deRhamSec sM ⊤ 3) (u : (Sec sU ⊤)ˣ)
    (heq : ∀ α : Fin 3 → Fin D.covM.m, D.t α = secRes sM le_top (a (e 0)))
    (hu : (u : Sec sU ⊤) = secPullback hj (le_preimage_top j ⊤) (a (e 0))) :
    (principalThreeNormalLogLift D a ha e θ).val =
      principalLogCupPrimitive sU D.covU
        (fun k ↦ secPullback hj (le_preimage_top j ⊤) (a k))
        (principalOpenGenerators_isUnit D a ha) e u
        (formPullback (secPullback hj (le_preimage_top j ⊤)) 3 θ) := by
  unfold principalThreeNormalLogLift
  funext α
  change Fin 3 → Fin D.covM.m at α
  change (if ∀ k, α k ≠ e 0 then localDlogLift (D.hLoc α) 6
      (formWedge K (Sec sM (D.covM.inter α)) 3 3
        (regularImmersionTheta (logarithmicCechUnit sM D.covM a ha α))
        (formRestriction sM le_top 3 θ)) else 0).val = _
  dsimp only [principalLogCupPrimitive, cechWedgeGlobal, logarithmicScalingPrimitive,
    logarithmicMixedCech]
  by_cases h : ∀ k, α k ≠ e 0
  · erw [ite_eq_left h, ite_eq_left h]
    refine (localDlogLift_threeNormal_wedge (D.hLoc α) _ _).trans ?_
    have hfirst : (D.hLoc α).map_unit.unit = logarithmicGlobalUnit sU u (D.covU.inter α) := by
      apply Units.ext
      change (D.hLoc α).map_unit.unit.val = secRes sU le_top (u : Sec sU ⊤)
      rw [(D.hLoc α).map_unit.unit_spec, heq α, hu]
      exact (AlgHom.congr_fun (secRes_comp_secPullback hj
        (show D.covM.inter α ≤ ⊤ from le_top) (show D.covU.inter α ≤ ⊤ from le_top)
        (D.interU_le α) (le_preimage_top j ⊤)) (a (e 0))).symm
    have hv : ∀ k, Units.map (D.mapU α).toMonoidHom
        (logarithmicCechUnit sM D.covM a ha α k) = logarithmicCechUnit sU D.covU
          (fun k ↦ secPullback hj (le_preimage_top j ⊤) (a k))
          (principalOpenGenerators_isUnit D a ha) α k := by
      intro k
      apply Units.ext
      simp only [Units.coe_map]
      erw [logarithmicCechUnit_val, logarithmicCechUnit_val]
      exact (AlgHom.congr_fun (secRes_comp_secPullback hj
        (show D.covM.inter α ≤ ⊤ from le_top) (show D.covU.inter α ≤ ⊤ from le_top)
        (D.interU_le α) (le_preimage_top j ⊤)) (a (α k))).symm
    refine congrArg₂ (fun x y ↦ formWedge K (Sec sU (D.covU.inter α)) 4 3 x y)
      ?_ (deRhamSecRes_secPullback hj
        (show D.covM.inter α ≤ ⊤ from le_top) (show D.covU.inter α ≤ ⊤ from le_top)
        (D.interU_le α) (le_preimage_top j ⊤) 3 θ).symm
    exact congrArg₂ (fun u v ↦ regularImmersionMixedTheta (K := K) u v) hfirst (funext hv)
  · erw [ite_eq_right h, ite_eq_right h]
    exact (map_zero ((deRhamWedge K (Sec sU (D.covU.inter α)) 4 3).flip _)).symm

/-- The unsigned four-normal cochain; its negative is the right cup convention. -/
def principalNormalCupCochain (θ : deRhamSec sM ⊤ 3) :
    cechObj sM D.covM.open_ 7 3 :=
  cechWedgeGlobal sM D.covM 4 3 3 θ (logarithmicCech sM D.covM a ha 3)

/-- Pullback of the unsigned four-normal cochain commutes with the global right factor. -/
theorem principalNormalCupCochain_pullback (θ : deRhamSec sM ⊤ 3)
    (α : Fin 4 → Fin D.covM.m) :
    formPullback (D.mapU α) 7 (principalNormalCupCochain D a ha θ α) =
      cechWedgeGlobal sU D.covU 4 3 3
        (formPullback (secPullback hj (le_preimage_top j ⊤)) 3 θ)
        (logarithmicCech sU D.covU
          (fun k ↦ secPullback hj (le_preimage_top j ⊤) (a k))
          (principalOpenGenerators_isUnit D a ha) 3) α := by
  change formPullback (D.mapU α) 7
    (formWedge K _ 4 3 (logarithmicCech sM D.covM a ha 3 α)
      (formRestriction sM le_top 3 θ)) = _
  dsimp only [formPullback, formWedge, formRestriction]
  refine (deRhamMap_wedge (D.mapU α) 4 3 _ _).trans ?_
  exact congrArg₂ (fun x y ↦ formWedge K (Sec sU (D.covU.inter α)) 4 3 x y)
    (logarithmicCech_pullback hj D.covU D.covM id D.hUle
      (fun k ↦ secPullback hj (le_preimage_top j ⊤) (a k)) a
      (principalOpenGenerators_isUnit D a ha) ha (fun _ ↦ rfl) 3 α)
    (deRhamSecRes_secPullback hj
      (show D.covM.inter α ≤ ⊤ from le_top) (show D.covU.inter α ≤ ⊤ from le_top)
      (D.interU_le α) (le_preimage_top j ⊤) 3 θ).symm

/-- The regular four-normal total cochain pulls back through the logarithmic inclusions. -/
theorem principalNormalCupCochain_incl2_incl1 (θ : deRhamSec sM ⊤ 3) :
    D.incl2.f 10 (D.incl1.f 10
      ((cechDeRhamBicomplex sM D.covM).totSingle (by decide : 7 + 3 = 10)
        (principalNormalCupCochain D a ha θ))) =
      (cechDeRhamBicomplex sU D.covU).totSingle (by decide : 7 + 3 = 10)
        (cechWedgeGlobal sU D.covU 4 3 3
          (formPullback (secPullback hj (le_preimage_top j ⊤)) 3 θ)
          (logarithmicCech sU D.covU
            (fun k ↦ secPullback hj (le_preimage_top j ⊤) (a k))
            (principalOpenGenerators_isUnit D a ha) 3)) := by
  let φ : ∀ p q, cechObj sM D.covM.open_ p q → cechObj sU D.covU.open_ p q :=
    fun p _ c α ↦ formPullback (D.mapU α) p (c α)
  have hφ : ∀ p q, φ p q 0 = 0 := by
    intro p q
    funext α
    exact map_zero (deRhamMap (D.mapU α) p)
  refine (totSingle_pointwise (cechDeRhamBicomplex sM D.covM)
    (cechDeRhamBicomplex sU D.covU) φ hφ (by decide : 7 + 3 = 10)
    (principalNormalCupCochain D a ha θ)).trans ?_
  apply congrArg ((cechDeRhamBicomplex sU D.covU).totSingle (by decide : 7 + 3 = 10))
  funext α
  exact principalNormalCupCochain_pullback D a ha θ α

variable [CharZero K]

/-- The logarithmic primitive has differential minus the regular unsigned four-normal term. -/
theorem principalThreeNormalLogLift_totalDifferential
    (hZero : ∀ W : U.Opens, IsAffineOpen W → Subsingleton (deRhamSec sU W 8))
    (e : Fin 4 ≃ Fin D.covM.m) (θ : deRhamSec sM ⊤ 3) (u : (Sec sU ⊤)ˣ)
    (heq : ∀ α : Fin 3 → Fin D.covM.m, D.t α = secRes sM le_top (a (e 0)))
    (hu : (u : Sec sU ⊤) = secPullback hj (le_preimage_top j ⊤) (a (e 0))) :
    D.logComplex.d 9
      (D.logBicomplex.totSingle (by decide : 7 + 2 = 9)
        (principalThreeNormalLogLift D a ha e θ)) =
      -D.incl1.f 10 ((cechDeRhamBicomplex sM D.covM).totSingle
        (by decide : 7 + 3 = 10) (principalNormalCupCochain D a ha θ)) := by
  apply incl2_f_injective D 10
  erw [← D.incl2.comm_apply 9, incl2_totSingle,
    principalThreeNormalLogLift_val D a ha e θ u heq hu]
  change (cechDeRhamBicomplex sU D.covU).totD 9 _ = _
  rw [principalLogCupPrimitive_totalDifferential sU D.covU
    (fun k ↦ secPullback hj (le_preimage_top j ⊤) (a k))
    (principalOpenGenerators_isUnit D a ha) hZero e u hu]
  erw [map_neg, principalNormalCupCochain_incl2_incl1, totSingle_neg]
  rfl

end GlobalPrincipalLift

section DoubleFiber
variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme}
variable [M₁.IsSeparated] [U₁.IsSeparated] [Z₁.IsSeparated]
variable [M₂.IsSeparated] [U₂.IsSeparated] [Z₂.IsSeparated]
variable {sM₁ : M₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
variable {sZ₁ : Z₁ ⟶ Spec (CommRingCat.of K)}
variable {sM₂ : M₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
variable {sZ₂ : Z₂ ⟶ Spec (CommRingCat.of K)}
variable {j₁ : U₁ ⟶ M₁} {i₁ : Z₁ ⟶ M₁} {j₂ : U₂ ⟶ M₂} {i₂ : Z₂ ⟶ M₂}
variable {hj₁ : j₁ ≫ sM₁ = sU₁} {hi₁ : i₁ ≫ sM₁ = sZ₁}
variable {hj₂ : j₂ ≫ sM₂ = sU₂} {hi₂ : i₂ ≫ sM₂ = sZ₂}
variable {D₁ : SmoothDivisorData (K := K) hj₁ hi₁}
variable {D₂ : SmoothDivisorData (K := K) hj₂ hi₂}
variable {fM : M₂ ⟶ M₁} {fU : U₂ ⟶ U₁} {fZ : Z₂ ⟶ Z₁}
variable {hfM : fM ≫ sM₁ = sM₂} {hfU : fU ≫ sU₁ = sU₂} {hfZ : fZ ≫ sZ₁ = sZ₂}
variable (F : SmoothDivisorHom D₁ D₂ hfM hfU hfZ)
variable (lambda : D₂.logComplex.obj 9)

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

/-- The cover residue evaluated through the underlying equivalence. -/
private def supportedResidueClass (w : (KComplex.fib (logSupportRestriction F)).H 11) :
    (KComplex.fib (divisorRestriction F)).H 9 :=
  (shiftedDivisorSupportEquivNine F).toEquiv.toFun
    (cohomologyMap (supportedResidueChain F) 11 w)

/-- A logarithmic lift with the prescribed residue gives the positive ambient class. -/
theorem supportedDivisorGysinNine_of_principalLift
    (a : (cechDeRhamComplex sM₂ D₂.covM).cycles 10)
    (hLambdaA : D₂.logComplex.d 9 lambda = -D₂.incl1.f 10 (-a.val))
    (C : FinAffineCover Z₂) (r : Fin D₂.covZ.m → Fin C.m)
    (hr : ∀ k, D₂.covZ.open_ k ≤ C.open_ (r k))
    (z : (cechDeRhamComplex sZ₂ C).cycles 8)
    (hres : D₂.resObj 8 lambda = (refinementMap sZ₂ C D₂.covZ r hr).f 8 z.val)
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂)) :
    supportedDivisorGysinNine F hM₁ hM₂ hZ₁ hZ₂
      (positiveCycleClass hfZ hZ₁ hZ₂ C 8 z) =
      positiveCycleClass hfM hM₁ hM₂ D₂.covM 10 a := by
  let a₀ := a.val
  let z₀ := z.val
  have ha : (cechDeRhamComplex sM₂ D₂.covM).d 10 a₀ = 0 := a.property
  have hz : (cechDeRhamComplex sZ₂ C).d 8 z₀ = 0 := z.property
  have hw : (KComplex.fib (logSupportRestriction F)).d 11 ((0, 0), (a₀, lambda)) = 0 :=
    pureDouble_positive_closed D₁.incl1 D₂.incl1 (ambientRestriction F) F.logPullback
      F.incl1_natural a₀ lambda ha hLambdaA
  let w := (KComplex.fib (logSupportRestriction F)).mkH 11 ((0, 0), (a₀, lambda)) hw
  have hz' : (cechDeRhamComplex sZ₂ D₂.covZ).d 8
      ((refinementMap sZ₂ C D₂.covZ r hr).f 8 z₀) = 0 := by
    rw [KChainMap.comm_apply, hz, map_zero]
  have hcover : supportedResidueClass F w =
      KComplex.fibConnecting (divisorRestriction F) 9
        ((cechDeRhamComplex sZ₂ D₂.covZ).mkH 8
          ((refinementMap sZ₂ C D₂.covZ r hr).f 8 z₀) hz') := by
    let x : (KComplex.fib (divisorRestriction F)).obj 9 :=
      (D₁.fibResMap.f 11 ((0, 0) : (KComplex.fib D₁.incl1).obj 11), D₂.resObj 8 lambda)
    have hp : x = (0, (refinementMap sZ₂ C D₂.covZ r hr).f 8 z₀) := by
      dsimp only [x]
      erw [show D₁.fibResMap.f 11 ((0, 0) : (KComplex.fib D₁.incl1).obj 11) = 0 from map_zero _, hres]
      rfl
    have h := mapH_mkH_of_eq (supportedResidueChain F) 11
      ((0, 0), (a₀, lambda)) hw
      (0, (refinementMap sZ₂ C D₂.covZ r hr).f 8 z₀)
      (KComplex.fib_zero_closed F.shift2ZPullback 11
        ((refinementMap sZ₂ C D₂.covZ r hr).f 8 z₀) hz') hp
    -- The shift equivalence is the identity on these representatives.
    with_unfolding_all exact h
  have hs : ((supportedLogResidueEquivNine F hZ₁ hZ₂).toEquiv.toFun w) =
      positiveCycleClass hfZ hZ₁ hZ₂ C 8 z := by
    unfold supportedLogResidueEquivNine
    change H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 9
      (supportedResidueClass F w) = _
    rw [hcover]
    change _ = H_dR_support_connecting hfZ hZ₁ hZ₂ 9 _
    erw [H_dR_support_connecting_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 9]
    have href (n : ℤ) (c : (cechDeRhamComplex sZ₂ C).obj n)
        (hc : (cechDeRhamComplex sZ₂ C).d n c = 0) :
        H_dR_equiv sZ₂ hZ₂ D₂.covZ n ((cechDeRhamComplex sZ₂ D₂.covZ).mkH n
          ((refinementMap sZ₂ C D₂.covZ r hr).f n c)
          (by rw [KChainMap.comm_apply, hc, map_zero])) =
          H_dR_equiv sZ₂ hZ₂ C n ((cechDeRhamComplex sZ₂ C).mkH n c hc) := by
      rw [← KChainMap.mapH_mkH (refinementMap sZ₂ C D₂.covZ r hr) n c hc,
        refinementMap_mapH_eq_coverIso sZ₂ C D₂.covZ r hr n]
      exact LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sZ₂ hZ₂ C D₂.covZ n) _
    exact congrArg (H_dR_support_connecting hfZ hZ₁ hZ₂ 9) (href 8 z₀ hz)
  have ht : supportedDivisorGysinNine F hM₁ hM₂ hZ₁ hZ₂
      (((supportedLogResidueEquivNine F hZ₁ hZ₂).toEquiv.toFun w)) =
      positiveCycleClass hfM hM₁ hM₂ D₂.covM 10 a := by
    refine (supportedDivisorGysinNine_residue F hM₁ hM₂ hZ₁ hZ₂ w).trans ?_
    change _ = H_dR_support_connecting hfM hM₁ hM₂ 11 _
    erw [← H_dR_support_connecting_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 11]
    apply congrArg (H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 11)
    dsimp only [w]
    erw [KChainMap.mapH_mkH]
  exact (congrArg (supportedDivisorGysinNine F hM₁ hM₂ hZ₁ hZ₂) hs.symm).trans ht

end DoubleFiber

section GlobalSquare
attribute [local semireducible] Sec Sec.commRing Sec.algebra
variable {K : Type} [CommRing K] {X Y Z T : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {sT : T ⟶ Spec (CommRingCat.of K)}
variable {i : Z ⟶ X} {i' : T ⟶ Y} {g : Y ⟶ X} {h : T ⟶ Z}

/-- A scheme square commutes on global sections restricted to arbitrary opens. -/
theorem globalSectionSquare (hi : i ≫ sX = sZ) (hi' : i' ≫ sY = sT)
    (hg : g ≫ sX = sY) (hh : h ≫ sZ = sT) (hsq : i' ≫ g = h ≫ i)
    (W : Y.Opens) (V : T.Opens) (hV : V ≤ i' ⁻¹ᵁ W) :
    (secPullback hi' hV).comp (secPullback hg (le_preimage_top g W)) =
      (secPullback hh (le_preimage_top h V)).comp
        (secPullback hi (le_preimage_top i ⊤)) := by
  ext a
  change (g.appLE ⊤ W _ ≫ i'.appLE W V hV).hom a =
    (i.appLE ⊤ ⊤ _ ≫ h.appLE ⊤ V _).hom a
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun f : T ⟶ X ↦
    (f.appLE ⊤ V (le_preimage_top f V)).hom a) hsq

end GlobalSquare

section PrincipalValues
attribute [local semireducible] Sec Sec.commRing Sec.algebra
variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))

attribute [local irreducible] Sec Sec.commRing Sec.algebra in
/-- Refinement restricts each component of a pure total cochain. -/
theorem refinementMap_totSingle (C C' : FinAffineCover X)
    (r : Fin C'.m → Fin C.m) (hr : ∀ k, C'.open_ k ≤ C.open_ (r k))
    {p q : ℕ} (c : cechObj s C.open_ p q) :
    (refinementMap s C C' r hr).f (Int.ofNat (p + q))
      ((cechDeRhamBicomplex s C).totSingle rfl c) =
      (cechDeRhamBicomplex s C').totSingle rfl
        (fun α ↦ formRestriction s
          (le_iInf fun k ↦ (opensInter_le C'.open_ α k).trans (hr (α k))) p (c (r ∘ α))) := by
  let φ : ∀ i j, cechObj s C.open_ i j → cechObj s C'.open_ i j :=
    fun i _ v α ↦ formRestriction s
      (le_iInf fun k ↦ (opensInter_le C'.open_ α k).trans (hr (α k))) i (v (r ∘ α))
  have hφ : ∀ i j, φ i j 0 = 0 := by
    intro i j
    funext α
    exact map_zero (deRhamSecRes s _ i)
  refine Eq.trans ?_ (totSingle_pointwise (cechDeRhamBicomplex s C)
    (cechDeRhamBicomplex s C') φ hφ rfl c)
  funext i j h α
  exact refinementMap_apply s C C' r hr (p + q) i j h
    ((cechDeRhamBicomplex s C).totSingle rfl c) α

/-- Restriction of a globally pulled-back form is its direct pullback to that open. -/
theorem openGlobalForm_restriction (V : X.Opens) (O : V.toScheme.Opens)
    (p : ℕ) (θ : deRhamSec s ⊤ p) :
    formRestriction (V.ι ≫ s) le_top p
      (formPullback (secPullback (f := V.ι) rfl (le_preimage_top V.ι ⊤)) p θ) =
      formPullback (secPullback (f := V.ι) rfl (le_preimage_top V.ι O)) p θ := by
  simpa only [deRhamSecRes_id, LinearMap.id_apply] using
    (deRhamSecRes_secPullback (f := V.ι) rfl (le_refl (⊤ : X.Opens))
      (show O ≤ ⊤ from le_top) (le_preimage_top V.ι O) (le_preimage_top V.ι ⊤) p θ)

variable (hTop : IsAffineOpen (⊤ : X.Opens)) {c : ℕ} (t : Fin c → Sec s ⊤)

/-- A logarithmic normal unit, restricted further, has the direct global-section value. -/
theorem principalComplementCechUnit_restriction_value {q : ℕ}
    (α : Fin (q + 1) → Fin c) (k : Fin (q + 1))
    (O : (basicOpenSup s t).toScheme.Opens)
    (h : O ≤ (basicOpenCover s hTop t).inter α) :
    secRes ((basicOpenSup s t).ι ≫ s) h
      (logarithmicCechUnit _ (basicOpenCover s hTop t)
        (principalComplementGenerators s t) (principalComplementGenerators_isUnit s hTop t) α k) =
      secPullback (f := (basicOpenSup s t).ι) rfl
        (le_preimage_top (basicOpenSup s t).ι O) (t (α k)) := by
  rw [logarithmicCechUnit_val]
  rw [← AlgHom.comp_apply, secRes_comp]
  change ((basicOpenSup s t).ι.appLE ⊤ ⊤ _ ≫
    (basicOpenSup s t).toScheme.presheaf.map _).hom (t (α k)) = _
  rw [Scheme.Hom.appLE_map]
  rfl

attribute [local irreducible] Sec Sec.commRing Sec.algebra
variable [CharZero K]

/-- The unsigned normals-first cochain is the negative of the right cup convention. -/
theorem principalNormalCupCochain_eq_neg_localFour (t₄ : Fin 4 → Sec s ⊤)
    (θ : deRhamSec s ⊤ 3) :
    cechWedgeGlobal ((basicOpenSup s t₄).ι ≫ s) (basicOpenCover s hTop t₄) 4 3 3
      (formPullback (secPullback (f := (basicOpenSup s t₄).ι) rfl
        (le_preimage_top (basicOpenSup s t₄).ι ⊤)) 3 θ)
      (logarithmicCech ((basicOpenSup s t₄).ι ≫ s) (basicOpenCover s hTop t₄)
        (principalComplementGenerators s t₄) (principalComplementGenerators_isUnit s hTop t₄) 3) =
      -localFourNormalCupCochain s hTop t₄ θ := by
  funext α
  change formWedge K _ 4 3 _
    (formRestriction ((basicOpenSup s t₄).ι ≫ s) le_top 3
      (formPullback (secPullback (f := (basicOpenSup s t₄).ι) rfl
        (le_preimage_top (basicOpenSup s t₄).ι ⊤)) 3 θ)) = -(-_)
  let ν := logarithmicCech ((basicOpenSup s t₄).ι ≫ s) (basicOpenCover s hTop t₄)
    (principalComplementGenerators s t₄) (principalComplementGenerators_isUnit s hTop t₄) 3 α
  exact (congrArg (formWedge K _ 4 3 ν)
    (openGlobalForm_restriction s (basicOpenSup s t₄)
      ((basicOpenCover s hTop t₄).inter α) 3 θ)).trans (neg_neg _).symm

end PrincipalValues

/-! The affine divisor assembly below generalizes the frozen assembly in
`QcrHypersurfaceBridge` from its application field to an arbitrary field. -/
namespace PrincipalGeometry

attribute [local semireducible] Sec Sec.commRing Sec.algebra

variable {K : Type} [Field K]

lemma isSmoothPrincipal_of_etale {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (hf : f.toRingHom.Etale) {t : A} (ht : IsSmoothPrincipal K t) :
    IsSmoothPrincipal K (f t) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower K A B :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  have : Algebra.Etale A B := hf
  refine ⟨?_⟩
  rcases ht.isUnit_or_basis with hu | ⟨hreg, n, b, hb⟩
  · exact Or.inl (hu.map f.toRingHom)
  · refine Or.inr ⟨hreg.of_flat, n, ?_⟩
    let b' := (b.baseChange B).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B)
    refine ⟨b', ?_⟩
    dsimp only [b']
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl

lemma secRes_etale {M : Scheme.{0}} (sM : M ⟶ Spec (CommRingCat.of K))
    {U V : M.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (secRes sM h).toRingHom.Etale := by
  have he : (𝟙 M : M ⟶ M).appLE U V h = M.presheaf.map (homOfLE h).op := by
    rfl
  have hf := (𝟙 M : M ⟶ M).etale_appLE hU hV h
  rw [he] at hf
  exact hf

lemma secRes_isSmoothPrincipal {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of K)) {U V : M.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) {t : Sec sM U}
    (ht : IsSmoothPrincipal K t) :
    IsSmoothPrincipal K (secRes sM h t) :=
  isSmoothPrincipal_of_etale (secRes sM h) (secRes_etale sM hU hV h) ht

lemma ideal_restriction_eq_span {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of K)) (I : M.IdealSheafData)
    {U V : M.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (t : Sec sM U) (hI : I.ideal ⟨U, hU⟩ = Ideal.span {t}) :
    I.ideal ⟨V, hV⟩ = Ideal.span {secRes sM h t} := by
  have hm := I.map_ideal (U := ⟨V, hV⟩) (V := ⟨U, hU⟩) h
  have hs : (Ideal.span ({t} : Set (Sec sM U))).map (secRes sM h).toRingHom =
      Ideal.span {secRes sM h t} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact hm.symm.trans ((congrArg (fun J : Ideal (Sec sM U) ↦
    J.map (secRes sM h).toRingHom) hI).trans hs)

open QcrHypersurfaceBridge (opensInter_preimage)

lemma secRes_basicOpen_inter {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of K)) {U V O : M.Opens} (h : V ≤ U)
    (t : Sec sM U) (ht : M.basicOpen t = U ⊓ O) :
    M.basicOpen (secRes sM h t) = V ⊓ O := by
  have hb : M.basicOpen (secRes sM h t) = V ⊓ M.basicOpen t :=
    M.basicOpen_res t (homOfLE h).op
  have hl : V ⊓ (U ⊓ O) = V ⊓ O := by rw [← inf_assoc, inf_eq_left.mpr h]
  exact hb.trans ((congrArg (fun W ↦ V ⊓ W) ht).trans hl)

section AffineDivisorAssembly

variable {M : Scheme.{0}} [M.IsSeparated]
    (sM : M ⟶ Spec (CommRingCat.of K)) (C : FinAffineCover M)
    (τ : ∀ k, Sec sM (C.open_ k))

def intersectionEquation {q : ℕ} (α : Fin (q + 1) → Fin C.m) : Sec sM (C.inter α) :=
  secRes sM (opensInter_le C.open_ α 0) (τ (α 0))

lemma intersectionEquation_smooth
    (hτ : ∀ k, IsSmoothPrincipal K (τ k))
    {q : ℕ} (α : Fin (q + 1) → Fin C.m) :
    IsSmoothPrincipal K (intersectionEquation sM C τ α) :=
  secRes_isSmoothPrincipal sM (C.isAffine (α 0)) (C.inter_isAffine α)
    (opensInter_le C.open_ α 0) (hτ (α 0))

lemma intersectionEquation_ideal (I : M.IdealSheafData)
    (hτ : ∀ k, I.ideal ⟨C.open_ k, C.isAffine k⟩ = Ideal.span {τ k})
    {q : ℕ} (α : Fin (q + 1) → Fin C.m) :
    I.ideal ⟨C.inter α, C.inter_isAffine α⟩ =
      Ideal.span {intersectionEquation sM C τ α} :=
  ideal_restriction_eq_span sM I (C.isAffine (α 0)) (C.inter_isAffine α)
    (opensInter_le C.open_ α 0) (τ (α 0)) (hτ (α 0))

omit [M.IsSeparated] in
lemma intersectionEquation_basicOpen (O : M.Opens)
    (hτ : ∀ k, M.basicOpen (τ k) = C.open_ k ⊓ O)
    {q : ℕ} (α : Fin (q + 1) → Fin C.m) :
    M.basicOpen (intersectionEquation sM C τ α) = C.inter α ⊓ O :=
  secRes_basicOpen_inter sM (opensInter_le C.open_ α 0) (τ (α 0)) (hτ (α 0))

end AffineDivisorAssembly

lemma closedRestriction_isQuotient {M Z : Scheme.{0}} (i : Z ⟶ M)
    [IsClosedImmersion i] (sM : M ⟶ Spec (CommRingCat.of K))
    {sZ : Z ⟶ Spec (CommRingCat.of K)} (hi : i ≫ sM = sZ)
    (I : M.IdealSheafData) (hI : i.ker = I)
    {V : M.Opens} (hV : IsAffineOpen V) (t : Sec sM V)
    (ht : I.ideal ⟨V, hV⟩ = Ideal.span {t}) (W : Z.Opens)
    (hW : W = i ⁻¹ᵁ V) (hle : W ≤ i ⁻¹ᵁ V) :
    IsAlgQuotBy (secPullback hi hle) t := by
  subst W
  refine ⟨?_, ?_⟩
  · change Function.Surjective (i.appLE V _ le_rfl).hom
    rw [Scheme.Hom.appLE_eq_app]
    exact i.app_surjective V hV
  · change RingHom.ker (i.appLE V _ le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app]
    exact (i.ker_apply ⟨V, hV⟩).symm.trans
      ((congrArg (fun J : M.IdealSheafData ↦ J.ideal ⟨V, hV⟩) hI).trans ht)

lemma isAlgLocAway_of_isLocalization {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B]
    (f : A →ₐ[K] B) (t : A) [IsLocalization (Submonoid.powers t) B]
    (hf : algebraMap A B = f.toRingHom) : IsAlgLocAway f t := by
  have hf' (a : A) : algebraMap A B a = f a :=
    congrArg (fun φ : A →+* B ↦ φ a) hf
  refine ⟨?_, ?_, ?_⟩
  · exact (hf' t) ▸ IsLocalization.Away.algebraMap_isUnit (S := B) t
  · intro b
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers t) b
    obtain ⟨n, hn⟩ := s.property
    refine ⟨n, a, ?_⟩
    have hs' : b * f (t ^ n) = f a := by
      rw [← hf', ← hf']
      simpa only [← hn] using hs
    simpa only [map_pow, mul_comm] using hs'
  · intro a b hab
    have h : algebraMap A B a = algebraMap A B b := by rw [hf', hf']; exact hab
    obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers t) (S := B) h
    obtain ⟨n, hn⟩ := s.property
    exact ⟨n, by simpa only [← hn] using hs⟩

lemma secRes_basicOpen_isLocalization {M : Scheme.{0}}
    (sM : M ⟶ Spec (CommRingCat.of K)) {V : M.Opens}
    (hV : IsAffineOpen V) (t : Sec sM V) :
    IsAlgLocAway (secRes sM (M.basicOpen_le t)) t := by
  let : Algebra (Sec sM V) (Sec sM (M.basicOpen t)) :=
    (secRes sM (M.basicOpen_le t)).toRingHom.toAlgebra
  have : IsLocalization (Submonoid.powers t) (Sec sM (M.basicOpen t)) :=
    hV.isLocalization_basicOpen t
  exact isAlgLocAway_of_isLocalization (secRes sM (M.basicOpen_le t)) t rfl

lemma secPullback_isLocalization_of_image_over {M U : Scheme.{0}} (f : U ⟶ M)
    [IsOpenImmersion f] (sM : M ⟶ Spec (CommRingCat.of K))
    {sU : U ⟶ Spec (CommRingCat.of K)} (hf : f ≫ sM = sU)
    {V : M.Opens} (hV : IsAffineOpen V) (t : Sec sM V) (W : U.Opens)
    (hW : W ≤ f ⁻¹ᵁ V) (hImage : f ''ᵁ W = M.basicOpen t) :
    IsAlgLocAway (secPullback hf hW) t := by
  have hWB : W ≤ f ⁻¹ᵁ M.basicOpen t := by
    rw [← hImage]
    exact (f.preimage_image_eq W).ge
  let e : Sec sM (M.basicOpen t) ≃ₐ[K] Sec sU W :=
    AlgEquiv.ofBijective (secPullback hf hWB)
      (KunnethPullbackAux.bijective_appLE_of_eq f hImage hWB)
  have hcomm (a : Sec sM V) : e (secRes sM (M.basicOpen_le t) a) =
      secPullback hf hW a := by
    change (M.presheaf.map (homOfLE (M.basicOpen_le t)).op ≫
      f.appLE (M.basicOpen t) W hWB).hom a = (f.appLE V W hW).hom a
    rw [Scheme.Hom.map_appLE]
  exact isAlgLocAway_of_equiv AlgEquiv.refl e hcomm (secRes_basicOpen_isLocalization sM hV t)

/-- Assemble the logarithmic divisor interface from principal equations on affine opens. -/
def divisorFromAffineCover {M U Z : Scheme.{0}}
    [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    (sM : M ⟶ Spec (CommRingCat.of K)) (I : M.IdealSheafData)
    (i : Z ⟶ M) [IsClosedImmersion i] (hI : i.ker = I)
    (j : U ⟶ M) [IsOpenImmersion j]
    {sU : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ)
    (C : FinAffineCover M) (τ : ∀ k, Sec sM (C.open_ k))
    (hsmooth : ∀ k, IsSmoothPrincipal K (τ k))
    (hideal : ∀ k, I.ideal ⟨C.open_ k, C.isAffine k⟩ = Ideal.span {τ k})
    (hopen : ∀ k, M.basicOpen (τ k) = C.open_ k ⊓ j.opensRange)
    (hface : ∀ {q : ℕ} (α : Fin (q + 2) → Fin C.m) (k : Fin (q + 2)),
      secRes sM (opensInter_le_face C.open_ α k)
          (intersectionEquation sM C τ (α ∘ k.succAbove)) =
        intersectionEquation sM C τ α) :
    SmoothDivisorData (K := K) hj hi := by
  exact {
  covM := C
  openU k := j ⁻¹ᵁ C.open_ k
  isAffineU k := by
    apply j.isAffineOpen_iff_of_isOpenImmersion.mp
    have he : j ''ᵁ (j ⁻¹ᵁ C.open_ k) = M.basicOpen (τ k) :=
      (j.image_preimage_eq_opensRange_inf _).trans ((inf_comm _ _).trans (hopen k).symm)
    exact he.symm ▸ (C.isAffine k).basicOpen (τ k)
  coversU := j.iSup_preimage_eq_top C.covers
  hUle _ := le_rfl
  openZ k := i ⁻¹ᵁ C.open_ k
  isAffineZ k := (C.isAffine k).preimage i
  coversZ := i.iSup_preimage_eq_top C.covers
  hZle _ := le_rfl
  t := intersectionEquation sM C τ
  hSmooth := intersectionEquation_smooth sM C τ hsmooth
  hQuot α := closedRestriction_isQuotient i sM hi I hI (C.inter_isAffine α)
    (intersectionEquation sM C τ α) (intersectionEquation_ideal sM C τ I hideal α) _
    (opensInter_preimage i C.open_ α) _
  hLoc α := by
    apply secPullback_isLocalization_of_image_over j sM hj (C.inter_isAffine α)
    have he := congrArg (fun W ↦ j ''ᵁ W) (opensInter_preimage j C.open_ α)
    exact he.trans ((j.image_preimage_eq_opensRange_inf _).trans
      ((inf_comm _ _).trans
        (intersectionEquation_basicOpen sM C τ j.opensRange hopen α).symm))
  hFace α k := ⟨1, by simpa only [Units.val_one, one_mul] using hface α k⟩ }

end PrincipalGeometry

section PrincipalCharts

attribute [local semireducible] Sec Sec.commRing Sec.algebra
open PrincipalGeometry
variable {K : Type} [Field K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable (sM : M ⟶ Spec (CommRingCat.of K))
variable {sU : U ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
variable (j : U ⟶ M) (i : Z ⟶ M) [IsOpenImmersion j] [IsClosedImmersion i]
variable (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ)
variable (hTop : IsAffineOpen (⊤ : M.Opens)) (f : Sec sM ⊤)
variable (hf : IsSmoothPrincipal K f)
variable (hideal : i.ker.ideal ⟨⊤, hTop⟩ = Ideal.span {f})
variable (hopen : M.basicOpen f = j.opensRange)

/-- The one-open model of an affine smooth principal hypersurface. -/
def affinePrincipalDivisorData : SmoothDivisorData (K := K) hj hi :=
  divisorFromAffineCover sM i.ker i rfl j hj hi (singleOpenCover hTop) (fun _ ↦ f)
    (fun _ ↦ hf) (fun _ ↦ hideal) (fun _ ↦ hopen.trans (top_inf_eq _).symm)
    (fun α k ↦ by
      change secRes sM _ (secRes sM _ f) = secRes sM _ f
      rw [← AlgHom.comp_apply, secRes_comp])

omit [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated] [IsOpenImmersion j]
    [IsClosedImmersion i] in
/-- Structure morphism of the restriction of an arbitrary scheme morphism. -/
theorem principalRestriction_comp_structure (hi : i ≫ sM = sZ) (W : M.Opens) :
    (i ∣_ W) ≫ (W.ι ≫ sM) = (i ⁻¹ᵁ W).ι ≫ sZ := by
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hi]

omit [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated] [IsClosedImmersion i] in
/-- Restricting an open immersion takes the inverse image of its open range. -/
theorem principalRestriction_opensRange (W : M.Opens) :
    (j ∣_ W).opensRange = W.ι ⁻¹ᵁ j.opensRange := by
  apply W.ι.image_injective
  change W.ι ''ᵁ (j ∣_ W).opensRange = W.ι ''ᵁ (W.ι ⁻¹ᵁ j.opensRange)
  simp only [← Scheme.Hom.opensRange_comp, morphismRestrict_ι]
  simp only [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact inf_comm _ _

omit [M.IsSeparated] [Z.IsSeparated] in
include hideal in
/-- The same global equation generates the ideal on every restricted affine open. -/
theorem restrictedPrincipalEquation_ideal (W : M.Opens)
    (C : FinAffineCover W.toScheme) (k : Fin C.m) :
    (i ∣_ W).ker.ideal ⟨C.open_ k, C.isAffine k⟩ =
      Ideal.span {(secPullback (f := W.ι) (sY := sM) rfl
        (le_preimage_top W.ι (C.open_ k)) f)} := by
  have hk := Scheme.ker_morphismRestrict_ideal i W ⟨C.open_ k, C.isAffine k⟩
  refine hk.trans ((ideal_restriction_eq_span sM i.ker hTop
    ((C.isAffine k).image_of_isOpenImmersion W.ι) le_top f hideal).trans ?_)
  exact congrArg (fun a ↦ Ideal.span {a})
    (congrArg (fun g ↦ g.hom f)
      (Scheme.Opens.ι_appLE W ⊤ (C.open_ k) (le_preimage_top W.ι (C.open_ k))).symm)

omit [M.IsSeparated] [Z.IsSeparated] [IsClosedImmersion i] in
include hideal in
/-- The principal divisor has empty intersection with the ambient open `D(f)`. -/
theorem principalEquation_preimage_basicOpen : i ⁻¹ᵁ M.basicOpen f = ⊥ := by
  have hmem : f ∈ i.ker.ideal ⟨⊤, hTop⟩ := by
    rw [hideal]
    exact Ideal.subset_span (Set.mem_singleton f)
  have hz := RingHom.mem_ker.mp (i.ideal_ker_le ⟨⊤, hTop⟩ hmem)
  erw [Scheme.preimage_basicOpen, hz, Scheme.basicOpen_zero]

omit [M.IsSeparated] [Z.IsSeparated] [IsClosedImmersion i] in
include hideal in
/-- On the divisor, the four-open complement is exactly the three-normal complement. -/
theorem principalFourOpen_divisorOpen (t : Fin 3 → Sec sM ⊤) :
    i ⁻¹ᵁ basicOpenSup sM (Fin.cons f t) =
      basicOpenSup sZ (regularImmersionPulledGenerators hi t) := by
  let b : Fin 4 → Sec sM ⊤ := Fin.cons f t
  calc
    i ⁻¹ᵁ basicOpenSup sM (Fin.cons f t) =
        (i ⁻¹ᵁ M.basicOpen f) ⊔
          ⨆ k : Fin 3, i ⁻¹ᵁ M.basicOpen (secToΓ sM ⊤ (t k)) := by
      change i ⁻¹ᵁ (⨆ k : Fin 4, M.basicOpen (secToΓ sM ⊤ (b k))) = _
      rw [Scheme.Hom.preimage_iSup]
      apply le_antisymm
      · apply iSup_le
        intro k
        refine Fin.cases le_sup_left (fun k ↦ ?_) k
        exact (le_iSup (fun k : Fin 3 ↦ i ⁻¹ᵁ M.basicOpen (secToΓ sM ⊤ (t k))) k).trans
          le_sup_right
      · refine sup_le
          (le_iSup (fun k : Fin 4 ↦ i ⁻¹ᵁ M.basicOpen (secToΓ sM ⊤ (b k))) (0 : Fin 4))
          (iSup_le fun k ↦ ?_)
        exact le_iSup (fun k : Fin 4 ↦ i ⁻¹ᵁ M.basicOpen (secToΓ sM ⊤ (b k)))
          k.succ
    _ = basicOpenSup sZ (regularImmersionPulledGenerators hi t) := by
      rw [principalEquation_preimage_basicOpen sM i hTop f hideal, bot_sup_eq]
      exact iSup_congr fun k ↦ (regularImmersionPulledGenerators_basicOpen hi t k).symm

end PrincipalCharts

section RestrictionAtOpen
variable {M Z : Scheme} (i : Z ⟶ M)

/-- Restriction with a chosen, equal presentation of the divisor open. -/
def principalRestrictionAtOpen (W : M.Opens) (V : Z.Opens) (hV : V = i ⁻¹ᵁ W) :
    V.toScheme ⟶ W.toScheme := i.resLE W V hV.le

instance principalRestrictionAtOpen_isClosedImmersion [IsClosedImmersion i]
    (W : M.Opens) (V : Z.Opens) (hV : V = i ⁻¹ᵁ W) :
    IsClosedImmersion (principalRestrictionAtOpen i W V hV) := by
  subst V
  simp only [principalRestrictionAtOpen, Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

variable {K : Type} [CommRing K]
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}

/-- Structure morphism of the chosen presentation of the restricted divisor. -/
theorem principalRestrictionAtOpen_comp_structure (hi : i ≫ sM = sZ)
    (W : M.Opens) (V : Z.Opens) (hV : V = i ⁻¹ᵁ W) :
    principalRestrictionAtOpen i W V hV ≫ (W.ι ≫ sM) = V.ι ≫ sZ := by
  change i.resLE W V hV.le ≫ (W.ι ≫ sM) = _
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hi]

end RestrictionAtOpen

section ChosenDivisorOpen
attribute [local semireducible] Sec Sec.commRing Sec.algebra
variable {K : Type} [Field K]
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable (sM : M ⟶ Spec (CommRingCat.of K))
variable {sU : U ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
variable (j : U ⟶ M) (i : Z ⟶ M) [IsOpenImmersion j] [IsClosedImmersion i]
variable (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ)
variable (hTop : IsAffineOpen (⊤ : M.Opens)) (f : Sec sM ⊤)
variable (hf : IsSmoothPrincipal K f)
variable (hideal : i.ker.ideal ⟨⊤, hTop⟩ = Ideal.span {secToΓ sM ⊤ f})
variable (hopen : M.basicOpen (secToΓ sM ⊤ f) = j.opensRange)

/-- Principal divisor data on an equal presentation of the restricted divisor open. -/
def restrictedPrincipalDivisorDataAtOpen
    (W : M.Opens) (V : Z.Opens) (hV : V = i ⁻¹ᵁ W) (C : FinAffineCover W.toScheme) :
    SmoothDivisorData (K := K)
      (principalRestriction_comp_structure sM j hj W)
      (principalRestrictionAtOpen_comp_structure i hi W V hV) := by
  let τ := fun k : Fin C.m ↦ secPullback (f := W.ι) (sY := sM) rfl
    (le_preimage_top W.ι (C.open_ k)) f
  refine PrincipalGeometry.divisorFromAffineCover (W.ι ≫ sM)
    (principalRestrictionAtOpen i W V hV).ker
    (principalRestrictionAtOpen i W V hV) rfl (j ∣_ W)
    (principalRestriction_comp_structure sM j hj W)
    (principalRestrictionAtOpen_comp_structure i hi W V hV) C τ ?_ ?_ ?_ ?_
  · exact fun k ↦ PrincipalGeometry.isSmoothPrincipal_of_etale _
      (W.ι.etale_appLE hTop (C.isAffine k) (le_preimage_top W.ι (C.open_ k))) hf
  · intro k
    subst V
    simpa only [principalRestrictionAtOpen, Scheme.Hom.resLE_eq_morphismRestrict] using
      restrictedPrincipalEquation_ideal sM i hTop f hideal W C k
  · intro k
    have hb := Scheme.basicOpen_appLE W.ι (C.open_ k) ⊤
      (le_preimage_top W.ι (C.open_ k)) f
    convert hb using 1
    · rfl
    · erw [principalRestriction_opensRange, hopen]
  · intro q α k
    change ((W.ι.appLE ⊤ _ _ ≫ W.toScheme.presheaf.map _) ≫
      W.toScheme.presheaf.map _).hom f =
      (W.ι.appLE ⊤ _ _ ≫ W.toScheme.presheaf.map _).hom f
    rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

/-- Restriction homomorphism for the chosen presentation, retaining unit one. -/
def principalRestrictionHomAtOpen
    (W : M.Opens) (V : Z.Opens) (hV : V = i ⁻¹ᵁ W) (C : FinAffineCover W.toScheme) :
    SmoothDivisorHom
      (affinePrincipalDivisorData sM j i hj hi hTop f hf hideal hopen)
      (restrictedPrincipalDivisorDataAtOpen sM j i hj hi hTop f hf hideal hopen W V hV C)
      (fM := W.ι) rfl (fU := (j ⁻¹ᵁ W).ι) rfl (fZ := V.ι) rfl where
  hsqU := (morphismRestrict_ι j W).symm
  hsqZ := (Scheme.Hom.resLE_comp_ι i hV.le).symm
  ρ := fun _ ↦ (0 : Fin 1)
  hρM k := le_preimage_top W.ι (C.open_ k)
  hρU _ := fun _ _ ↦ trivial
  hρZ _ := fun _ _ ↦ trivial
  hUnit {q} α := by
    change Fin (q + 1) → Fin C.m at α
    refine ⟨1, Eq.trans ?_ (one_mul _).symm⟩
    change (M.presheaf.map
      (homOfLE (opensInter_le (singleOpenCover hTop).open_
        ((fun _ ↦ (0 : Fin 1)) ∘ α) 0)).op ≫ W.ι.appLE _ _ _).hom f =
      (W.ι.appLE ⊤ (C.open_ (α 0)) _ ≫ W.toScheme.presheaf.map
        (homOfLE (opensInter_le C.open_ α 0)).op).hom f
    erw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- Four-open divisor data presented on the actual three-normal complement. -/
abbrev principalFourOpenDivisorData (t : Fin 3 → Sec sM ⊤) :=
  restrictedPrincipalDivisorDataAtOpen sM j i hj hi hTop f hf hideal hopen
    (basicOpenSup sM (Fin.cons f t))
    (basicOpenSup sZ (regularImmersionPulledGenerators hi t))
    (principalFourOpen_divisorOpen sM i hi hTop f hideal t).symm
    (basicOpenCover sM hTop (Fin.cons f t))

/-- The unit-one homomorphism on the actual three-normal complement. -/
abbrev principalFourOpenDivisorHom (t : Fin 3 → Sec sM ⊤) :
    SmoothDivisorHom
      (affinePrincipalDivisorData sM j i hj hi hTop f hf hideal hopen)
      (principalFourOpenDivisorData sM j i hj hi hTop f hf hideal hopen t)
      (fM := (basicOpenSup sM (Fin.cons f t)).ι) rfl
      (fU := (j ⁻¹ᵁ basicOpenSup sM (Fin.cons f t)).ι) rfl
      (fZ := (basicOpenSup sZ (regularImmersionPulledGenerators hi t)).ι) rfl :=
  principalRestrictionHomAtOpen sM j i hj hi hTop f hf hideal hopen
    (basicOpenSup sM (Fin.cons f t))
    (basicOpenSup sZ (regularImmersionPulledGenerators hi t))
    (principalFourOpen_divisorOpen sM i hi hTop f hideal t).symm
    (basicOpenCover sM hTop (Fin.cons f t))

variable (t : Fin 3 → Sec sM ⊤)
local notation "W₄" => basicOpenSup sM (Fin.cons f t)
local notation "V₃" => basicOpenSup sZ (regularImmersionPulledGenerators hi t)
local notation "D₄" => principalFourOpenDivisorData sM j i hj hi hTop f hf hideal hopen t
local notation "F₄" => principalFourOpenDivisorHom sM j i hj hi hTop f hf hideal hopen t

/-- The divisor cover is the restriction of the ambient principal-open cover. -/
theorem principalFourOpenDivisorData_openZ (k : Fin 4) :
    (D₄).openZ k = (V₃).ι ⁻¹ᵁ (i ⁻¹ᵁ M.basicOpen
      (secToΓ sM ⊤ ((Fin.cons f t : Fin 4 → Sec sM ⊤) k))) := by
  change principalRestrictionAtOpen i W₄ V₃
    (principalFourOpen_divisorOpen sM i hi hTop f hideal t).symm ⁻¹ᵁ
      ((W₄).ι ⁻¹ᵁ M.basicOpen (secToΓ sM ⊤ ((Fin.cons f t : Fin 4 → Sec sM ⊤) k))) = _
  change i.resLE W₄ V₃
    (principalFourOpen_divisorOpen sM i hi hTop f hideal t).symm.le ⁻¹ᵁ
      ((W₄).ι ⁻¹ᵁ M.basicOpen (secToΓ sM ⊤ ((Fin.cons f t : Fin 4 → Sec sM ⊤) k))) = _
  rw [← Scheme.Hom.comp_preimage, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_preimage]

/-- The distinguished member of the divisor cover is empty. -/
theorem principalFourOpenDivisorData_openZ_zero : (D₄).openZ (0 : Fin 4) = ⊥ := by
  rw [principalFourOpenDivisorData_openZ]
  simp only [Fin.cons_zero]
  erw [principalEquation_preimage_basicOpen sM i hTop f hideal, Scheme.Hom.preimage_bot]

variable (hTopZ : IsAffineOpen (⊤ : Z.Opens))
local notation "C₃" => basicOpenCover sZ hTopZ (regularImmersionPulledGenerators hi t)

/-- The other three members are precisely the principal-open cover on the divisor. -/
theorem principalFourOpenDivisorData_openZ_succ (k : Fin 3) :
    (D₄).openZ k.succ = (C₃).open_ k := by
  rw [principalFourOpenDivisorData_openZ]
  exact congrArg (fun O ↦ (V₃).ι ⁻¹ᵁ O)
    (regularImmersionPulledGenerators_basicOpen hi t k).symm

/-- The four-open divisor cover refines the three-open complement cover. -/
theorem principalFourOpenDivisorData_refines (k : Fin 4) :
    (D₄).openZ k ≤ (C₃).open_ (threeNormalIndex k) := by
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · rw [principalFourOpenDivisorData_openZ_zero]
    exact bot_le
  · change (D₄).openZ k.succ ≤ (C₃).open_ k
    rw [principalFourOpenDivisorData_openZ_succ sM j i hj hi hTop f hf hideal hopen t hTopZ k]

local notation "sM₄" => Scheme.Opens.ι W₄ ≫ sM
local notation "sZ₃" => Scheme.Opens.ι V₃ ≫ sZ
local notation "a₄" => principalComplementGenerators sM (Fin.cons f t)
local notation "ha₄" => principalComplementGenerators_isUnit sM hTop (Fin.cons f t)

/-- The equation on each intersection is the restriction of the first global generator. -/
theorem principalFourOpenDivisorData_equation {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    (D₄).t α = secRes sM₄ le_top (a₄ (0 : Fin 4)) := by
  change ((W₄).ι.appLE ⊤ _ _ ≫ (W₄).toScheme.presheaf.map
    (homOfLE (opensInter_le (basicOpenCover sM hTop (Fin.cons f t)).open_ α 0)).op).hom f =
      ((W₄).ι.appLE ⊤ ⊤ _ ≫ (W₄).toScheme.presheaf.map
        (homOfLE (show (basicOpenCover sM hTop (Fin.cons f t)).inter α ≤ ⊤ from le_top)).op).hom f
  erw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

/-- The ordered logarithmic cochain on the canonical four-open model. -/
def principalFourOpenLogLift (θ : deRhamSec sM ⊤ 3) : (D₄).logBicomplex.obj 7 2 :=
  principalThreeNormalLogLift D₄ a₄ ha₄ (Equiv.refl (Fin 4))
    (globalThreePullback (g := (W₄).ι) rfl θ)

/-- Every form on an intersection hitting the distinguished cover member vanishes. -/
theorem principalFourOpenDivisorData_inter_subsingleton {q : ℕ}
    (α : Fin (q + 1) → Fin 4) (k : Fin (q + 1)) (hk : α k = 0) (p : ℕ) :
    Subsingleton (deRhamSec sZ₃ ((D₄).covZ.inter α) p) := by
  have hle := opensInter_le (D₄).covZ.open_ α k
  change (D₄).covZ.inter α ≤ (D₄).openZ (α k) at hle
  rw [hk, principalFourOpenDivisorData_openZ_zero] at hle
  have hO : (D₄).covZ.inter α = ⊥ := le_bot_iff.mp hle
  have hS : Subsingleton (Sec sZ₃ ((D₄).covZ.inter α)) := by
    change Subsingleton Γ((V₃).toScheme, (D₄).covZ.inter α)
    rw [hO]
    infer_instance
  exact @Module.subsingleton (Sec sZ₃ ((D₄).covZ.inter α))
    (deRhamSec sZ₃ ((D₄).covZ.inter α) p) _ hS _ _

/-- Containment of a four-cover intersection in the corresponding three-cover intersection. -/
theorem principalFourOpenDivisorData_inter_le {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    (D₄).covZ.inter α ≤ (C₃).inter (threeNormalIndex ∘ α) :=
  le_iInf fun k ↦ (opensInter_le (D₄).covZ.open_ α k).trans
    (principalFourOpenDivisorData_refines sM j i hj hi hTop f hf hideal hopen t hTopZ (α k))

local notation "a₃" => principalComplementGenerators sZ (regularImmersionPulledGenerators hi t)
local notation "ha₃" => principalComplementGenerators_isUnit sZ hTopZ (regularImmersionPulledGenerators hi t)
variable [CharZero K]

attribute [local irreducible] Sec Sec.commRing Sec.algebra

include hideal hopen

/-- The residue is the three-normal cup on the refining four-open divisor cover. -/
theorem principalFourOpenLogLift_residue (θ : deRhamSec sM ⊤ 3) :
    logCechResidue D₄ 6 2 (principalFourOpenLogLift sM j i hj hi hTop f hf hideal hopen t θ) =
      fun (α : Fin 3 → Fin 4) ↦ formRestriction sZ₃
        (principalFourOpenDivisorData_inter_le sM j i hj hi hTop f hf hideal hopen t hTopZ α) 6
        (localThreeNormalCupCochain sZ hTopZ (regularImmersionPulledGenerators hi t)
          (formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ) (threeNormalIndex ∘ α)) := by
  unfold principalFourOpenLogLift principalThreeNormalLogLift
  refine threeNormalLogCechLift_residue_refinement D₄ (0 : Fin 4)
    (fun (α : Fin 3 → Fin 4) ↦ logarithmicCechUnit sM₄ (D₄).covM a₄ ha₄ α)
    (globalThreeCech sM₄ (D₄).covM 2 (globalThreePullback (g := (W₄).ι) rfl θ))
    C₃ threeNormalIndex
    (principalFourOpenDivisorData_refines sM j i hj hi hTop f hf hideal hopen t hTopZ)
    (localThreeNormalCupCochain sZ hTopZ (regularImmersionPulledGenerators hi t)
      (formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ)) ?_ ?_
  · intro α hα
    change Fin 3 → Fin 4 at α
    let O := (D₄).covZ.inter α
    have hI : O ≤ (C₃).inter (threeNormalIndex ∘ α) :=
      principalFourOpenDivisorData_inter_le sM j i hj hi hTop f hf hideal hopen t hTopZ α
    have hV : V₃ = i ⁻¹ᵁ W₄ := by
      with_unfolding_all exact (principalFourOpen_divisorOpen sM i hi hTop f hideal t).symm
    have hsq := globalSectionSquare hi
      (principalRestrictionAtOpen_comp_structure i hi W₄ V₃
        hV)
      (g := (W₄).ι) rfl (h := (V₃).ι) rfl
      (Scheme.Hom.resLE_comp_ι i
        hV.le)
      ((basicOpenCover sM hTop (Fin.cons f t)).inter α) O ((D₄).interZ_le α)
    let φM : Sec sM₄ ((basicOpenCover sM hTop (Fin.cons f t)).inter α) →ₐ[K] Sec sZ₃ O :=
      (D₄).mapZ α
    let φZ : Sec sZ₃ ((C₃).inter (threeNormalIndex ∘ α)) →ₐ[K] Sec sZ₃ O := secRes sZ₃ hI
    refine threeNormal_mapped_cup_eq φM φZ
      (logarithmicCechUnit sM₄ (basicOpenCover sM hTop (Fin.cons f t)) a₄ ha₄ α)
      (logarithmicCechUnit sZ₃ C₃ a₃ ha₃ (threeNormalIndex ∘ α))
      (formRestriction sM₄ (U := (D₄).covM.inter α) (V := ⊤) le_top 3
        (globalThreePullback (g := (W₄).ι) rfl θ))
      (formRestriction sZ₃ (U := (C₃).inter (threeNormalIndex ∘ α)) (V := ⊤) le_top 3
        (globalThreePullback (g := (V₃).ι) rfl (globalThreePullback hi θ))) ?_ ?_
    · intro k
      have hvM := principalComplementCechUnit_restriction_value sM hTop (Fin.cons f t)
        α k ((basicOpenCover sM hTop (Fin.cons f t)).inter α) le_rfl
      rw [secRes_id sM₄ ((basicOpenCover sM hTop (Fin.cons f t)).inter α)] at hvM
      change (logarithmicCechUnit sM₄ (basicOpenCover sM hTop (Fin.cons f t)) a₄ ha₄ α k :
          Sec sM₄ ((basicOpenCover sM hTop (Fin.cons f t)).inter α)) =
        secPullback (f := (W₄).ι) rfl
          (le_preimage_top (W₄).ι ((basicOpenCover sM hTop (Fin.cons f t)).inter α))
          ((Fin.cons f t : Fin 4 → Sec sM ⊤) (α k)) at hvM
      have hvZ := principalComplementCechUnit_restriction_value sZ hTopZ
        (regularImmersionPulledGenerators hi t) (threeNormalIndex ∘ α) k
        O hI
      have hindex : (Fin.cons f t : Fin 4 → Sec sM ⊤) (α k) =
          t (threeNormalIndex (α k)) :=
        (congrArg (Fin.cons f t : Fin 4 → Sec sM ⊤)
          (threeNormalIndex_succ_of_ne_zero (α k) (hα k))).symm
      exact mapped_unit_eq_of_global_square φM φZ
        (secPullback (f := (W₄).ι) rfl
          (le_preimage_top (W₄).ι ((basicOpenCover sM hTop (Fin.cons f t)).inter α)))
        ((secPullback (f := (V₃).ι) rfl (le_preimage_top (V₃).ι O)).comp
          (secPullback hi (le_preimage_top i ⊤))) _ _ (t (threeNormalIndex (α k)))
        (hvM.trans (congrArg (secPullback (f := (W₄).ι) rfl
          (le_preimage_top (W₄).ι ((basicOpenCover sM hTop (Fin.cons f t)).inter α))) hindex))
        hvZ hsq
    · let θZ := formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ
      let θV := formPullback (secPullback (f := (V₃).ι) rfl
        (le_preimage_top (V₃).ι ⊤)) 3 θZ
      have hglobal : formPullback φM 3
          (formPullback (secPullback (f := (W₄).ι) rfl
            (le_preimage_top (W₄).ι ((basicOpenCover sM hTop (Fin.cons f t)).inter α))) 3 θ) =
          formPullback (secPullback (f := (V₃).ι) rfl (le_preimage_top (V₃).ι O)) 3 θZ := by
        dsimp only [φM, O, θZ]
        have h := deRhamMap_square hsq θ
        exact h
      exact (congrArg (formPullback φM 3)
        (openGlobalForm_restriction sM W₄
          ((basicOpenCover sM hTop (Fin.cons f t)).inter α) 3 θ)).trans
        (hglobal.trans ((openGlobalForm_restriction sZ V₃ O 3 θZ).symm.trans
          (deRhamSecRes_comp_apply sZ₃ hI le_top 3 θV).symm))
  · intro α k hk
    exact principalFourOpenDivisorData_inter_subsingleton
      sM j i hj hi hTop f hf hideal hopen t α k hk 6

variable (hTopZeroZ : ∀ W : Z.Opens, IsAffineOpen W → Subsingleton (deRhamSec sZ W 7))

/-- Total residue is refinement of the actual frozen three-normal cocycle. -/
theorem principalFourOpenLogLift_residue_total (θ : deRhamSec sM ⊤ 3) :
    (D₄).resObj 8 ((D₄).logBicomplex.totSingle (by decide : 7 + 2 = 9)
      (principalFourOpenLogLift sM j i hj hi hTop f hf hideal hopen t θ)) =
      (refinementMap sZ₃ C₃ (D₄).covZ threeNormalIndex
        (principalFourOpenDivisorData_refines sM j i hj hi hTop f hf hideal hopen t hTopZ)).f 8
        (closedCechCycle sZ₃ C₃ 8 rfl
          (localThreeNormalCupClosed sZ hTopZ (regularImmersionPulledGenerators hi t) hTopZeroZ
            (formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ))).val := by
  refine (resObj_totSingle_threeNormal D₄ _).trans ?_
  refine (congrArg ((cechDeRhamBicomplex sZ₃ (D₄).covZ).totSingle
    (by decide : 6 + 2 = 8))
    (principalFourOpenLogLift_residue sM j i hj hi hTop f hf hideal hopen t hTopZ θ)).trans ?_
  exact (refinementMap_totSingle sZ₃ C₃ (D₄).covZ threeNormalIndex
    (principalFourOpenDivisorData_refines sM j i hj hi hTop f hf hideal hopen t hTopZ)
    (localThreeNormalCupCochain sZ hTopZ (regularImmersionPulledGenerators hi t)
      (formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ))).symm

variable (hTopZeroM : ∀ W : M.Opens, IsAffineOpen W → Subsingleton (deRhamSec sM W 8))

section DivisorTopForms
attribute [local semireducible] Sec Sec.commRing Sec.algebra
omit hopen [M.IsSeparated] [Z.IsSeparated] in
include hi hf hTopZeroM hTopZ in
/-- Residue surjectivity lowers affine top-form vanishing by one along the divisor. -/
theorem principalHypersurface_topZero7 (W : Z.Opens) (hW : IsAffineOpen W) :
    Subsingleton (deRhamSec sZ W 7) := by
  let φ := secRes sM (M.basicOpen_le f)
  let ψ := secPullback hi (le_preimage_top i ⊤)
  have hloc : IsAlgLocAway φ f :=
    PrincipalGeometry.secRes_basicOpen_isLocalization sM hTop f
  have hquot : IsAlgQuotBy ψ f :=
    PrincipalGeometry.closedRestriction_isQuotient i sM hi i.ker rfl hTop f hideal
      ⊤ (i.preimage_top).symm (le_preimage_top i ⊤)
  have hB := hTopZeroM (M.basicOpen f) (hTop.basicOpen f)
  have hL : Subsingleton (logForms (K := K) φ f 8) :=
    ⟨fun x y ↦ Subtype.ext (hB.elim x.val y.val)⟩
  have : Subsingleton (deRhamSec sZ ⊤ 7) :=
    @Function.Surjective.subsingleton _ _ _ hL
      (localRes_surjective hloc hquot hf 7)
  exact QcrGysinBTMonicProjectiveTraceSeal.deRhamSec_subsingleton_of_le
    sZ hW hTopZ le_top 7
end DivisorTopForms

/-- The actual four-normal cycle on the canonical ambient cover. -/
abbrev principalFourOpenCupCycle (θ : deRhamSec sM ⊤ 3) :
    (cechDeRhamComplex sM₄ (D₄).covM).cycles 10 := by
  let c := closedCechCycle sM₄ (basicOpenCover sM hTop (Fin.cons f t)) 10 rfl
    (localFourNormalCupClosed sM hTop (Fin.cons f t) hTopZeroM θ)
  with_unfolding_all exact c

/-- The regular term in the double fiber is the negative of the four-normal right cup. -/
theorem principalFourOpenLogLift_totalDifferential (θ : deRhamSec sM ⊤ 3) :
    (D₄).logComplex.d 9 ((D₄).logBicomplex.totSingle (by decide : 7 + 2 = 9)
      (principalFourOpenLogLift sM j i hj hi hTop f hf hideal hopen t θ)) =
      -(D₄).incl1.f 10
        (-(principalFourOpenCupCycle sM j i hj hi hTop f hf hideal hopen t hTopZeroM θ).val) := by
  have hu : IsUnit (secPullback (principalRestriction_comp_structure sM j hj W₄)
      (le_preimage_top (j ∣_ W₄) ⊤) (a₄ (0 : Fin 4))) := by
    apply isUnit_secPullback_of_range_le_basicOpen
    rw [principalRestriction_opensRange, ← hopen]
    change (W₄).ι ⁻¹ᵁ M.basicOpen (secToΓ sM ⊤ f) ≤
      (W₄).toScheme.basicOpen ((W₄).ι.appLE ⊤ ⊤ _ (secToΓ sM ⊤ f))
    erw [Scheme.basicOpen_appLE, top_inf_eq]
  have hZeroM₂ := openPullback_topZero (W₄).ι rfl 8 hTopZeroM
  have hZeroU₂ := openPullback_topZero (j ∣_ W₄)
    (principalRestriction_comp_structure sM j hj W₄) 8 hZeroM₂
  have h := principalThreeNormalLogLift_totalDifferential D₄ a₄ ha₄ hZeroU₂
    (Equiv.refl (Fin 4))
    (globalThreePullback (g := (W₄).ι) rfl θ)
    hu.unit (principalFourOpenDivisorData_equation sM j i hj hi hTop f hf hideal hopen t)
    hu.unit_spec
  change (D₄).logComplex.d 9 _ = -(D₄).incl1.f 10
    ((cechDeRhamBicomplex sM₄ (basicOpenCover sM hTop (Fin.cons f t))).totSingle
      (by decide : 7 + 3 = 10) _ ) at h
  unfold principalNormalCupCochain at h
  erw [principalNormalCupCochain_eq_neg_localFour sM hTop (Fin.cons f t) θ,
    totSingle_neg] at h
  with_unfolding_all exact h

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support

local notation "hTopZeroZ" =>
  principalHypersurface_topZero7 sM i hi hTop f hf hideal hTopZ hTopZeroM

/-- Local divisor transitivity, with exact multiplier `+1` for the ordered normals. -/
theorem localSupportedDivisorGysinNine_eq_fourNormalCup
    (hM : Nonempty (FinAffineCover M)) (hM₄ : Nonempty (FinAffineCover (W₄).toScheme))
    (hZ : Nonempty (FinAffineCover Z)) (hZ₃ : Nonempty (FinAffineCover (V₃).toScheme))
    (θ : deRhamSec sM ⊤ 3) :
    (supportedDivisorGysinNine F₄ hM hM₄ hZ hZ₃).toFun
      (localThreeNormalCupSupportClass sZ hTopZ (regularImmersionPulledGenerators hi t)
        hTopZeroZ hZ hZ₃ (formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ)) =
      localFourNormalCupSupportClass sM hTop (Fin.cons f t) hTopZeroM hM hM₄ θ := by
  let c₄ := principalFourOpenCupCycle sM j i hj hi hTop f hf hideal hopen t hTopZeroM θ
  let c₃ := closedCechCycle sZ₃ C₃ 8 rfl
    (localThreeNormalCupClosed sZ hTopZ (regularImmersionPulledGenerators hi t)
      hTopZeroZ (formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ))
  let lambda := (D₄).logBicomplex.totSingle (by decide : 7 + 2 = 9)
    (principalFourOpenLogLift sM j i hj hi hTop f hf hideal hopen t θ)
  have h : (supportedDivisorGysinNine F₄ hM hM₄ hZ hZ₃).toFun
      (positiveCycleClass (j := (V₃).ι) rfl hZ hZ₃ C₃ 8 c₃) =
      positiveCycleClass (j := (W₄).ι) rfl hM hM₄ (D₄).covM 10 c₄ :=
    supportedDivisorGysinNine_of_principalLift F₄ lambda c₄
    (principalFourOpenLogLift_totalDifferential sM j i hj hi hTop f hf hideal hopen t hTopZeroM θ)
    C₃ threeNormalIndex
    (principalFourOpenDivisorData_refines sM j i hj hi hTop f hf hideal hopen t hTopZ)
    c₃
    (principalFourOpenLogLift_residue_total sM j i hj hi hTop f hf hideal hopen t hTopZ hTopZeroZ θ)
    hM hM₄ hZ hZ₃
  have hs := positiveCycleClass_closedCech (g := (V₃).ι) rfl hZ hZ₃ C₃
    (localThreeNormalCupClosed sZ hTopZ (regularImmersionPulledGenerators hi t)
      hTopZeroZ (formPullback (secPullback hi (le_preimage_top i ⊤)) 3 θ))
  have ht := positiveCycleClass_closedCech (g := (W₄).ι) rfl hM hM₄
    (basicOpenCover sM hTop (Fin.cons f t))
    (localFourNormalCupClosed sM hTop (Fin.cons f t) hTopZeroM θ)
  have h' := (congrArg (supportedDivisorGysinNine F₄ hM hM₄ hZ hZ₃).toFun hs.symm).trans (h.trans ht)
  with_unfolding_all exact h'

end ChosenDivisorOpen

end QcrGysinBTDivisorNormClose

end

end

section

/-!
# The ordered divisor comparison and coherent overlap representatives

The coherent-lift boundary follows Astra's final-seal blueprint, §§4 and 6B.
The construction is parameterized by a degree-three overlap curve Gysin and
its coherent lift. The lift retains the normal row, coherent support enlargement,
and their restriction comparisons before passing to de Rham cohomology.
In particular, no inverse of `overlapFractionToSupport` is used.

The local instantiation retains the chosen principal geometric realization of
the specified smooth-chart algebra. The local divisor comparison has multiplier
`+1`; the subsequent passage from the four-normal cup to a positive fraction
has multiplier `localCupUnit = -1`. The coherent lift must retain the global
representative comparison in this convention.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrHypersurfaceResidue
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass QcrGysinBT QcrGysinBTFinal QcrGysinBTDivisorNorm QcrGysinBTDivisorNormClose
open QcrGysinBTGlobalBridge QcrGysinBTGlobalEnlargeDet QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTMonicFractions QcrGysinBTCoherentGysin QcrGysinBTCoherentGysinClose
open QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorSeal
open QcrGysinBTGlobalCurveGysin QcrGysinBTCurveCoverMV QcrGysinBTMVSourceGlue
open QcrGysinBTMVSource QcrGysinBTNumeratorBridge

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] supportedDivisorGysinNine localThreeNormalCupSupportClass
attribute [local irreducible] localFourNormalCupSupportClass
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] overlapFractionToSupport chartDenominator overlapCurveIdeal
attribute [local irreducible] overlapTopFraction chartNormals chartMonics chartCurveRestriction
attribute [local irreducible] chartMatrix chartTopCoord chartMonicLocalizationMap

namespace QcrGysinBTOverlapDivisorBridge

/-- The last three equations, retaining the order after the hypersurface equation. -/
def chartAmbientThree (a : SmoothIncidenceChart) : Fin 3 → SmoothIncidenceRing a :=
  fun k ↦ chartNormals a k.succ

theorem chartNormals_cons (a : SmoothIncidenceChart) :
    chartNormals a = Fin.cons (chartNormals a 0) (chartAmbientThree a) := by
  funext k
  exact Fin.cases rfl (fun _ ↦ rfl) k

/-- These are exactly the three equations used by the fixed hypersurface cover. -/
theorem chartAmbientThree_on_hypersurface (a : SmoothIncidenceChart)
    {T : ambientXL.Opens} (hT : T ≤ W (chartDenominator a)) :
    chartToSections a hT ∘ chartNormals a = Fin.cons 0 (chartThree a hT) :=
  chartToSections_normals a hT

section SmoothChart
variable {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable (sM : M ⟶ Spec (CommRingCat.of GenericField))
variable {sU : U ⟶ Spec (CommRingCat.of GenericField)}
variable {sZ : Z ⟶ Spec (CommRingCat.of GenericField)}
variable (j : U ⟶ M) (i : Z ⟶ M) [IsOpenImmersion j] [IsClosedImmersion i]
variable (hj : j ≫ sM = sU) (hi : i ≫ sM = sZ)
variable (hTop : IsAffineOpen (⊤ : M.Opens)) (hTopZ : IsAffineOpen (⊤ : Z.Opens))
variable (a : SmoothIncidenceChart) (coordinates : SmoothIncidenceRing a →ₐ[GenericField] Sec sM ⊤)

abbrev smoothChartEquation : Sec sM ⊤ := coordinates (chartNormals a 0)
abbrev smoothChartThree : Fin 3 → Sec sM ⊤ := coordinates ∘ chartAmbientThree a

variable (hf : IsSmoothPrincipal GenericField (smoothChartEquation sM a coordinates))
variable (hideal : i.ker.ideal ⟨⊤, hTop⟩ = Ideal.span {secToΓ sM ⊤ (smoothChartEquation sM a coordinates)})
variable (hopen : M.basicOpen (secToΓ sM ⊤ (smoothChartEquation sM a coordinates)) = j.opensRange)

/-- The canonical divisor data for the four smooth-chart equations in their fixed order. -/
abbrev smoothChartDivisorData :=
  principalFourOpenDivisorData sM j i hj hi hTop (smoothChartEquation sM a coordinates) hf hideal hopen (smoothChartThree sM a coordinates)

/-- Restriction to the four-open complement has unit `+1`. -/
abbrev smoothChartDivisorHom :=
  principalFourOpenDivisorHom sM j i hj hi hTop (smoothChartEquation sM a coordinates) hf hideal hopen (smoothChartThree sM a coordinates)

variable (hTopZeroM : ∀ T : M.Opens, IsAffineOpen T → Subsingleton (deRhamSec sM T 8))
variable (hM : Nonempty (FinAffineCover M))
variable (hMfour : Nonempty (FinAffineCover (basicOpenSup sM (Fin.cons (smoothChartEquation sM a coordinates) (smoothChartThree sM a coordinates))).toScheme))
variable (hZ : Nonempty (FinAffineCover Z))
variable (hZthree : Nonempty (FinAffineCover
  (basicOpenSup sZ (regularImmersionPulledGenerators hi (smoothChartThree sM a coordinates))).toScheme))

/-- Local transitivity for every smooth chart, with exact multiplier `κ = +1`.
The coordinate map realizes its four equations on the chosen principal divisor chart. -/
theorem smoothChartDivisorGysinNine_eq_fourNormalCup
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    supportedDivisorGysinNine
      (smoothChartDivisorHom sM j i hj hi hTop a coordinates hf hideal hopen)
      hM hMfour hZ hZthree
      (localThreeNormalCupSupportClass sZ hTopZ (regularImmersionPulledGenerators hi (smoothChartThree sM a coordinates))
        (principalHypersurface_topZero7 sM i hi hTop
          (smoothChartEquation sM a coordinates) hf hideal hTopZ hTopZeroM) hZ hZthree (formPullback (secPullback hi (le_preimage_top i ⊤)) 3
          (deRhamMap coordinates 3 η))) =
      localFourNormalCupSupportClass sM hTop (Fin.cons (smoothChartEquation sM a coordinates) (smoothChartThree sM a coordinates)) hTopZeroM hM hMfour
        (deRhamMap coordinates 3 η) := by
  exact localSupportedDivisorGysinNine_eq_fourNormalCup sM j i hj hi hTop (smoothChartEquation sM a coordinates) hf hideal hopen (smoothChartThree sM a coordinates)
    hTopZ hTopZeroM hM hMfour hZ hZthree (deRhamMap coordinates 3 η)

end SmoothChart

/-- Three-forms on the actual affine curve overlap. -/
abbrev OverlapSource := deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3

/-- The degree-six coherent normal row, before applying the divisor map. -/
abbrev OverlapNormalRow := coherentTwo sAmbientXL CW.toAmbient 6 X₀₁

abbrev ChartNormalFractions (a : SmoothIncidenceChart) :=
  GenFrac (deRhamModule GenericField (SmoothIncidenceRing a) 7) (chartNormals a)

abbrev LocalizedOverlapFractions (g : S) :=
  LocalizedModule (Submonoid.powers g) OverlapFractions

/-- The curve complement in the affine hypersurface overlap. -/
abbrev curveOverlapOff : X₀₁.toScheme.Opens := X₀₁.ι ⁻¹ᵁ U_C

abbrev overlapAmbientCover : Nonempty (FinAffineCover X₀₁.toScheme) :=
  ⟨FinAffineCover.ofIsAffineOpen X₀₁_isAffine⟩

abbrev CurveOverlapSupport (hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)) :=
  H_dR_support (j := curveOverlapOff.ι) (sX := X₀₁.ι ≫ sAmbientXL) rfl
    overlapAmbientCover hOff 9

private def curveRepresentativeCondition
    {hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)}
    (G : OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff)
    (N : OverlapSource →ₗ[GenericField] OverlapNormalRow)
    (R : OverlapNormalRow →ₗ[GenericField] CurveOverlapSupport hOff) : Prop :=
  ∀ θ, G θ = R (N θ)

private def divisorRepresentativeCondition
    {hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)}
    (P : CurveOverlapSupport hOff →ₗ[GenericField] MonicOverlapSupport)
    (R : OverlapNormalRow →ₗ[GenericField] CurveOverlapSupport hOff)
    (E : OverlapNormalRow →ₗ[GenericField] OverlapFractions) : Prop :=
  ∀ x, P (R x) = -overlapFractionToSupport (E x)

private def chartNormalCondition
    (N : OverlapSource →ₗ[GenericField] OverlapNormalRow)
    (L : ∀ a, OverlapNormalRow →+ ChartNormalFractions a) : Prop :=
  ∀ θ a, L a (N θ) =
    coherentLocalGysinOnQuotient (chartNormals a) (deRhamMap (chartCurveRestriction a) 3 θ)

private def chartRestrictionCondition
    (E : OverlapNormalRow →ₗ[GenericField] OverlapFractions)
    (L : ∀ a, OverlapNormalRow →+ ChartNormalFractions a)
    (T : ∀ a, ChartNormalFractions a →+ LocalizedOverlapFractions (chartDenominator a)) : Prop :=
  ∀ a x, overlapFractionLocalization (chartDenominator a) (E x) = T a (L a x)

private def chartFirstFractionCondition
    (T : ∀ a, ChartNormalFractions a →+ LocalizedOverlapFractions (chartDenominator a)) : Prop :=
  ∀ a (η : deRhamModule GenericField (SmoothIncidenceRing a) 3),
    T a (genFrac
      (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η (normalWedge (chartNormals a)))
      (chartNormals a)) =
    chartFirstTopFraction a (chartMonicLocalizationMap a ((chartMatrix a).det * chartTopCoord a
      (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η (normalWedge (chartNormals a)))))

private def complementRestrictionCondition
    (E : OverlapNormalRow →ₗ[GenericField] OverlapFractions)
    (T : ∀ g : S, coherentTwo sAmbientXL CW.toAmbient 6 (W g) →+
      LocalizedOverlapFractions g) : Prop :=
  ∀ g x, overlapFractionLocalization g (E x) =
    T g (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap g) x)

set_option genInjectivity false in
set_option genSizeOf false in
/-- An independently specified curve Gysin and its coherent divisor lift.

The row realization and divisor comparison retain the global representative
identity. The chart fields are coherent restriction/enlargement laws, including
the ordered determinant rule on first fractions. The complement field factors
restriction through the actual coherent normal row on `W g`.

These are geometric input data, not a construction of the global curve Gysin.
In particular, none of the fields compares with `overlapTopFraction`.
-/
structure CoherentOverlapLiftData where
  hOff : Nonempty (FinAffineCover curveOverlapOff.toScheme)
  curveOverlapGysin3 : OverlapSource →ₗ[GenericField] CurveOverlapSupport hOff
  normalImage : OverlapSource →ₗ[GenericField] OverlapNormalRow
  normalToSupport : OverlapNormalRow →ₗ[GenericField] CurveOverlapSupport hOff
  curve_representative : curveRepresentativeCondition curveOverlapGysin3 normalImage normalToSupport
  divisorAndEnlarge : CurveOverlapSupport hOff →ₗ[GenericField] MonicOverlapSupport
  coherentEnlarge : OverlapNormalRow →ₗ[GenericField] OverlapFractions
  divisor_representative : divisorRepresentativeCondition divisorAndEnlarge normalToSupport coherentEnlarge
  chartNormal : ∀ a, OverlapNormalRow →+ ChartNormalFractions a
  chart_normal : chartNormalCondition normalImage chartNormal
  chartEnlarge : ∀ a, ChartNormalFractions a →+ LocalizedOverlapFractions (chartDenominator a)
  chart_restriction : chartRestrictionCondition coherentEnlarge chartNormal chartEnlarge
  chart_first_fraction : chartFirstFractionCondition chartEnlarge
  complementEnlarge : ∀ g : S,
    coherentTwo sAmbientXL CW.toAmbient 6 (W g) →+ LocalizedOverlapFractions g
  complement_restriction : complementRestrictionCondition coherentEnlarge complementEnlarge

/-- Coherent normal image followed by coherent divisor/enlargement descent. -/
def overlapCoherentImage (D : CoherentOverlapLiftData) :
    OverlapSource →ₗ[GenericField] OverlapFractions :=
  D.coherentEnlarge.comp D.normalImage

/-- The independent degree `3 → 9 → 11` geometric pushforward. -/
def overlapPushforward (D : CoherentOverlapLiftData) :
    OverlapSource →ₗ[GenericField] MonicOverlapSupport :=
  D.divisorAndEnlarge.comp D.curveOverlapGysin3

/-- Global representative comparison, retaining the negative four-normal cup unit. -/
theorem overlapPushforward_coherent (D : CoherentOverlapLiftData) (θ : OverlapSource) :
    overlapPushforward D θ =
      (localCupUnit : GenericField) • overlapFractionToSupport (overlapCoherentImage D θ) := by
  simpa only [overlapPushforward, overlapCoherentImage, LinearMap.comp_apply,
    D.curve_representative θ, localCupUnit_val, neg_one_smul] using
    D.divisor_representative (D.normalImage θ)

/-- The coherent chart restriction is the ordered four-normal determinant fraction. -/
theorem overlapCoherentImage_chart (D : CoherentOverlapLiftData) (θ : OverlapSource)
    (a : SmoothIncidenceChart) :
    overlapFractionLocalization (chartDenominator a) (overlapCoherentImage D θ) =
      overlapFractionLocalization (chartDenominator a) (overlapTopFraction θ) := by
  exact QcrGysinBTCoherentOverlapLift.overlapCoherentImage_chart_of_local_fourNormal
    (overlapCoherentImage D) θ a (fun η hη ↦
      (D.chart_restriction a (D.normalImage θ)).trans
        ((congrArg (D.chartEnlarge a)
          ((D.chart_normal θ a).trans (chart_coherent_transition a θ η hη).1)).trans
          (D.chart_first_fraction a η)))

/-- Off the actual curve the coherent normal row vanishes before de Rham quotienting. -/
theorem overlapCoherentImage_complement (D : CoherentOverlapLiftData) (θ : OverlapSource)
    (g : S) (hg : g ∈ overlapCurveIdeal) :
    overlapFractionLocalization g (overlapCoherentImage D θ) = 0 := by
  exact QcrGysinBTCoherentOverlapLift.overlapCoherentImage_complement_of_zero_off_curve
    (overlapCoherentImage D) θ g hg (AddMonoidHom.id _) Function.injective_id
    (fun h ↦ (D.complement_restriction g (D.normalImage θ)).trans
      ((congrArg (D.complementEnlarge g)
        (W_coherentTwo_eq_zero g h 6
          (coherentRes sAmbientXL CW.toAmbient 6 (W_le_overlap g) (D.normalImage θ)))).trans
        (map_zero (D.complementEnlarge g))))

/-- The independently constructed coherent image is forced by its restrictions. -/
theorem overlapCoherentImage_eq (D : CoherentOverlapLiftData) (θ : OverlapSource) :
    overlapCoherentImage D θ = overlapTopFraction θ := by
  exact (master_coherent_overlap_gluing θ (overlapCoherentImage D θ)
    (overlapCoherentImage_chart D θ) (overlapCoherentImage_complement D θ)).1

/-- The unit used by the coherent representative comparison is exactly negative one.
The supported normalization is `localFourNormalCupSupportClass_eq` in the frozen import. -/
theorem localCupUnit_eq_neg_one : (localCupUnit : GenericField) = -1 := localCupUnit_val

end QcrGysinBTOverlapDivisorBridge

end

end
