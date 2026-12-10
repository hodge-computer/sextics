import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import HodgeComputer.Constructions.CechDeRham.ProjectiveResidue

/-!
# Residue trace binding and supported Künneth extraction

The tensor extraction retains the nonzero trace pairing, so an idempotent preserving
support and the pairing yields a supported fixed vector.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u v w

section TensorExtraction

variable {K : Type u} [Field K]
variable {V : Type v} {W W' : Type w}
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- Contract the first factor of a tensor by a linear functional. -/
def tensorContractLeft (ell : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap ∘ₗ ell.rTensor W

/-- Contraction commutes with a map on the second factor. -/
theorem tensorContractLeft_natural (ell : V →ₗ[K] K) (r : W →ₗ[K] W')
    (t : V ⊗[K] W) :
    r (tensorContractLeft ell t) =
      tensorContractLeft ell (TensorProduct.map LinearMap.id r t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [tensorContractLeft]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Evaluation of the slant is the pairing with the contracted tensor. -/
theorem tensorContractLeft_pairing (ell : V →ₗ[K] K) (pairing : W →ₗ[K] K)
    (t : V ⊗[K] W) :
    pairing (tensorContractLeft ell t) =
      ell ((TensorProduct.rid K V) (pairing.lTensor V t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [tensorContractLeft, mul_comm]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- A nonzero slant of a tensor killed by restriction detects a kernel vector with
nonzero pairing. No finite-dimensionality hypothesis is needed. -/
theorem exists_ker_pairing_ne_zero_of_tensor_vanish
    (r : W →ₗ[K] W') (pairing : W →ₗ[K] K) (t : V ⊗[K] W)
    (hzero : TensorProduct.map LinearMap.id r t = 0)
    (hne : (TensorProduct.rid K V) (pairing.lTensor V t) ≠ 0) :
    ∃ y : W, y ≠ 0 ∧ r y = 0 ∧ pairing y ≠ 0 := by
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_ne_zero K hne
  have hp : pairing (tensorContractLeft ell t) ≠ 0 :=
    (tensorContractLeft_pairing ell pairing t).trans_ne hell
  refine ⟨tensorContractLeft ell t, ?_, ?_, hp⟩
  · exact fun h ↦ hp (h ▸ pairing.map_zero)
  · rw [tensorContractLeft_natural, hzero, map_zero]

end TensorExtraction

section SupportedExtraction

variable {K : Type u} [Field K]
variable {P X M U MU : Scheme.{u}}
variable [P.IsSeparated] [X.IsSeparated] [M.IsSeparated] [U.IsSeparated] [MU.IsSeparated]
variable {sP : P ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sMU : MU ⟶ Spec (CommRingCat.of K)}
variable (D : KProdData sP sX sM) (DU : KProdData sP sU sMU)
variable (F : KProdHom DU D) (hFP : F.fX = 𝟙 P)
variable (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
variable (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
variable (hMU : Nonempty (FinAffineCover MU))

include hFP

/-- Restriction of an ambient class to zero kills each restricted Künneth component.
The morphism of product data records both product projections and their compatibility. -/
theorem HdRTensor_proj_restrict_eq_zero (p q : ℕ)
    (gamma : H_dR sM hM (Int.ofNat (p + q)))
    (hzero : H_dR_pullback F.hP hMU hM (Int.ofNat (p + q)) gamma = 0) :
    TensorProduct.map LinearMap.id (H_dR_pullback F.hY hU hX (Int.ofNat q))
      (HdRTensor.proj sP hP sX hX p q rfl
        ((H_dR_kunnethEquiv D hP hX hM (p + q)).symm gamma)) = 0 := by
  let t := (H_dR_kunnethEquiv D hP hX hM (p + q)).symm gamma
  have ht : H_dR_kunnethMap D hP hX hM (p + q) t = gamma :=
    (H_dR_kunnethEquiv D hP hX hM (p + q)).apply_symm_apply gamma
  have hnat := H_dR_kunnethMap_natural_apply F hP hU hMU hP hX hM (p + q) t
  rw [ht, hzero] at hnat
  have hz := (H_dR_kunnethMap_bijective DU hP hU hMU (p + q)).1
    (hnat.symm.trans (map_zero _).symm)
  have hleft : H_dR_pullback F.hX hP hP (Int.ofNat p) = LinearMap.id := by
    have aux : ∀ (f : P ⟶ P) (hf : f = 𝟙 P) (hs : f ≫ sP = sP),
        H_dR_pullback hs hP hP (Int.ofNat p) = LinearMap.id := by
      intro f hf hs
      subst hf
      exact H_dR_pullback_id sP hP (Int.ofNat p)
    exact aux F.fX hFP F.hX
  have hpq := congrFun (congrFun (congrFun hz p) q) ⟨rfl⟩
  rw [hleft] at hpq
  exact hpq

/-- A supported ambient correspondence whose pushforward pairs nontrivially with `alpha`
produces a class on the second factor with the same support condition and nonzero pairing. -/
theorem exists_nonzero_supported_H_dR_of_kunnethPushforward_ne_zero
    (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tau : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gamma : H_dR sM hM (Int.ofNat (p + q₁))) (alpha : H_dR sX hX (Int.ofNat q₂))
    (hzero : H_dR_pullback F.hP hMU hM (Int.ofNat (p + q₁)) gamma = 0)
    (hne : kunnethPushforward D hP hX hM p d tau
      (H_dR_cast sM hM (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
        (H_dR_cup sM hM (p + q₁) q₂ gamma
          (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) ≠ 0) :
    ∃ beta : H_dR sX hX (Int.ofNat q₁), beta ≠ 0 ∧
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 ∧
      tau (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ beta alpha)) ≠ 0 := by
  rw [kunnethPushforward_cup_pullback_eq D hP hX hM p q₁ q₂ d hq] at hne
  exact exists_ker_pairing_ne_zero_of_tensor_vanish _ _ _
    (HdRTensor_proj_restrict_eq_zero D DU F hFP hP hX hM hU hMU p q₁ gamma hzero) hne

/-- Applying a projector preserves support and the detecting pairing, and makes the
extracted nonzero class fixed by the projector. -/
theorem exists_nonzero_supported_eigenvector_of_kunnethPushforward_ne_zero
    (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tau : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gamma : H_dR sM hM (Int.ofNat (p + q₁))) (alpha : H_dR sX hX (Int.ofNat q₂))
    (hzero : H_dR_pullback F.hP hMU hM (Int.ofNat (p + q₁)) gamma = 0)
    (hne : kunnethPushforward D hP hX hM p d tau
      (H_dR_cast sM hM (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
        (H_dR_cup sM hM (p + q₁) q₂ gamma
          (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) ≠ 0)
    (proj : H_dR sX hX (Int.ofNat q₁) →ₗ[K] H_dR sX hX (Int.ofNat q₁))
    (hidem : proj.comp proj = proj)
    (hker : ∀ beta, H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 →
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) (proj beta) = 0)
    (hadjoint : ∀ beta, tau (H_dR_cast sX hX (congrArg Int.ofNat hq)
      (H_dR_cup sX hX q₁ q₂ beta alpha)) =
      tau (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ (proj beta) alpha))) :
    ∃ beta : H_dR sX hX (Int.ofNat q₁), beta ≠ 0 ∧ proj beta = beta ∧
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 ∧
      tau (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ beta alpha)) ≠ 0 := by
  obtain ⟨beta, _, hb, hp⟩ := exists_nonzero_supported_H_dR_of_kunnethPushforward_ne_zero
    D DU F hFP hP hX hM hU hMU p q₁ q₂ d hq tau gamma alpha hzero hne
  rw [hadjoint beta] at hp
  refine ⟨proj beta, ?_, LinearMap.congr_fun hidem beta, hker beta hb, hp⟩
  intro hz
  exact hp (by rw [hz, map_zero, LinearMap.zero_apply, map_zero, map_zero])

/-- A trace binding and a nonzero trace class supply the nonvanishing input to the
supported projector extraction theorem. -/
theorem exists_nonzero_supported_eigenvector_of_trace_ne_zero
    (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tau : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gamma : H_dR sM hM (Int.ofNat (p + q₁))) (alpha : H_dR sX hX (Int.ofNat q₂))
    (hzero : H_dR_pullback F.hP hMU hM (Int.ofNat (p + q₁)) gamma = 0)
    (omegaClass : H_dR sP hP (Int.ofNat p))
    (htrace : kunnethPushforward D hP hX hM p d tau
      (H_dR_cast sM hM (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
        (H_dR_cup sM hM (p + q₁) q₂ gamma
          (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) = omegaClass)
    (homega : omegaClass ≠ 0)
    (proj : H_dR sX hX (Int.ofNat q₁) →ₗ[K] H_dR sX hX (Int.ofNat q₁))
    (hidem : proj.comp proj = proj)
    (hker : ∀ beta, H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 →
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) (proj beta) = 0)
    (hadjoint : ∀ beta, tau (H_dR_cast sX hX (congrArg Int.ofNat hq)
      (H_dR_cup sX hX q₁ q₂ beta alpha)) =
      tau (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ (proj beta) alpha))) :
    ∃ beta : H_dR sX hX (Int.ofNat q₁), beta ≠ 0 ∧ proj beta = beta ∧
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 ∧
      tau (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ beta alpha)) ≠ 0 := by
  exact exists_nonzero_supported_eigenvector_of_kunnethPushforward_ne_zero
    D DU F hFP hP hX hM hU hMU p q₁ q₂ d hq tau gamma alpha hzero
    (htrace.trans_ne homega) proj hidem hker hadjoint

end SupportedExtraction

section IntegerCup

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)

/-- The Čech cup product extended by zero to negative degrees. -/
def cechCupInt : ∀ a b : ℤ,
    (cechDeRhamComplex sX V).obj a →ₗ[K]
      (cechDeRhamComplex sX V).obj b →ₗ[K] (cechDeRhamComplex sX V).obj (a + b)
  | .ofNat a, .ofNat b => cechCup sX V a b
  | .negSucc _, _ => 0
  | .ofNat _, .negSucc _ => 0

/-- Integer-degree Leibniz rule, with the existing Čech totalization sign. -/
theorem cechCupInt_d (a b : ℤ)
    (x : (cechDeRhamComplex sX V).obj a) (y : (cechDeRhamComplex sX V).obj b) :
    (cechDeRhamComplex sX V).d (a + b) (cechCupInt sX V a b x y) =
      (cechDeRhamComplex sX V).objEq (by omega : (a + 1) + b = (a + b) + 1)
        (cechCupInt sX V (a + 1) b ((cechDeRhamComplex sX V).d a x) y) +
      (a.negOnePow : ℤ) •
        (cechDeRhamComplex sX V).objEq (by omega : a + (b + 1) = (a + b) + 1)
          (cechCupInt sX V a (b + 1) x ((cechDeRhamComplex sX V).d b y)) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      change (cechDeRhamBicomplex sX V).totObj a at x
      change (cechDeRhamBicomplex sX V).totObj b at y
      have hcast : ∀ (i j : ℕ) (h : i = j)
          (z : (cechDeRhamBicomplex sX V).totObj i),
          (cechDeRhamComplex sX V).objEq (congrArg Int.ofNat h) z =
            fun p q hpq ↦ z p q ⟨hpq.down.trans h.symm⟩ := by
        intro i j h z
        subst h
        rfl
      change (cechDeRhamBicomplex sX V).totD (a + b) (cechCup sX V a b x y) = _
      rw [cechCup_totD]
      congr 1
      exact (hcast (a + 1 + b) (a + b + 1) (Nat.succ_add a b)
        (cechCup sX V (a + 1) b ((cechDeRhamBicomplex sX V).totD a x) y)).symm
    | negSucc b =>
      have hy : (cechDeRhamComplex sX V).d (Int.negSucc b) y = 0 := rfl
      have hz : cechCupInt sX V (Int.ofNat a + 1) (Int.negSucc b) = 0 := rfl
      rw [hz]
      simp only [hy, map_zero, cechCupInt, LinearMap.zero_apply, smul_zero, add_zero]
  | negSucc a =>
    have hx : (cechDeRhamComplex sX V).d (Int.negSucc a) x = 0 := rfl
    simp only [hx, map_zero, LinearMap.zero_apply, cechCupInt, smul_zero, add_zero]

end IntegerCup

namespace KComplex

variable {K : Type u} [CommRing K]
variable {A B C : KComplex.{u, v} K}

/-- A bilinear graded pairing with the cohomological Leibniz rule. -/
structure GradedPairing (A B C : KComplex.{u, v} K) where
  cup : ∀ a b, A.obj a →ₗ[K] B.obj b →ₗ[K] C.obj (a + b)
  leibniz : ∀ a b x y, C.d (a + b) (cup a b x y) =
    C.objEq (by omega : (a + 1) + b = (a + b) + 1) (cup (a + 1) b (A.d a x) y) +
    (a.negOnePow : ℤ) •
      C.objEq (by omega : a + (b + 1) = (a + b) + 1) (cup a (b + 1) x (B.d b y))

/-- Degree transport preserves membership in coboundaries. -/
theorem objEq_mem_boundaries {a b : ℤ} (h : a = b) (z : C.obj a) :
    C.objEq h z ∈ C.boundaries b ↔ z ∈ C.boundaries a := by
  subst h
  rfl

namespace GradedPairing

variable (P : GradedPairing A B C)

/-- Pairing two cocycles gives a cocycle. -/
theorem closed (a b : ℤ) (x : A.obj a) (y : B.obj b)
    (hx : A.d a x = 0) (hy : B.d b y = 0) :
    C.d (a + b) (P.cup a b x y) = 0 := by
  rw [P.leibniz, hx, hy, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
    smul_zero, add_zero]

/-- A coboundary in the first factor pairs to a coboundary. -/
theorem boundary_left (a b : ℤ) (x : A.obj a) (y : B.obj b) (hy : B.d b y = 0) :
    P.cup (a + 1) b (A.d a x) y ∈ C.boundaries ((a + 1) + b) := by
  apply (objEq_mem_boundaries (C := C) (by omega : (a + 1) + b = (a + b) + 1) _).mp
  apply (C.mem_boundaries_succ_iff (a + b) _).mpr
  refine ⟨P.cup a b x y, ?_⟩
  rw [P.leibniz, hy, map_zero, map_zero, smul_zero, add_zero]

/-- A coboundary in the second factor pairs to a coboundary. -/
theorem boundary_right (a b : ℤ) (x : A.obj a) (y : B.obj b) (hx : A.d a x = 0) :
    P.cup a (b + 1) x (B.d b y) ∈ C.boundaries (a + (b + 1)) := by
  apply (objEq_mem_boundaries (C := C) (by omega : a + (b + 1) = (a + b) + 1) _).mp
  apply (C.mem_boundaries_succ_iff (a + b) _).mpr
  refine ⟨(a.negOnePow : ℤ) • P.cup a b x y, ?_⟩
  rw [map_zsmul, P.leibniz, hx, map_zero, LinearMap.zero_apply, map_zero, zero_add,
    smul_smul]
  have hs : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
    rfl
  rw [hs, one_smul]

/-- The pairing on cocycles, valued in cohomology. -/
def onCycles (a b : ℤ) : A.cycles a →ₗ[K] B.cycles b →ₗ[K] C.H (a + b) where
  toFun x :=
    { toFun := fun y ↦ C.mkH (a + b) (P.cup a b x.1 y.1) (P.closed a b x.1 y.1 x.2 y.2)
      map_add' := fun y z ↦ by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1
        exact Subtype.ext (map_add _ _ _)
      map_smul' := fun k y ↦ by
        change Submodule.Quotient.mk _ = k • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        exact Subtype.ext (map_smul _ _ _) }
  map_add' x z := by
    refine LinearMap.ext fun y ↦ ?_
    change Submodule.Quotient.mk (p := C.boundariesInCycles (a + b)) _ =
      Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext (LinearMap.congr_fun (map_add _ _ _) _)
  map_smul' k x := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.smul_apply, RingHom.id_apply]
    change Submodule.Quotient.mk (p := C.boundariesInCycles (a + b)) _ =
      k • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (LinearMap.congr_fun (map_smul _ _ _) _)

/-- The pairing on cycles kills boundaries in its first argument. -/
theorem onCycles_boundary_left (a b : ℤ) (x : A.cycles a)
    (hx : x ∈ A.boundariesInCycles a) (y : B.cycles b) :
    P.onCycles a b x y = 0 := by
  apply (C.mkH_eq_zero_iff _ _ _).mpr
  change x.1 ∈ A.boundaries a at hx
  have aux : ∀ (i : ℤ) (hi : i + 1 = a) (z : A.obj i),
      P.cup a b (A.dEq hi z) y.1 ∈ C.boundaries (a + b) := by
    intro i hi z
    cases hi
    exact P.boundary_left i b z y.1 y.2
  obtain ⟨z, hz⟩ := hx
  rw [← hz]
  exact aux _ _ z

/-- The pairing on cycles kills boundaries in its second argument. -/
theorem onCycles_boundary_right (a b : ℤ) (x : A.cycles a) (y : B.cycles b)
    (hy : y ∈ B.boundariesInCycles b) : P.onCycles a b x y = 0 := by
  apply (C.mkH_eq_zero_iff _ _ _).mpr
  change y.1 ∈ B.boundaries b at hy
  have aux : ∀ (i : ℤ) (hi : i + 1 = b) (z : B.obj i),
      P.cup a b x.1 (B.dEq hi z) ∈ C.boundaries (a + b) := by
    intro i hi z
    cases hi
    exact P.boundary_right a i x.1 z x.2
  obtain ⟨z, hz⟩ := hy
  rw [← hz]
  exact aux _ _ z

/-- Descent of a graded pairing to cohomology. -/
def mapH (a b : ℤ) : A.H a →ₗ[K] B.H b →ₗ[K] C.H (a + b) :=
  let f := (A.boundariesInCycles a).liftQ (P.onCycles a b)
    (fun x hx ↦ LinearMap.ext (fun y ↦ P.onCycles_boundary_left a b x hx y))
  ((B.boundariesInCycles b).liftQ f.flip (by
    intro y hy
    refine LinearMap.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H x => exact P.onCycles_boundary_right a b x y hy)).flip

/-- Evaluation of the descended pairing on actual cocycle representatives. -/
theorem mapH_mkH (a b : ℤ) (x : A.obj a) (y : B.obj b)
    (hx : A.d a x = 0) (hy : B.d b y = 0) :
    P.mapH a b (A.mkH a x hx) (B.mkH b y hy) =
      C.mkH (a + b) (P.cup a b x y) (P.closed a b x y hx hy) := rfl

/-- Transport in the left argument of a graded pairing. -/
theorem cup_objEq_left {a a' : ℤ} (h : a = a') (b : ℤ) (x : A.obj a) (y : B.obj b) :
    P.cup a' b (A.objEq h x) y =
      C.objEq (congrArg (· + b) h) (P.cup a b x y) := by
  subst h
  rfl

/-- Transport in the right argument of a graded pairing. -/
theorem cup_objEq_right (a : ℤ) {b b' : ℤ} (h : b = b') (x : A.obj a) (y : B.obj b) :
    P.cup a b' x (B.objEq h y) =
      C.objEq (congrArg (a + ·) h) (P.cup a b x y) := by
  subst h
  rfl

variable {B' : KComplex.{u, v} K}

/-- Restrict the right argument along a chain map. -/
def precompRight (f : KChainMap B' B) : GradedPairing A B' C where
  cup a b :=
    { toFun := fun x ↦ (P.cup a b x).comp (f.f b)
      map_add' := fun x y ↦ by ext z; exact LinearMap.congr_fun (map_add _ x y) _
      map_smul' := fun k x ↦ by ext z; exact LinearMap.congr_fun (map_smul _ k x) _ }
  leibniz a b x y := by
    change C.d (a + b) (P.cup a b x (f.f b y)) = _
    rw [P.leibniz, f.comm_apply]
    rfl

/-- A strictly compatible triple of chain maps induces compatible cohomology pairings. -/
theorem mapH_natural {A' C' : KComplex.{u, v} K} (Q : GradedPairing A' B' C')
    (f : KChainMap A A') (g : KChainMap B B') (h : KChainMap C C')
    (hcup : ∀ a b x y, h.f (a + b) (P.cup a b x y) =
      Q.cup a b (f.f a x) (g.f b y))
    (a b : ℤ) (x : A.H a) (y : B.H b) :
    h.mapH (a + b) (P.mapH a b x y) =
      Q.mapH a b (f.mapH a x) (g.mapH b y) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      exact Subtype.ext (hcup a b x.1 y.1)

end GradedPairing
/-- Compose degree transports. -/
theorem objEq_objEq_apply {a b c : ℤ} (h : a = b) (h' : b = c) (x : C.obj a) :
    C.objEq h' (C.objEq h x) = C.objEq (h.trans h') x := by
  subst h
  subst h'
  rfl

/-- Move a transported input through a differential with specified target degree. -/
theorem dEq_objEq_apply {a b c : ℤ} (h : a = b) (h' : b + 1 = c) (x : C.obj a) :
    C.dEq h' (C.objEq h x) = C.objEq (by omega : a + 1 = c) (C.d a x) := by
  subst h
  subst h'
  rfl

variable {E : KComplex.{u, v} K}

/-- The chain formula for the right action on a mapping fiber. -/
def fibCupRight (f : KChainMap A B)
    (PA : GradedPairing A E A) (PB : GradedPairing B E B) (a b : ℤ) :
    (fib f).obj a →ₗ[K] E.obj b →ₗ[K] (fib f).obj (a + b) where
  toFun x :=
    (PA.cup a b x.1).prod
      ((B.objEq (by omega : (a - 1) + b = a + b - 1)).toLinearMap.comp
        (PB.cup (a - 1) b x.2))
  map_add' x y := by
    ext z
    · exact LinearMap.congr_fun (map_add (PA.cup a b) x.1 y.1) z
    · change B.objEq _ (PB.cup (a - 1) b (x.2 + y.2) z) = _ + _
      rw [map_add, LinearMap.add_apply, map_add]
      rfl
  map_smul' k x := by
    ext z
    · exact LinearMap.congr_fun (map_smul (PA.cup a b) k x.1) z
    · change B.objEq _ (PB.cup (a - 1) b (k • x.2) z) = k • B.objEq _ _
      rw [map_smul, LinearMap.smul_apply, map_smul]

/-- The mapping-fiber cup has the same Leibniz sign as its ambient cup. -/
theorem fibCupRight_d (f : KChainMap A B)
    (PA : GradedPairing A E A) (PB : GradedPairing B E B)
    (hf : ∀ a b x y, f.f (a + b) (PA.cup a b x y) = PB.cup a b (f.f a x) y)
    (a b : ℤ) (x : (fib f).obj a) (y : E.obj b) :
    (fib f).d (a + b) (fibCupRight f PA PB a b x y) =
      (fib f).objEq (by omega : (a + 1) + b = (a + b) + 1)
        (fibCupRight f PA PB (a + 1) b ((fib f).d a x) y) +
      (a.negOnePow : ℤ) •
        (fib f).objEq (by omega : a + (b + 1) = (a + b) + 1)
          (fibCupRight f PA PB a (b + 1) x (E.d b y)) := by
  simp only [fib_objEq]
  apply Prod.ext
  · exact PA.leibniz a b x.1 y
  · change B.objEq _ (f.f (a + b) (PA.cup a b x.1 y) -
        B.dEq _ (B.objEq _ (PB.cup (a - 1) b x.2 y))) =
      B.objEq _ (B.objEq _ (PB.cup (a + 1 - 1) b
        (B.objEq _ (f.f a x.1 - B.dEq _ x.2)) y)) +
      (a.negOnePow : ℤ) • B.objEq _ (B.objEq _ (PB.cup (a - 1) (b + 1) x.2 (E.d b y)))
    rw [hf, dEq_objEq_apply, PB.leibniz]
    simp only [PB.cup_objEq_left, objEq_objEq_apply, map_add, map_sub, map_zsmul,
      LinearMap.sub_apply]
    rw [← B.objEq_d (sub_add_cancel a 1) x.2, PB.cup_objEq_left, objEq_objEq_apply]
    have hs : ((a - 1).negOnePow : ℤ) = -(a.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg]
    rw [hs, neg_smul]
    abel

/-- The graded right module pairing on the mapping fiber. -/
def fibRightPairing (f : KChainMap A B)
    (PA : GradedPairing A E A) (PB : GradedPairing B E B)
    (hf : ∀ a b x y, f.f (a + b) (PA.cup a b x y) = PB.cup a b (f.f a x) y) :
    GradedPairing (fib f) E (fib f) where
  cup := fibCupRight f PA PB
  leibniz := fibCupRight_d f PA PB hf

/-- The projection from a mapping fiber preserves its right module action. -/
theorem fibRightPairing_forget (f : KChainMap A B)
    (PA : GradedPairing A E A) (PB : GradedPairing B E B)
    (hf : ∀ a b x y, f.f (a + b) (PA.cup a b x y) = PB.cup a b (f.f a x) y)
    (a b : ℤ) (x : (fib f).H a) (y : E.H b) :
    (fibProj f).mapH (a + b) ((fibRightPairing f PA PB hf).mapH a b x y) =
      PA.mapH a b ((fibProj f).mapH a x) y := by
  have h := (fibRightPairing f PA PB hf).mapH_natural PA
    (fibProj f) (KChainMap.id E) (fibProj f) (fun _ _ _ _ ↦ rfl) a b x y
  rw [KChainMap.mapH_id, LinearMap.id_apply] at h
  exact h

/-- Chain maps commute with transport of the cochain degree. -/
theorem chainMap_objEq {A' : KComplex.{u, v} K} (g : KChainMap A A')
    {a b : ℤ} (h : a = b) (x : A.obj a) :
    g.f b (A.objEq h x) = A'.objEq h (g.f a x) := by
  subst h
  rfl

/-- Naturality of the right module action on mapping fibers. -/
theorem fibRightPairing_natural
    {A' B' E' : KComplex.{u, v} K} (f : KChainMap A B) (f' : KChainMap A' B')
    (PA : GradedPairing A E A) (PB : GradedPairing B E B)
    (QA : GradedPairing A' E' A') (QB : GradedPairing B' E' B')
    (hf : ∀ a b x y, f.f (a + b) (PA.cup a b x y) = PB.cup a b (f.f a x) y)
    (hf' : ∀ a b x y, f'.f (a + b) (QA.cup a b x y) = QB.cup a b (f'.f a x) y)
    (gA : KChainMap A A') (gB : KChainMap B B') (gE : KChainMap E E')
    (hsq : f'.comp gA = gB.comp f)
    (hA : ∀ a b x y, gA.f (a + b) (PA.cup a b x y) =
      QA.cup a b (gA.f a x) (gE.f b y))
    (hB : ∀ a b x y, gB.f (a + b) (PB.cup a b x y) =
      QB.cup a b (gB.f a x) (gE.f b y))
    (a b : ℤ) (x : (fib f).H a) (y : E.H b) :
    (fibMap gA gB hsq).mapH (a + b) ((fibRightPairing f PA PB hf).mapH a b x y) =
      (fibRightPairing f' QA QB hf').mapH a b
        ((fibMap gA gB hsq).mapH a x) (gE.mapH b y) := by
  apply (fibRightPairing f PA PB hf).mapH_natural
  intro i k z w
  apply Prod.ext
  · exact hA i k z.1 w
  · change gB.f (i + k - 1) (B.objEq _ (PB.cup (i - 1) k z.2 w)) =
      B'.objEq _ (QB.cup (i - 1) k (gB.f (i - 1) z.2) (gE.f k w))
    rw [chainMap_objEq, hB]

end KComplex

section SupportedCup

variable {K : Type u} [CommRing K]
variable {X W : Scheme.{u}}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
variable {j : W ⟶ X} (hj : j ≫ sX = sW)
variable (V : FinAffineCover X) (VW : FinAffineCover W)
variable (rho : Fin VW.m → Fin V.m) (hrho : ∀ i, VW.open_ i ≤ j ⁻¹ᵁ V.open_ (rho i))

/-- The actual Čech multiplication as an integer-graded pairing. -/
def cechGradedPairing (sX : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X) :
    KComplex.GradedPairing (cechDeRhamComplex sX V)
      (cechDeRhamComplex sX V) (cechDeRhamComplex sX V) where
  cup := cechCupInt sX V
  leibniz := cechCupInt_d sX V

/-- The integer extension of cup multiplication is natural under pullback. -/
theorem cechCupInt_pullback (a b : ℤ)
    (x : (cechDeRhamComplex sX V).obj a) (y : (cechDeRhamComplex sX V).obj b) :
    (pullbackChainMap hj VW V rho hrho).f (a + b) (cechCupInt sX V a b x y) =
      cechCupInt sW VW a b
        ((pullbackChainMap hj VW V rho hrho).f a x)
        ((pullbackChainMap hj VW V rho hrho).f b y) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact cechCup_pullback sW hj VW V rho hrho a b x y
    | negSucc b => simp only [cechCupInt, LinearMap.zero_apply, map_zero]
  | negSucc a => simp only [cechCupInt, LinearMap.zero_apply, map_zero]

/-- The supported cup pairing on a compatible pair of affine covers. -/
def supportCupPairing :
    KComplex.GradedPairing (supportComplex hj V VW rho hrho)
      (cechDeRhamComplex sX V) (supportComplex hj V VW rho hrho) :=
  KComplex.fibRightPairing (pullbackChainMap hj VW V rho hrho)
    (cechGradedPairing sX V)
    ((cechGradedPairing sW VW).precompRight (pullbackChainMap hj VW V rho hrho))
    (cechCupInt_pullback hj V VW rho hrho)

/-- Forgetting support on cover cohomology preserves the cup product. -/
theorem supportCupPairing_forget (a b : ℤ)
    (x : (supportComplex hj V VW rho hrho).H a) (y : (cechDeRhamComplex sX V).H b) :
    (KComplex.fibProj (pullbackChainMap hj VW V rho hrho)).mapH (a + b)
      ((supportCupPairing hj V VW rho hrho).mapH a b x y) =
        (cechGradedPairing sX V).mapH a b
          ((KComplex.fibProj (pullbackChainMap hj VW V rho hrho)).mapH a x) y := by
  exact KComplex.fibRightPairing_forget (pullbackChainMap hj VW V rho hrho)
    (cechGradedPairing sX V)
    ((cechGradedPairing sW VW).precompRight (pullbackChainMap hj VW V rho hrho))
    (cechCupInt_pullback hj V VW rho hrho) a b x y

/-- The descended integer cup agrees with the frozen cup on nonnegative degrees. -/
theorem cechGradedPairing_mapH_nat (a b : ℕ)
    (x : (cechDeRhamComplex sX V).H (Int.ofNat a))
    (y : (cechDeRhamComplex sX V).H (Int.ofNat b)) :
    (cechGradedPairing sX V).mapH (Int.ofNat a) (Int.ofNat b) x y =
      cechCupH sX V a b x y := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      exact ((cechGradedPairing sX V).mapH_mkH (Int.ofNat a) (Int.ofNat b)
        x.1 y.1 x.2 y.2).trans (cechCupH_mkH sX V a b x.1 x.2 y.1 y.2).symm

/-- The local cochain formula, with the positive connecting convention. -/
theorem supportCupPairing_zero_fst (a b : ℤ)
    (theta : (cechDeRhamComplex sW VW).obj (a - 1))
    (z : (cechDeRhamComplex sX V).obj b) :
    (supportCupPairing hj V VW rho hrho).cup a b (0, theta) z =
      (0, (cechDeRhamComplex sW VW).objEq (by omega : (a - 1) + b = a + b - 1)
        (cechCupInt sW VW (a - 1) b theta
          ((pullbackChainMap hj VW V rho hrho).f b z))) := by
  apply Prod.ext
  · exact LinearMap.congr_fun (map_zero (cechCupInt sX V a b)) z
  · rfl

/-- Cupping a positive supported connecting representative gives the expected
logarithmic representative. This applies in particular to the normalized local class. -/
theorem supportCupPairing_local_formula (a b : ℤ)
    (theta : (cechDeRhamComplex sW VW).obj (a - 1))
    (z : (cechDeRhamComplex sX V).obj b)
    (htheta : (supportComplex hj V VW rho hrho).d a (0, theta) = 0)
    (hz : (cechDeRhamComplex sX V).d b z = 0) :
    ∃ hc : (supportComplex hj V VW rho hrho).d (a + b)
        (0, (cechDeRhamComplex sW VW).objEq (by omega : (a - 1) + b = a + b - 1)
          (cechCupInt sW VW (a - 1) b theta
            ((pullbackChainMap hj VW V rho hrho).f b z))) = 0,
      (supportCupPairing hj V VW rho hrho).mapH a b
        ((supportComplex hj V VW rho hrho).mkH a (0, theta) htheta)
        ((cechDeRhamComplex sX V).mkH b z hz) =
      (supportComplex hj V VW rho hrho).mkH (a + b)
        (0, (cechDeRhamComplex sW VW).objEq (by omega : (a - 1) + b = a + b - 1)
          (cechCupInt sW VW (a - 1) b theta
            ((pullbackChainMap hj VW V rho hrho).f b z))) hc := by
  have hc := (supportCupPairing hj V VW rho hrho).closed a b (0, theta) z htheta hz
  rw [supportCupPairing_zero_fst] at hc
  refine ⟨hc, ?_⟩
  refine ((supportCupPairing hj V VW rho hrho).mapH_mkH a b (0, theta) z htheta hz).trans ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  exact Subtype.ext (supportCupPairing_zero_fst hj V VW rho hrho a b theta z)

variable [X.IsSeparated] [W.IsSeparated]

/-- Right cup product of a supported class and an ambient class transported from any
compatible pair of finite affine covers. -/
def H_dR_support_cup_right_of_covers (hX : Nonempty (FinAffineCover X))
    (hW : Nonempty (FinAffineCover W)) (a b : ℕ) :
    H_dR_support hj hX hW (Int.ofNat a) →ₗ[K] H_dR sX hX (Int.ofNat b) →ₗ[K]
      H_dR_support hj hX hW (Int.ofNat (a + b)) :=
  (((supportCupPairing hj V VW rho hrho).mapH (Int.ofNat a) (Int.ofNat b)).compl₁₂
    (H_dR_support_equiv hj hX hW V VW rho hrho (Int.ofNat a)).symm.toLinearMap
    (H_dR_equiv sX hX V (Int.ofNat b)).symm.toLinearMap).compr₂
    ((H_dR_support_equiv hj hX hW V VW rho hrho (Int.ofNat (a + b))).toLinearMap.comp
      ((supportComplex hj V VW rho hrho).H_equiv
        (rfl : Int.ofNat a + Int.ofNat b = Int.ofNat (a + b))).toLinearMap)

/-- Forgetting support recovers the ambient cup product on any compatible pair of covers. -/
theorem H_dR_support_to_H_dR_cup_right_of_covers (hX : Nonempty (FinAffineCover X))
    (hW : Nonempty (FinAffineCover W)) (a b : ℕ)
    (x : H_dR_support hj hX hW (Int.ofNat a)) (y : H_dR sX hX (Int.ofNat b)) :
    H_dR_support_to_H_dR hj hX hW (Int.ofNat (a + b))
        (H_dR_support_cup_right_of_covers hj V VW rho hrho hX hW a b x y) =
      H_dR_cup sX hX a b (H_dR_support_to_H_dR hj hX hW (Int.ofNat a) x) y := by
  let x' := (H_dR_support_equiv hj hX hW V VW rho hrho (Int.ofNat a)).symm x
  let y' := (H_dR_equiv sX hX V (Int.ofNat b)).symm y
  have hfg := supportCupPairing_forget hj V VW rho hrho (Int.ofNat a) (Int.ofNat b) x' y'
  have hnat := cechGradedPairing_mapH_nat V a b
    ((KComplex.fibProj (pullbackChainMap hj VW V rho hrho)).mapH (Int.ofNat a) x') y'
  have hx : H_dR_support_to_H_dR hj hX hW (Int.ofNat a) x =
      H_dR_equiv sX hX V (Int.ofNat a)
        ((KComplex.fibProj (pullbackChainMap hj VW V rho hrho)).mapH (Int.ofNat a) x') := by
    rw [← H_dR_support_to_H_dR_equiv, LinearEquiv.apply_symm_apply]
  have hy : y = H_dR_equiv sX hX V (Int.ofNat b) y' :=
    ((H_dR_equiv sX hX V (Int.ofNat b)).apply_symm_apply y).symm
  change H_dR_support_to_H_dR hj hX hW (Int.ofNat (a + b))
      (H_dR_support_equiv hj hX hW V VW rho hrho (Int.ofNat (a + b))
        ((supportCupPairing hj V VW rho hrho).mapH (Int.ofNat a) (Int.ofNat b) x' y')) = _
  rw [H_dR_support_to_H_dR_equiv]
  refine (congrArg (H_dR_equiv sX hX V (Int.ofNat (a + b))) (hfg.trans hnat)).trans ?_
  rw [hx, hy, H_dR_cup_eq_cechCupH sX hX V a b,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Right cup product of a supported class and an ambient class, constructed on the
canonical support mapping fiber with (x,y) cup z = (x cup z,y cup j*z). -/
def H_dR_support_cup_right (hX : Nonempty (FinAffineCover X))
    (hW : Nonempty (FinAffineCover W)) (a b : ℕ) :
    H_dR_support hj hX hW (Int.ofNat a) →ₗ[K] H_dR sX hX (Int.ofNat b) →ₗ[K]
      H_dR_support hj hX hW (Int.ofNat (a + b)) :=
  let V := Classical.choice hX
  let e := FinAffineCover.exists_refining_preimage hW j V
  H_dR_support_cup_right_of_covers hj V e.choose e.choose_spec.choose
    e.choose_spec.choose_spec hX hW a b

/-- Forgetting support recovers the ambient cup product exactly. -/
theorem H_dR_support_to_H_dR_cup_right (hX : Nonempty (FinAffineCover X))
    (hW : Nonempty (FinAffineCover W)) (a b : ℕ)
    (x : H_dR_support hj hX hW (Int.ofNat a)) (y : H_dR sX hX (Int.ofNat b)) :
    H_dR_support_to_H_dR hj hX hW (Int.ofNat (a + b))
        (H_dR_support_cup_right hj hX hW a b x y) =
      H_dR_cup sX hX a b (H_dR_support_to_H_dR hj hX hW (Int.ofNat a) x) y :=
  H_dR_support_to_H_dR_cup_right_of_covers hj (Classical.choice hX) _ _ _ hX hW a b x y

end SupportedCup

section CupMatrixInvariance

variable {K : Type u} [Field K] [CharZero K]
variable {X W : Scheme.{u}} [X.IsSeparated] [W.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
variable {j : W ⟶ X} [IsOpenImmersion j]

/-- Invertible changes of regular-immersion generators preserve the supported cup class. -/
theorem localRegularImmersionClass_cup_eq_of_matrix
    (hj : j ≫ sX = sW) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec sX ⊤)) (hM : IsUnit M.det)
    (ht' : basicOpenSup sX (M.mulVec t) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ)))
    (b : ℕ) (beta : H_dR sX hX (Int.ofNat b)) :
    H_dR_support_cup_right hj hX hW (2 * (q + 2)) b
        (localRegularImmersionClassOn hj hTop (M.mulVec t) ht' hX hW) beta =
      H_dR_support_cup_right hj hX hW (2 * (q + 2)) b
        (localRegularImmersionClassOn hj hTop t ht hX hW) beta :=
  congrArg (fun gamma ↦ H_dR_support_cup_right hj hX hW (2 * (q + 2)) b gamma beta)
    (localRegularImmersionClass_eq_of_matrix hj hTop t ht M hM ht' hX hW hp)

end CupMatrixInvariance

section LaurentNormalization

/-- An iterated Laurent coefficient algebra. The ordered variables are adjoined
from the innermost coefficient ring outwards. -/
def iteratedLaurentRing (R : RingCat.{u}) : ℕ → RingCat.{u}
  | 0 => R
  | c + 1 => RingCat.of (LaurentSeries (iteratedLaurentRing R c))

/-- The ordered iterated coefficient of exponent minus one in every normal variable. -/
def iteratedLaurentResidue (R : RingCat.{u}) :
    (c : ℕ) → iteratedLaurentRing R c → R
  | 0, eta => eta
  | c + 1, eta => iteratedLaurentResidue R c
      ((eta : LaurentSeries (iteratedLaurentRing R c)).coeff (-1))

/-- The simultaneous constant coefficient. On a regular power-series expansion
this is restriction to the zero section. -/
def iteratedLaurentConstant (R : RingCat.{u}) :
    (c : ℕ) → iteratedLaurentRing R c → R
  | 0, eta => eta
  | c + 1, eta => iteratedLaurentConstant R c
      ((eta : LaurentSeries (iteratedLaurentRing R c)).coeff 0)

/-- Embed the base coefficient algebra as constant series in every normal variable. -/
def iteratedLaurentConst (R : RingCat.{u}) : (c : ℕ) → R →+* iteratedLaurentRing R c
  | 0 => RingHom.id R
  | c + 1 =>
    (HahnSeries.C (Γ := ℤ) (R := iteratedLaurentRing R c)).comp (iteratedLaurentConst R c)

/-- Coefficient of the ordered normal-volume form in the ordered logarithmic form. -/
def iteratedDlogCoefficient (R : RingCat.{u}) : (c : ℕ) → iteratedLaurentRing R c
  | 0 => 1
  | c + 1 => (HahnSeries.single (-1 : ℤ) (iteratedDlogCoefficient R c) :
      LaurentSeries (iteratedLaurentRing R c))

/-- The exact coefficient normalization of an iterated logarithmic residue.
The coefficient algebra may be noncommutative, in particular an exterior algebra.
Identifying a geometric differential form with this coordinate expansion is a
separate comparison; this theorem establishes the coefficient identity itself. -/
theorem iteratedLaurent_dlog_residue (R : RingCat.{u}) (c : ℕ)
    (eta : iteratedLaurentRing R c) :
    iteratedLaurentResidue R c (iteratedDlogCoefficient R c * eta) =
      iteratedLaurentConstant R c eta := by
  induction c with
  | zero => exact one_mul eta
  | succ c ih =>
    let eta' : LaurentSeries (iteratedLaurentRing R c) := eta
    change iteratedLaurentResidue R c
      ((HahnSeries.single (-1 : ℤ) (iteratedDlogCoefficient R c) * eta').coeff (-1)) = _
    rw [HahnSeries.coeff_single_mul, sub_self]
    exact ih (eta'.coeff 0)

/-- The simultaneous constant coefficient of a constant iterated Laurent series is itself. -/
theorem iteratedLaurentConstant_const (R : RingCat.{u}) (c : ℕ) (x : R) :
    iteratedLaurentConstant R c (iteratedLaurentConst R c x) = x := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change iteratedLaurentConstant R c
      ((HahnSeries.C (Γ := ℤ) (iteratedLaurentConst R c x)).coeff 0) = x
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]
    exact ih

/-- Right multiplication by a constant coefficient commutes with taking the simultaneous
constant term. -/
theorem iteratedLaurentConstant_mul_const (R : RingCat.{u}) (c : ℕ)
    (eta : iteratedLaurentRing R c) (x : R) :
    iteratedLaurentConstant R c (eta * iteratedLaurentConst R c x) =
      iteratedLaurentConstant R c eta * x := by
  induction c with
  | zero => rfl
  | succ c ih =>
    let eta' : LaurentSeries (iteratedLaurentRing R c) := eta
    change iteratedLaurentConstant R c
      ((eta' * HahnSeries.C (Γ := ℤ) (iteratedLaurentConst R c x)).coeff 0) = _
    rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]
    exact ih (eta'.coeff 0)

/-- Exact logarithmic residue normalization on a constant coefficient. -/
theorem iteratedLaurent_dlog_residue_const (R : RingCat.{u}) (c : ℕ) (x : R) :
    iteratedLaurentResidue R c (iteratedDlogCoefficient R c * iteratedLaurentConst R c x) = x := by
  rw [iteratedLaurent_dlog_residue, iteratedLaurentConstant_const]

/-- Exact logarithmic residue normalization for a right cup with a constant coefficient. -/
theorem iteratedLaurent_dlog_residue_mul_const (R : RingCat.{u}) (c : ℕ)
    (eta : iteratedLaurentRing R c) (x : R) :
    iteratedLaurentResidue R c
        (iteratedDlogCoefficient R c * (eta * iteratedLaurentConst R c x)) =
      iteratedLaurentConstant R c eta * x := by
  rw [iteratedLaurent_dlog_residue, iteratedLaurentConstant_mul_const]

/-- Differential-form compatibility for iterated logarithmic residue: when the coefficient
algebra is the exterior algebra of Kähler differentials `ExteriorAlgebra A Ω[A/K]`, the iterated
residue of `dlog(t_0) ∧ ... ∧ dlog(t_{c-1}) ∧ eta` extracts the constant-term differential form. -/
theorem iteratedLaurent_dlog_deRham_residue {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (c p : ℕ) (omega : deRhamModule K A p)
    (eta : iteratedLaurentRing (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c)
    (hconst : iteratedLaurentConstant
      (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c eta = omega.1) :
    iteratedLaurentResidue (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c
        (iteratedDlogCoefficient (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c *
          eta) =
      omega.1 := by
  rw [iteratedLaurent_dlog_residue, hconst]

/-- Exterior-wedge compatibility for `dlog` cup: cupping the iterated logarithmic volume form
with `eta` and a constant differential form `omega₂` yields the exterior wedge `omega₁ ∧ omega₂`
as its iterated Laurent residue. -/
theorem iteratedLaurent_dlog_deRhamWedge_residue {K A : Type u} [CommRing K] [CommRing A]
    [Algebra K A] (c p q : ℕ)
    (omega₁ : deRhamModule K A p) (omega₂ : deRhamModule K A q)
    (eta : iteratedLaurentRing (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c)
    (hconst : iteratedLaurentConstant
      (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c eta = omega₁.1) :
    iteratedLaurentResidue (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c
        (iteratedDlogCoefficient (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c *
          (eta * iteratedLaurentConst
            (RingCat.of (ExteriorAlgebra A (KaehlerDifferential K A))) c omega₂.1)) =
      (deRhamWedge K A p q omega₁ omega₂).1 := by
  rw [iteratedLaurent_dlog_residue_mul_const, hconst]
  rfl

end LaurentNormalization

section TraceBinding

variable {K : Type u} [Field K]
variable {P X M W : Scheme.{u}}
variable [P.IsSeparated] [X.IsSeparated] [M.IsSeparated] [W.IsSeparated]
variable {sP : P ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}

/-- The Künneth fiber pushforward of the cup product of a supported class's ambient image
with a pulled-back class factors through the supported right cup product `H_dR_support_cup_right`. -/
theorem kunnethPushforward_support_cup_pullback_eq
    (D : KProdData sP sX sM)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M)) (hW : Nonempty (FinAffineCover W))
    {j : W ⟶ M} (hj : j ≫ sM = sW)
    (a p q₂ d : ℕ) (hdeg : a + q₂ = p + d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gammaSupp : H_dR_support hj hM hW (Int.ofNat a))
    (alpha : H_dR sX hX (Int.ofNat q₂)) :
    kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_cup sM hM a q₂
            (H_dR_support_to_H_dR hj hM hW (Int.ofNat a) gammaSupp)
            (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) =
      kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_support_to_H_dR hj hM hW (Int.ofNat (a + q₂))
            (H_dR_support_cup_right hj hM hW a q₂ gammaSupp
              (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha)))) := by
  rw [H_dR_support_to_H_dR_cup_right]

/-- Compatibility data binding the Künneth fiber pushforward `π_{1,*}` of a supported
fundamental class `[C]_supp ⌣ π₂^* α` to a supported residue-trace functional and its
evaluated trace class `omegaClass ∈ H^p_dR(P)`. -/
structure TraceResidueCompatibility
    (D : KProdData sP sX sM)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M)) (hW : Nonempty (FinAffineCover W))
    {j : W ⟶ M} (hj : j ≫ sM = sW)
    (c p q₂ d : ℕ) (hdeg : 2 * c + q₂ = p + d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gammaSupp : H_dR_support hj hM hW (Int.ofNat (2 * c)))
    (alpha : H_dR sX hX (Int.ofNat q₂))
    (omegaClass : H_dR sP hP (Int.ofNat p)) where
  supportedTrace :
    H_dR_support hj hM hW (Int.ofNat (2 * c + q₂)) →ₗ[K] H_dR sP hP (Int.ofNat p)
  compat_pushforward :
    ∀ z : H_dR_support hj hM hW (Int.ofNat (2 * c + q₂)),
      kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_support_to_H_dR hj hM hW (Int.ofNat (2 * c + q₂)) z)) =
        supportedTrace z
  eval_cup :
    supportedTrace
      (H_dR_support_cup_right hj hM hW (2 * c) q₂ gammaSupp
        (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha)) = omegaClass

/-- **Global Normalized Fundamental-Class / Trace Binding Theorem `(BT)`:**
Under `TraceResidueCompatibility`, the Künneth pushforward of the ambient fundamental class
`Γ = H_dR_support_to_H_dR Γ_supp` cupped with `π₂^* α` equals `omegaClass`. -/
theorem kunnethPushforward_fundamentalClass_cup_pullback
    (D : KProdData sP sX sM)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M)) (hW : Nonempty (FinAffineCover W))
    {j : W ⟶ M} (hj : j ≫ sM = sW)
    (c p q₂ d : ℕ) (hdeg : 2 * c + q₂ = p + d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gammaSupp : H_dR_support hj hM hW (Int.ofNat (2 * c)))
    (alpha : H_dR sX hX (Int.ofNat q₂))
    (omegaClass : H_dR sP hP (Int.ofNat p))
    (B : TraceResidueCompatibility D hP hX hM hW hj c p q₂ d hdeg tauX gammaSupp alpha
      omegaClass) :
    kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_cup sM hM (2 * c) q₂
            (H_dR_support_to_H_dR hj hM hW (Int.ofNat (2 * c)) gammaSupp)
            (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) =
      omegaClass := by
  rw [kunnethPushforward_support_cup_pullback_eq D hP hX hM hW hj (2 * c) p q₂ d hdeg,
    B.compat_pushforward, B.eval_cup]

/-- Concrete constructor for `TraceResidueCompatibility` descending from local chart
evaluations on a finite affine cover glued via `RegularImmersionTransitionData`. -/
def TraceResidueCompatibility.of_gluedTransitionMatrices [CharZero K]
    (D : KProdData sP sX sM)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M))
    (V : FinAffineCover M) (W : M.Opens) (CW : FinAffineCover W.toScheme)
    (hW : Nonempty (FinAffineCover W.toScheme))
    {q : ℕ}
    (hbase : ∀ b : AffineIntersectionIndex.{u} V.m, ∀ d', d' < 2 * (q + 2 : ℤ) →
      Subsingleton ((finiteAffineSupportInclusion V W CW).Support sM (LowerSet.Iic b) d'))
    (T : RegularImmersionTransitionData sM V W CW q)
    (p q₂ d : ℕ) (hdeg : 2 * (q + 2) + q₂ = p + d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (alpha : H_dR sX hX (Int.ofNat q₂))
    (omegaClass : H_dR sP hP (Int.ofNat p))
    (supportedTrace :
      H_dR_support (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2) + q₂)) →ₗ[K]
        H_dR sP hP (Int.ofNat p))
    (hcompat : ∀ z : H_dR_support (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2) + q₂)),
      kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_support_to_H_dR (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2) + q₂)) z)) =
        supportedTrace z)
    (chartEval :
      (∀ i : Fin V.m, (finiteAffineSupportInclusion V W CW).Support sM
        (affineChartLabel V i) (2 * (q + 2 : ℤ))) → H_dR sP hP (Int.ofNat p))
    (hfactor : ∀ z : H_dR_support (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2))),
      supportedTrace
        (H_dR_support_cup_right (j := W.ι) (sX := sM) rfl hM hW (2 * (q + 2)) q₂ z
          (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha)) =
        chartEval (fun i ↦ finiteAffineSupportRestrict V W CW sM hM hW (2 * (q + 2 : ℤ)) i z))
    (hlocal : chartEval T.localClass = omegaClass) :
    TraceResidueCompatibility D hP hX hM hW (j := W.ι) rfl (q + 2) p q₂ d hdeg tauX
      (gluedFundamentalClass_of_transitionMatrices sM V W CW hM hW hbase T)
      alpha omegaClass where
  supportedTrace := supportedTrace
  compat_pushforward := hcompat
  eval_cup := by
    rw [hfactor]
    have hres :
        (fun i ↦ finiteAffineSupportRestrict V W CW sM hM hW (2 * (q + 2 : ℤ)) i
          (gluedFundamentalClass_of_transitionMatrices sM V W CW hM hW hbase T)) =
        T.localClass :=
      funext fun i ↦ gluedFundamentalClass_of_transitionMatrices_restrict sM V W CW hM hW hbase T i
    rw [hres, hlocal]

/-- Trace binding `(BT)` specialized directly to a fundamental class glued from
`RegularImmersionTransitionData`. -/
theorem kunnethPushforward_gluedFundamentalClass_cup_pullback [CharZero K]
    (D : KProdData sP sX sM)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M))
    (V : FinAffineCover M) (W : M.Opens) (CW : FinAffineCover W.toScheme)
    (hW : Nonempty (FinAffineCover W.toScheme))
    {q : ℕ}
    (hbase : ∀ b : AffineIntersectionIndex.{u} V.m, ∀ d', d' < 2 * (q + 2 : ℤ) →
      Subsingleton ((finiteAffineSupportInclusion V W CW).Support sM (LowerSet.Iic b) d'))
    (T : RegularImmersionTransitionData sM V W CW q)
    (p q₂ d : ℕ) (hdeg : 2 * (q + 2) + q₂ = p + d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (alpha : H_dR sX hX (Int.ofNat q₂))
    (omegaClass : H_dR sP hP (Int.ofNat p))
    (supportedTrace :
      H_dR_support (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2) + q₂)) →ₗ[K]
        H_dR sP hP (Int.ofNat p))
    (hcompat : ∀ z : H_dR_support (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2) + q₂)),
      kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_support_to_H_dR (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2) + q₂)) z)) =
        supportedTrace z)
    (chartEval :
      (∀ i : Fin V.m, (finiteAffineSupportInclusion V W CW).Support sM
        (affineChartLabel V i) (2 * (q + 2 : ℤ))) → H_dR sP hP (Int.ofNat p))
    (hfactor : ∀ z : H_dR_support (j := W.ι) (sX := sM) rfl hM hW (Int.ofNat (2 * (q + 2))),
      supportedTrace
        (H_dR_support_cup_right (j := W.ι) (sX := sM) rfl hM hW (2 * (q + 2)) q₂ z
          (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha)) =
        chartEval (fun i ↦ finiteAffineSupportRestrict V W CW sM hM hW (2 * (q + 2 : ℤ)) i z))
    (hlocal : chartEval T.localClass = omegaClass) :
    kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_cup sM hM (2 * (q + 2)) q₂
            (gluedFundamentalClass_of_transitionMatrices_to_H_dR sM V W CW hM hW hbase T)
            (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) =
      omegaClass :=
  kunnethPushforward_fundamentalClass_cup_pullback D hP hX hM hW rfl (q + 2) p q₂ d hdeg tauX
    (gluedFundamentalClass_of_transitionMatrices sM V W CW hM hW hbase T) alpha omegaClass
    (TraceResidueCompatibility.of_gluedTransitionMatrices D hP hX hM V W CW hW hbase T p q₂ d hdeg
      tauX alpha omegaClass supportedTrace hcompat chartEval hfactor hlocal)

omit [P.IsSeparated] in
/-- Local chart generator-matrix invariance for any supported trace functional applied to a
normalized local regular-immersion class cupped with `π₂^* α`. -/
theorem supportedTrace_localRegularImmersionClass_cup_eq_of_matrix [CharZero K]
    (D : KProdData sP sX sM)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M)) (hW : Nonempty (FinAffineCover W))
    {j : W ⟶ M} [IsOpenImmersion j] (hj : j ≫ sM = sW)
    (hTop : IsAffineOpen (⊤ : M.Opens))
    {q : ℕ} (t : Fin (q + 2) → Sec sM ⊤) (ht : basicOpenSup sM t = j.opensRange)
    (Mat : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec sM ⊤)) (hMat : IsUnit Mat.det)
    (ht' : basicOpenSup sM (Mat.mulVec t) = j.opensRange)
    (hp : RegularImmersionOpenPurity sM j.opensRange (2 * (q + 2 : ℤ)))
    (p q₂ : ℕ) (alpha : H_dR sX hX (Int.ofNat q₂))
    (supportedTrace :
      H_dR_support hj hM hW (Int.ofNat (2 * (q + 2) + q₂)) →ₗ[K] H_dR sP hP (Int.ofNat p)) :
    supportedTrace
        (H_dR_support_cup_right hj hM hW (2 * (q + 2)) q₂
          (localRegularImmersionClassOn hj hTop (Mat.mulVec t) ht' hM hW)
          (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha)) =
      supportedTrace
        (H_dR_support_cup_right hj hM hW (2 * (q + 2)) q₂
          (localRegularImmersionClassOn hj hTop t ht hM hW)
          (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha)) :=
  congrArg supportedTrace
    (localRegularImmersionClass_cup_eq_of_matrix hj hTop t ht Mat hMat ht' hM hW hp q₂
      (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))

/-- Concrete constructor for `TraceResidueCompatibility` from a two-open curve residue
`CurveTrace.TwoOpenResidue`, a Čech cocycle lift `TwoOpenLift`, and a horizontal-form comparison. -/
def TraceResidueCompatibility.of_twoOpenResidue
    {L : Type u} [Field L] [Algebra K L]
    {C : Scheme.{u}} [C.IsSeparated] (sC : C ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : C.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (VC : FinAffineCover C)
    (D : KProdData sP sX sM)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M)) (hW : Nonempty (FinAffineCover W))
    {j : W ⟶ M} (hj : j ≫ sM = sW)
    (c p q₂ d : ℕ) (hdeg : 2 * c + q₂ = p + d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gammaSupp : H_dR_support hj hM hW (Int.ofNat (2 * c)))
    (alpha : H_dR sX hX (Int.ofNat q₂))
    (omegaClass : H_dR sP hP (Int.ofNat p))
    (R : TwoOpenResidue sC U₀ Uinf (p + 1) (deRhamModule K L p))
    (embedP : deRhamModule K L p →ₗ[K] H_dR sP hP (Int.ofNat p))
    (resToCech : H_dR_support hj hM hW (Int.ofNat (2 * c + q₂)) →ₗ[K] H_cech sC VC (p + 1) 1)
    (hcompat : ∀ z : H_dR_support hj hM hW (Int.ofNat (2 * c + q₂)),
      kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat hdeg)
          (H_dR_support_to_H_dR hj hM hW (Int.ofNat (2 * c + q₂)) z)) =
        embedP (curveTrace sC hU₀ hUinf VC p R (resToCech z)))
    (cocycle : cechObj sC VC.open_ (p + 1) 1)
    (hcocycle : cechDiff sC VC.open_ (p + 1) 1 cocycle = 0)
    (hrepr : resToCech
      (H_dR_support_cup_right hj hM hW (2 * c) q₂ gammaSupp
        (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha)) =
      (cechFormComplex sC VC (p + 1)).mkH 1 cocycle hcocycle)
    (lift : TwoOpenLift sC U₀ Uinf VC.open_ (p + 1) cocycle)
    (heval : embedP (R.residue lift.θ₀inf) = omegaClass) :
    TraceResidueCompatibility D hP hX hM hW hj c p q₂ d hdeg tauX gammaSupp alpha
      omegaClass where
  supportedTrace := embedP.comp ((curveTrace sC hU₀ hUinf VC p R).comp resToCech)
  compat_pushforward := hcompat
  eval_cup := by
    simp only [LinearMap.comp_apply, hrepr]
    rw [curveTrace, R.mapH_mkH hU₀ hUinf VC cocycle hcocycle lift, heval]

end TraceBinding

section SupportedBindingExtraction

variable {K : Type u} [Field K]
variable {P X M U MU W : Scheme.{u}}
variable [P.IsSeparated] [X.IsSeparated] [M.IsSeparated] [U.IsSeparated] [MU.IsSeparated]
variable [W.IsSeparated]
variable {sP : P ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {sM : M ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sMU : MU ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}

/-- Casting the left factor of `H_dR_cup` commutes with casting the cup degree. -/
theorem H_dR_cup_cast_left (hM : Nonempty (FinAffineCover M))
    {a a' b : ℕ} (ha : a = a')
    (x : H_dR sM hM (Int.ofNat a)) (y : H_dR sM hM (Int.ofNat b)) :
    H_dR_cup sM hM a' b (H_dR_cast sM hM (congrArg Int.ofNat ha) x) y =
      H_dR_cast sM hM (congrArg Int.ofNat (congrArg (· + b) ha)) (H_dR_cup sM hM a b x y) := by
  subst ha
  rfl

/-- Pulling back the ambient image of a supported class along any morphism factoring through
the open complement `j : W ⟶ M` gives zero. -/
theorem H_dR_pullback_support_to_H_dR_of_factor
    {f : MU ⟶ M} (hf : f ≫ sM = sMU)
    {j : W ⟶ M} (hj : j ≫ sM = sW)
    {g : MU ⟶ W} (hgf : g ≫ j = f)
    (hM : Nonempty (FinAffineCover M)) (hW : Nonempty (FinAffineCover W))
    (hMU : Nonempty (FinAffineCover MU)) (n : ℤ)
    (z : H_dR_support hj hM hW n) :
    H_dR_pullback hf hMU hM n (H_dR_support_to_H_dR hj hM hW n z) = 0 := by
  have hg : g ≫ sW = sMU := by rw [← hj, ← Category.assoc, hgf, hf]
  have aux : ∀ (f' : MU ⟶ M) (hf' : f' = g ≫ j) (hfs : f' ≫ sM = sMU),
      H_dR_pullback hfs hMU hM n (H_dR_support_to_H_dR hj hM hW n z) = 0 := by
    intro f' hf' hfs
    subst hf'
    rw [H_dR_pullback_comp hg hj hMU hW hM n, LinearMap.comp_apply,
      H_dR_pullback_support_to_H_dR, map_zero]
  exact aux f hgf.symm hf

/-- End-to-end supported extraction combining `(BT)` (`TraceResidueCompatibility`) with
supported pullback vanishing (`P ×_K U ⟶ W ⟶ M`) and Künneth slant extraction. -/
theorem exists_nonzero_supported_H_dR_of_traceResidueCompatibility
    (D : KProdData sP sX sM) (DU : KProdData sP sU sMU)
    (F : KProdHom DU D) (hFP : F.fX = 𝟙 P)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hMU : Nonempty (FinAffineCover MU)) (hW : Nonempty (FinAffineCover W))
    {j : W ⟶ M} (hj : j ≫ sM = sW)
    {g : MU ⟶ W} (hgf : g ≫ j = F.fP)
    (c p q₁ q₂ d : ℕ) (hc : 2 * c = p + q₁) (hq : q₁ + q₂ = d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gammaSupp : H_dR_support hj hM hW (Int.ofNat (2 * c)))
    (alpha : H_dR sX hX (Int.ofNat q₂))
    (omegaClass : H_dR sP hP (Int.ofNat p))
    (B : TraceResidueCompatibility D hP hX hM hW hj c p q₂ d (by omega) tauX gammaSupp alpha
      omegaClass)
    (homega : omegaClass ≠ 0) :
    ∃ beta : H_dR sX hX (Int.ofNat q₁), beta ≠ 0 ∧
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 ∧
      tauX (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ beta alpha)) ≠ 0 := by
  let gamma : H_dR sM hM (Int.ofNat (p + q₁)) :=
    H_dR_cast sM hM (congrArg Int.ofNat hc)
      (H_dR_support_to_H_dR hj hM hW (Int.ofNat (2 * c)) gammaSupp)
  have hzero : H_dR_pullback F.hP hMU hM (Int.ofNat (p + q₁)) gamma = 0 := by
    dsimp only [gamma]
    rw [H_dR_cast_pullback, H_dR_pullback_support_to_H_dR_of_factor F.hP hj hgf hM hW hMU,
      map_zero]
  have htrace :
      kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sM hM (p + q₁) q₂ gamma
            (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) = omegaClass := by
    dsimp only [gamma]
    rw [H_dR_cup_cast_left hM hc, H_dR_cast_trans]
    exact kunnethPushforward_fundamentalClass_cup_pullback D hP hX hM hW hj c p q₂ d (by omega)
      tauX gammaSupp alpha omegaClass B
  exact exists_nonzero_supported_H_dR_of_kunnethPushforward_ne_zero
    D DU F hFP hP hX hM hU hMU p q₁ q₂ d hq tauX gamma alpha hzero (htrace.trans_ne homega)

/-- End-to-end supported eigenspace extraction combining `(BT)` (`TraceResidueCompatibility`),
supported pullback vanishing (`P ×_K U ⟶ W ⟶ M`), and an idempotent projector `proj`. -/
theorem exists_nonzero_supported_eigenvector_of_traceResidueCompatibility
    (D : KProdData sP sX sM) (DU : KProdData sP sU sMU)
    (F : KProdHom DU D) (hFP : F.fX = 𝟙 P)
    (hP : Nonempty (FinAffineCover P)) (hX : Nonempty (FinAffineCover X))
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hMU : Nonempty (FinAffineCover MU)) (hW : Nonempty (FinAffineCover W))
    {j : W ⟶ M} (hj : j ≫ sM = sW)
    {g : MU ⟶ W} (hgf : g ≫ j = F.fP)
    (c p q₁ q₂ d : ℕ) (hc : 2 * c = p + q₁) (hq : q₁ + q₂ = d)
    (tauX : H_dR sX hX (Int.ofNat d) →ₗ[K] K)
    (gammaSupp : H_dR_support hj hM hW (Int.ofNat (2 * c)))
    (alpha : H_dR sX hX (Int.ofNat q₂))
    (omegaClass : H_dR sP hP (Int.ofNat p))
    (B : TraceResidueCompatibility D hP hX hM hW hj c p q₂ d (by omega) tauX gammaSupp alpha
      omegaClass)
    (homega : omegaClass ≠ 0)
    (proj : H_dR sX hX (Int.ofNat q₁) →ₗ[K] H_dR sX hX (Int.ofNat q₁))
    (hidem : proj.comp proj = proj)
    (hker : ∀ beta, H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 →
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) (proj beta) = 0)
    (hadjoint : ∀ beta, tauX (H_dR_cast sX hX (congrArg Int.ofNat hq)
      (H_dR_cup sX hX q₁ q₂ beta alpha)) =
      tauX (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ (proj beta) alpha))) :
    ∃ beta : H_dR sX hX (Int.ofNat q₁), beta ≠ 0 ∧ proj beta = beta ∧
      H_dR_pullback F.hY hU hX (Int.ofNat q₁) beta = 0 ∧
      tauX (H_dR_cast sX hX (congrArg Int.ofNat hq)
        (H_dR_cup sX hX q₁ q₂ beta alpha)) ≠ 0 := by
  let gamma : H_dR sM hM (Int.ofNat (p + q₁)) :=
    H_dR_cast sM hM (congrArg Int.ofNat hc)
      (H_dR_support_to_H_dR hj hM hW (Int.ofNat (2 * c)) gammaSupp)
  have hzero : H_dR_pullback F.hP hMU hM (Int.ofNat (p + q₁)) gamma = 0 := by
    dsimp only [gamma]
    rw [H_dR_cast_pullback, H_dR_pullback_support_to_H_dR_of_factor F.hP hj hgf hM hW hMU,
      map_zero]
  have htrace :
      kunnethPushforward D hP hX hM p d tauX
        (H_dR_cast sM hM (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sM hM (p + q₁) q₂ gamma
            (H_dR_pullback D.h₂ hM hX (Int.ofNat q₂) alpha))) = omegaClass := by
    dsimp only [gamma]
    rw [H_dR_cup_cast_left hM hc, H_dR_cast_trans]
    exact kunnethPushforward_fundamentalClass_cup_pullback D hP hX hM hW hj c p q₂ d (by omega)
      tauX gammaSupp alpha omegaClass B
  exact exists_nonzero_supported_eigenvector_of_trace_ne_zero
    D DU F hFP hP hX hM hU hMU p q₁ q₂ d hq tauX gamma alpha hzero omegaClass htrace homega
    proj hidem hker hadjoint

end SupportedBindingExtraction

end HodgeComputer.CechDeRham
