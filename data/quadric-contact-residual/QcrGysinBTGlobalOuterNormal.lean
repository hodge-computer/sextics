import Proposal.QcrGysinBTGlobalCurveGysinQuasiIso
import Proposal.QcrGysinBTGlobalOuterFiber
import Proposal.QcrGysinBTMatrixUnionDet
import Proposal.QcrGysinBTGlobalOuterRowCup
import Proposal.QcrGysinBTGlobalOuterMV
import Proposal.QcrGysinBTDivisorNormClose

/-!
# QcrGysinBTGlobalOuterNormal

Consolidated module combining: `QcrGysinBTGlobalOuterNormal`, `QcrGysinBTGlobalNormalInst`.
-/

set_option autoImplicit false

section

/-!
# Determinant descent and positive outer normal maps

The sole matrix hypothesis is invertible-change invariance of the positive
normal row. Determinant-open faithfulness promotes it to equality for charts
with the same ideal. Actual curve forms are transported through the affine
closed-immersion quotient.

Normal data and restriction laws are needed only on the affine intersections
of the chosen family. The original incidence cover and all four projection
vertices therefore give strict degree-six maps and strict MV restriction
squares. The unit agrees with the frozen positive representative; the normal,
Čech cup and fiber signs give positive right-cup compatibility.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTCoherentDescent
open QcrGysinBTCurveCoverMV QcrGysinBTGlobalOuterRoof
open QcrGysinBTGlobalOuterConcentrated QcrGysinBTHodge
open scoped BigOperators TensorProduct

namespace QcrGysinBTGlobalOuterNormal

attribute [local irreducible] HodgeComputer.CechDeRham.deRhamMap deRhamWedge normalWedge
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing

-- Shared coefficient instances preserve compact module interfaces.
@[instance_reducible] private def formsAddCommGroup {K A : Type} [CommRing K]
    [CommRing A] [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsAddCommMonoid {K A : Type} [CommRing K]
    [CommRing A] [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (formsAddCommGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def coherentAddCommGroup {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (p : ℕ) (W : X.Opens) : AddCommGroup (coherentTwo s V p W) := inferInstance

@[instance_reducible] private def coherentAddCommMonoid {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (p : ℕ) (W : X.Opens) : AddCommMonoid (coherentTwo s V p W) :=
  (coherentAddCommGroup s V p W).toAddCommMonoid

@[instance_reducible] private def hAddCommGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def hAddCommMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) := (hAddCommGroup C n).toAddCommMonoid

@[instance_reducible] private def totAddCommGroup {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommGroup (C.totObj n) := inferInstance

@[instance_reducible] private def totAddCommMonoid {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommMonoid (C.totObj n) := (totAddCommGroup C n).toAddCommMonoid

attribute [local instance 2000] formsAddCommGroup formsAddCommMonoid coherentAddCommGroup coherentAddCommMonoid hAddCommGroup hAddCommMonoid totAddCommGroup totAddCommMonoid

@[instance_reducible] private def formsModule {K A : Type} [CommRing K]
    [CommRing A] [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsAModule {K A : Type} [CommRing K]
    [CommRing A] [Algebra K A] (p : ℕ) : Module A (deRhamModule K A p) := inferInstance

@[instance_reducible] private def coherentModule {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (p : ℕ) (W : X.Opens) : Module K (coherentTwo s V p W) := inferInstance

@[instance_reducible] private def hModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

@[instance_reducible] private def totModule {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : Module K (C.totObj n) := inferInstance

@[instance_reducible] private def formsScalarModule {K R A : Type} [CommRing K]
    [CommRing R] [CommRing A] [Algebra K R] [Algebra K A] [Algebra R A]
    [IsScalarTower K R A] (p : ℕ) : Module R (deRhamModule K A p) := inferInstance

@[instance_reducible] private def fractionKModule {K A : Type} [Field K] [CommRing A]
    [Algebra K A] (t : Fin 3 → A) (p : ℕ) : Module K (GenFrac (deRhamModule K A p) t) := inferInstance

attribute [local instance 2000] formsModule formsAModule coherentModule hModule totModule
attribute [local instance 1500] formsScalarModule fractionKModule

private theorem formsTower {K A : Type} [CommRing K]
    [CommRing A] [Algebra K A] (p : ℕ) : IsScalarTower K A (deRhamModule K A p) := inferInstance

private theorem formsComm {K A : Type} [CommRing K]
    [CommRing A] [Algebra K A] (p : ℕ) : SMulCommClass K A (deRhamModule K A p) := inferInstance

private theorem formsScalarTower {K R A : Type} [CommRing K]
    [CommRing R] [CommRing A] [Algebra K R] [Algebra K A] [Algebra R A]
    [IsScalarTower K R A] (p : ℕ) : IsScalarTower R A (deRhamModule K A p) := inferInstance

private theorem formsBaseTower {K R A : Type} [CommRing K]
    [CommRing R] [CommRing A] [Algebra K R] [Algebra K A] [Algebra R A]
    [IsScalarTower K R A] (p : ℕ) : IsScalarTower K R (deRhamModule K A p) := inferInstance

private theorem formsScalarComm {K R A : Type} [CommRing K]
    [CommRing R] [CommRing A] [Algebra K R] [Algebra K A] [Algebra R A]
    [IsScalarTower K R A] (p : ℕ) : SMulCommClass R A (deRhamModule K A p) := inferInstance

private theorem formsBaseComm {K R A : Type} [CommRing K]
    [CommRing R] [CommRing A] [Algebra K R] [Algebra K A] [Algebra R A]
    [IsScalarTower K R A] (p : ℕ) : SMulCommClass K R (deRhamModule K A p) := inferInstance

private theorem formsWideTower {K R S A : Type} [CommRing K] [CommRing R]
    [CommRing S] [CommRing A] [Algebra K R] [Algebra K S] [Algebra K A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower K R A]
    [IsScalarTower K S A] [IsScalarTower R S A] (p : ℕ) :
    IsScalarTower R S (deRhamModule K A p) := inferInstance

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] deRhamModule coherentTwo KComplex.H KBicomplex.totObj

attribute [-instance] formsAddCommGroup formsAddCommMonoid coherentAddCommGroup coherentAddCommMonoid hAddCommGroup hAddCommMonoid totAddCommGroup totAddCommMonoid formsModule formsAModule coherentModule hModule totModule formsScalarModule fractionKModule
attribute [local instance 2000] formsAddCommGroup formsAddCommMonoid coherentAddCommGroup coherentAddCommMonoid hAddCommGroup hAddCommMonoid totAddCommGroup totAddCommMonoid formsModule formsAModule coherentModule hModule totModule
attribute [local instance 1500] formsScalarModule fractionKModule formsTower formsComm formsScalarTower formsBaseTower formsScalarComm formsBaseComm formsWideTower

private theorem fractionTower {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (t : Fin 3 → A) (p : ℕ) : IsScalarTower K A (GenFrac (deRhamModule K A p) t) := inferInstance

attribute [local instance 2000] fractionTower

private theorem fractionComm {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (t : Fin 3 → A) (p : ℕ) : SMulCommClass K A (GenFrac (deRhamModule K A p) t) := inferInstance

attribute [local instance 2000] fractionComm

/- Shared instance arguments for the frozen linear operations. -/
private abbrev deRhamMap {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (p : ℕ) :
    deRhamModule K A p →ₗ[K] deRhamModule K B p :=
  HodgeComputer.CechDeRham.deRhamMap φ p

private abbrev deRhamMapA (K A B : Type) [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] (p : ℕ) :
    deRhamModule K A p →ₗ[A] deRhamModule K B p :=
  HodgeComputer.CechDeRham.deRhamMapA K A B p

private abbrev deRhamDiff (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (p : ℕ) :
    deRhamModule K A p →ₗ[K] deRhamModule K A (p + 1) :=
  HodgeComputer.CechDeRham.deRhamDiff K A p

private abbrev deRhamSecRes {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {U W : X.Opens} (h : U ≤ W) (p : ℕ) :
    deRhamSec s W p →ₗ[K] deRhamSec s U p :=
  HodgeComputer.CechDeRham.deRhamSecRes s h p

private abbrev coherentFractionEquiv {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (t : Fin 3 → A) (p : ℕ) :
    GenFrac (deRhamModule K A p) t ≃ₗ[K] localDeRhamObj K A t p :=
  QcrGysinBTCoherentRow.coherentFractionEquiv t p

private abbrev coherentQuotient {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (t : Fin 3 → A) (p : ℕ) :
    deRhamModule K (LocFull A t) p →ₗ[K] GenFrac (deRhamModule K A p) t :=
  QcrGysinBTCoherentRow.coherentQuotient t p

private abbrev genFracMap {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (t : Fin 3 → A) (p : ℕ) :
    GenFrac (deRhamModule K A p) t →ₗ[K] GenFrac (deRhamModule K B p) (φ ∘ t) :=
  QcrGysinBTCoherentRowSeal.genFracMap φ t p

private abbrev coherentRes {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (p : ℕ) {W U : X.Opens} (h : U ≤ W) :
    coherentTwo s V p W →ₗ[K] coherentTwo s V p U :=
  QcrGysinBTGlobalCurveGysin.coherentRes s V p h

private abbrev coherentD {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (p : ℕ) (W : X.Opens) : coherentTwo s V p W →ₗ[K] coherentTwo s V (p + 1) W :=
  QcrGysinBTGlobalCurveGysin.coherentD s V p W

private abbrev genFracToCoherentTwo {K : Type} [Field K] [CharZero K]
    {X : Scheme} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
    (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U) (t : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) (p : ℕ) :
    GenFrac (deRhamSec s W p) t ≃ₗ[K] coherentTwo s V p W :=
  QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo s V hV hW hcov t ht p

private abbrev positiveCoherentChartMap {K : Type} [Field K] [CharZero K]
    {X : Scheme} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
    (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U) (t : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) (a : ℕ) :
    deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a →ₗ[K] coherentTwo s V (3 + a) W :=
  QcrGysinBTGlobalOuterConcentrated.positiveCoherentChartMap s V hV hW hcov t ht a

private abbrev coherentRightWedge {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
    (W : X.Opens) (p a : ℕ) (ω : deRhamSec s W a) :
    coherentTwo s V p W →ₗ[K] coherentTwo s V (p + a) W :=
  QcrGysinBTGlobalCurveGysinClose.coherentRightWedge s V W p a ω

private theorem deRhamMap_comp_eq {K A B C : Type} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (g : B →ₐ[K] C) (f : A →ₐ[K] B) (h : A →ₐ[K] C)
    (heq : ∀ x, g (f x) = h x) (a : ℕ) (ω : deRhamModule K A a) :
    deRhamMap g a (deRhamMap f a ω) = deRhamMap h a ω :=
  (deRhamMap_comp_apply g f a ω).symm.trans
    (congrArg (fun ψ : A →ₐ[K] C ↦ deRhamMap (K := K) ψ a ω) (AlgHom.ext heq))

private theorem deRhamMap_square_eq {K A B C D : Type} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (g₁ : B →ₐ[K] D) (f₁ : A →ₐ[K] B) (g₂ : C →ₐ[K] D) (f₂ : A →ₐ[K] C)
    (heq : ∀ x, g₁ (f₁ x) = g₂ (f₂ x)) (a : ℕ) (ω : deRhamModule K A a) :
    deRhamMap g₁ a (deRhamMap f₁ a ω) = deRhamMap g₂ a (deRhamMap f₂ a ω) :=
  (deRhamMap_comp_apply g₁ f₁ a ω).symm.trans
    ((congrArg (fun ψ : A →ₐ[K] D ↦ deRhamMap (K := K) ψ a ω) (AlgHom.ext heq)).trans
      (deRhamMap_comp_apply g₂ f₂ a ω))

private theorem localized_face_zero {A M₀ M₁ N₀ N₁ E : Type} [CommRing A]
    [AddCommGroup M₀] [Module A M₀] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup N₀] [Module A N₀] [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup E] [Module A E]
    (g : A) (F₀ : M₀ →ₗ[A] N₀) (F₁ : M₁ →ₗ[A] N₁)
    [IsLocalizedModule (Submonoid.powers g) F₀] [IsLocalizedModule (Submonoid.powers g) F₁]
    (u : M₀ →ₗ[A] M₁) (v : N₀ →ₗ[A] N₁) (q : M₁ →ₗ[A] E)
    (hu : ∀ s : Submonoid.powers g, IsUnit (algebraMap A (Module.End A E) s))
    (hsq : ∀ η, F₁ (u η) = v (F₀ η)) (hface : ∀ η, q (u η) = 0) (ω : N₀) :
    IsLocalizedModule.lift (Submonoid.powers g) F₁ q hu (v ω) = 0 := by
  let L := IsLocalizedModule.lift (Submonoid.powers g) F₁ q hu
  have hz : L.comp v = 0 :=
    IsLocalizedModule.ext (Submonoid.powers g) F₀ hu (LinearMap.ext fun η ↦
      (congrArg L (hsq η).symm).trans
        ((IsLocalizedModule.lift_apply (Submonoid.powers g) F₁ q hu (u η)).trans (hface η)))
  exact LinearMap.congr_fun hz ω

private theorem map_sum_zsmul {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {ι : Type*} (s : Finset ι) (L : M →ₗ[K] N)
    (c : ι → ℤ) (f : ι → M) (g : ι → N) (h : ∀ i, L (f i) = g i) :
    L (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • g i :=
  (map_sum L _ s).trans
    (Finset.sum_congr rfl fun i _ ↦ (map_zsmul L (c i) (f i)).trans (congrArg (c i • ·) (h i)))

private theorem zsmul_cancel₁ {M : Type*} [AddCommGroup M] (a c : ℤ) (h : a * c = 1)
    {x y : M} (hxy : x = c • y) : a • x = y := by
  rw [hxy, smul_smul, h, one_smul]

private theorem zsmul_cancel₂ {M : Type*} [AddCommGroup M] (a b c : ℤ) (h : a * b * c = 1)
    {x y : M} (hxy : x = c • y) : a • (b • x) = y := by
  rw [hxy, smul_smul, smul_smul, h, one_smul]

private theorem eq_of_lifts {A B C : Type} (F : A → B) (hF : Function.Surjective F)
    (f g : B → C) (h : ∀ x, f (F x) = g (F x)) (y : B) : f y = g y := by
  obtain ⟨x, hx⟩ := hF y
  exact (congrArg f hx).symm.trans ((h x).trans (congrArg g hx))

private theorem eq_of_diagram {A B C D : Type} (e : A → B) (he : Function.Surjective e)
    (f : A → C) (hf : Function.Injective f) (e' : C → D) (he' : Function.Injective e')
    (r : B → D) (hc : ∀ u, e' (f u) = r (e u)) (x y : B) (hxy : r x = r y) : x = y := by
  obtain ⟨u, hu⟩ := he x
  obtain ⟨v, hv⟩ := he y
  have h : e' (f u) = e' (f v) := (hc u).trans
    ((congrArg r hu).trans (hxy.trans ((congrArg r hv).symm.trans (hc v).symm)))
  exact hu.symm.trans ((congrArg e (hf (he' h))).trans hv)

private theorem linearEquiv_inverse_natural {K A B C D : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (e : A ≃ₗ[K] B) (f : C ≃ₗ[K] D) (u : A →ₗ[K] C) (v : B →ₗ[K] D)
    (h : v.comp e.toLinearMap = f.toLinearMap.comp u) (x : B) :
    u (e.symm x) = f.symm (v x) :=
  f.injective ((LinearMap.congr_fun h (e.symm x)).symm.trans
    ((congrArg v (e.apply_symm_apply x)).trans (f.apply_symm_apply (v x)).symm))

private theorem zero_of_diagram {M C N D E : Type*} [Zero D] [Zero E]
    (q : M → C) (hq : Function.Surjective q) (F : M → N) (q' : N → D)
    (ψ : C → D) (f : C → E) (L : N → E)
    (hn : ∀ ω, q' (F ω) = ψ (q ω)) (hl : ∀ ω, L (F ω) = f (q ω))
    (hk : ∀ z, q' z = 0 → L z = 0) (x : C) (hx : ψ x = 0) : f x = 0 := by
  obtain ⟨ω, hω⟩ := hq x
  have hz := hk (F ω) ((hn ω).trans ((congrArg ψ hω).trans hx))
  exact (congrArg f hω).symm.trans ((hl ω).symm.trans hz)

section Localization

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable (t : Fin 3 → A) (p : ℕ)

private def fractionQuotientA :
    deRhamModule K (LocFull A t) p →ₗ[A] GenFrac (deRhamModule K A p) t :=
  (fractionBoundaries (deRhamModule K A p) t).mkQ.comp
    ((deRhamModuleBaseChange K A (LocFull A t) p).symm.restrictScalars A).toLinearMap

private def equationLocMap {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (J : Finset (Fin 3)) :
    LocSub A t J →ₐ[K] LocSub B (φ ∘ t) J := by
  apply IsLocalization.Away.liftAlgHom (prodSub t J)
    (f := (IsScalarTower.toAlgHom K B (LocSub B (φ ∘ t) J)).comp φ)
  change IsUnit (algebraMap B (LocSub B (φ ∘ t) J) (φ (prodSub t J)))
  have he : φ (prodSub t J) = prodSub (φ ∘ t) J := by
    simp only [prodSub_eq, map_prod, Function.comp_apply]
  rw [he]
  exact IsLocalization.Away.algebraMap_isUnit _

private theorem equationLocMap_base {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (J : Finset (Fin 3)) (a : A) :
    equationLocMap t φ J (algebraMap A (LocSub A t J) a) =
      algebraMap B (LocSub B (φ ∘ t) J) (φ a) := by
  simp only [equationLocMap, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.comp_apply]
  rfl

private def equationFormsA {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (J : Finset (Fin 3)) :
    deRhamModule K (LocSub A t J) p →ₗ[A]
      deRhamModule K (LocSub B ((IsScalarTower.toAlgHom K A B) ∘ t) J) p :=
  let φ := IsScalarTower.toAlgHom K A B
  let L := LocSub A t J
  let T := LocSub B (φ ∘ t) J
  letI : Algebra L T := (equationLocMap t φ J).toRingHom.toAlgebra
  letI : IsScalarTower A L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ (equationLocMap_base t φ J a).symm)
  letI : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ ((equationLocMap t φ J).commutes a).symm)
  (deRhamMapA K L T p).restrictScalars A

private theorem equationFormsA_localized {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (g : A) [IsLocalization.Away g B]
    (J : Finset (Fin 3)) :
    IsLocalizedModule (Submonoid.powers g) (equationFormsA (K := K) (B := B) t p J) := by
  let φ := IsScalarTower.toAlgHom K A B
  let L := LocSub A t J
  let T := LocSub B (φ ∘ t) J
  let : Algebra L T := (equationLocMap t φ J).toRingHom.toAlgebra
  let : IsScalarTower A L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ (equationLocMap_base t φ J a).symm)
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ ((equationLocMap t φ J).commutes a).symm)
  have he : algebraMap A B (prodSub t J) = prodSub (φ ∘ t) J := by
    change φ (prodSub t J) = prodSub (φ ∘ t) J
    simp only [prodSub_eq, map_prod, Function.comp_apply]
  have : IsLocalization.Away (algebraMap A B (prodSub t J)) T := he.symm ▸ inferInstance
  have := IsLocalization.Away.commutes L B T (prodSub t J) g
  have := isLocalizedModule_deRhamModule K L T (Submonoid.powers (algebraMap A L g)) p
  exact IsLocalizedModule.restrictScalars_powers g (deRhamMapA K L T p)

private theorem equationLocMap_face {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (i : Fin 3) (x : LocSub A t (Finset.univ.erase i)) :
    equationLocMap t φ Finset.univ
        (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i)) x) =
      locSubMapK (K := K) (φ ∘ t) (Finset.subset_univ (Finset.univ.erase i))
        (equationLocMap t φ (Finset.univ.erase i) x) :=
  AlgHom.congr_fun
    (show (equationLocMap t φ Finset.univ).comp
        (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) =
      (locSubMapK (K := K) (φ ∘ t) (Finset.subset_univ (Finset.univ.erase i))).comp
        (equationLocMap t φ (Finset.univ.erase i)) from
      AlgHom.toRingHom_injective
        (IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (Finset.univ.erase i)))
          (RingHom.ext fun a ↦
            (congrArg (equationLocMap t φ Finset.univ)
              ((locSubMap t (Finset.subset_univ (Finset.univ.erase i))).commutes a)).trans
              ((equationLocMap_base t φ Finset.univ a).trans
                (((locSubMap (φ ∘ t) (Finset.subset_univ (Finset.univ.erase i))).commutes (φ a)).symm.trans
                  (congrArg (locSubMap (φ ∘ t) (Finset.subset_univ (Finset.univ.erase i)))
                    (equationLocMap_base t φ (Finset.univ.erase i) a).symm)))))) x

private theorem equationFormsA_face {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (i : Fin 3)
    (ω : deRhamModule K (LocSub A t (Finset.univ.erase i)) p) :
    equationFormsA (K := K) (B := B) t p Finset.univ
        (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p ω) =
      deRhamMap (K := K) (locSubMapK (K := K) ((IsScalarTower.toAlgHom K A B) ∘ t)
        (Finset.subset_univ (Finset.univ.erase i))) p
        (equationFormsA (K := K) (B := B) t p (Finset.univ.erase i) ω) :=
  deRhamMap_square_eq (equationLocMap t (IsScalarTower.toAlgHom K A B) Finset.univ)
    (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i)))
    (locSubMapK (K := K) ((IsScalarTower.toAlgHom K A B) ∘ t) (Finset.subset_univ (Finset.univ.erase i)))
    (equationLocMap t (IsScalarTower.toAlgHom K A B) (Finset.univ.erase i))
    (equationLocMap_face t (IsScalarTower.toAlgHom K A B) i) p ω

private theorem equationFormsA_quotient {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    (ω : deRhamModule K (LocFull A t) p) :
    genFracMap (IsScalarTower.toAlgHom K A B) t p (coherentQuotient (K := K) t p ω) =
      coherentQuotient (K := K) ((IsScalarTower.toAlgHom K A B) ∘ t) p
        (equationFormsA (K := K) (B := B) t p Finset.univ ω) := by
  apply (coherentFractionEquiv ((IsScalarTower.toAlgHom K A B) ∘ t) p).injective
  unfold genFracMap coherentQuotient QcrGysinBTCoherentRowSeal.genFracMap QcrGysinBTCoherentRow.coherentQuotient
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

private theorem fractionQuotientA_eq (ω : deRhamModule K (LocFull A t) p) :
    fractionQuotientA (K := K) t p ω = coherentQuotient (K := K) t p ω := rfl

private theorem coherentQuotient_surjective : Function.Surjective (coherentQuotient (K := K) t p) :=
  (coherentFractionEquiv (K := K) t p).symm.surjective.comp (localDeRhamSub K A t p).mkQ_surjective

private theorem coherentQuotient_eq_zero_iff (ω : deRhamModule K (LocFull A t) p) :
    coherentQuotient (K := K) t p ω = 0 ↔ ω ∈ localDeRhamSub K A t p :=
  (LinearEquiv.map_eq_zero_iff (coherentFractionEquiv (K := K) t p).symm).trans
    (Submodule.Quotient.mk_eq_zero (localDeRhamSub K A t p))

private theorem fractionQuotientA_face (i : Fin 3)
    (ω : deRhamModule K (LocSub A t (Finset.univ.erase i)) p) :
    fractionQuotientA (K := K) t p
      (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p ω) = 0 :=
  (coherentFractionEquiv (K := K) t p).injective
    (((coherentFractionEquiv (K := K) t p).apply_symm_apply _).trans
      (((Submodule.Quotient.mk_eq_zero _).mpr
        (le_iSup (fun j : Fin 3 ↦ LinearMap.range
          (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase j))) p)) i ⟨ω, rfl⟩)).trans
        (map_zero (coherentFractionEquiv (K := K) t p)).symm))

private def faceFormsA (i : Fin 3) :
    deRhamModule K (LocSub A t (Finset.univ.erase i)) p →ₗ[A]
      deRhamModule K (LocFull A t) p where
  toFun := deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p
  map_add' := map_add _
  map_smul' a ω :=
    (congrArg (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p)
      (algebraMap_smul (LocSub A t (Finset.univ.erase i)) a ω).symm).trans
      ((deRhamMap_smul _ p _ ω).trans
        ((congrArg (· • _) ((locSubMap t (Finset.subset_univ (Finset.univ.erase i))).commutes a)).trans
          (algebraMap_smul (LocFull A t) a _)))

attribute [local irreducible] QcrGysinBTCoherentRow.coherentFractionEquiv QcrGysinBTCoherentRow.coherentQuotient QcrGysinBTCoherentRowSeal.genFracMap
attribute [local irreducible] fractionQuotientA equationFormsA

theorem genFracMap_localization_zero {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (g : A) [IsLocalization.Away g B]
    (x : GenFrac (deRhamModule K A p) t)
    (hx : genFracMap (IsScalarTower.toAlgHom K A B) t p x = 0) :
    fractionLocalization t g x = 0 := by
  let φ := IsScalarTower.toAlgHom K A B
  let f := fractionLocalization (M := deRhamModule K A p) t g
  let F := equationFormsA (K := K) (B := B) t p Finset.univ
  have : IsLocalizedModule (Submonoid.powers g) F := equationFormsA_localized t p g _
  let L := IsLocalizedModule.lift (Submonoid.powers g) F
    (f.comp (fractionQuotientA (K := K) t p)) (IsLocalizedModule.map_units f)
  have hkill : localDeRhamSub K B (φ ∘ t) p ≤ LinearMap.ker (L.restrictScalars K) := by
    apply iSup_le
    rintro i _ ⟨ω, rfl⟩
    have := equationFormsA_localized (K := K) (B := B) t p g (Finset.univ.erase i)
    exact localized_face_zero g (equationFormsA (K := K) (B := B) t p (Finset.univ.erase i)) F
      (faceFormsA t p i) ((faceFormsA (φ ∘ t) p i).restrictScalars A)
      (f.comp (fractionQuotientA (K := K) t p)) (IsLocalizedModule.map_units f)
      (equationFormsA_face t p i)
      (fun η ↦ (congrArg f (fractionQuotientA_face t p i η)).trans (map_zero f)) ω
  exact zero_of_diagram (coherentQuotient (K := K) t p) (coherentQuotient_surjective t p)
    F (coherentQuotient (K := K) (φ ∘ t) p) (genFracMap φ t p) f L
    (fun ω ↦ (equationFormsA_quotient t p ω).symm)
    (fun ω ↦ (IsLocalizedModule.lift_apply (Submonoid.powers g) F
      (f.comp (fractionQuotientA (K := K) t p)) (IsLocalizedModule.map_units f) ω).trans
      (congrArg f (fractionQuotientA_eq t p ω)))
    (fun z hz ↦ hkill ((coherentQuotient_eq_zero_iff (φ ∘ t) p z).mp hz))
    x hx

private theorem genFracMap_det_injective {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (t' : Fin 3 → A)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range t'))
    (hreg' : IsPermRegular A t') (P Q : Matrix (Fin 3) (Fin 3) A)
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t) [IsLocalization.Away P.det B] :
    Function.Injective (genFracMap (IsScalarTower.toAlgHom K A B) t p) := fun u v huv ↦
  eq_of_eq_on_det_open hspan hreg' P Q hP hQ u v
    (sub_eq_zero.mp ((map_sub (fractionLocalization t P.det) u v).symm.trans
      (genFracMap_localization_zero t p P.det (u - v)
        ((map_sub (genFracMap (IsScalarTower.toAlgHom K A B) t p) u v).trans
          ((congrArg (· - _) huv).trans (sub_self _))))))

end Localization
section Charts

attribute [local irreducible] QcrGysinBTGlobalCurveGysin.coherentRes QcrGysinBTGlobalCurveGysin.coherentD QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo
attribute [local irreducible] QcrGysinBTCoherentRowSeal.genFracMap QcrGysinBTCoherentRow.coherentFractionEquiv QcrGysinBTCoherentRow.coherentQuotient

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
variable (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U)

omit [CharZero K] in
private theorem localization_of_algebraMap_eq {R S : Type} [CommRing R] [CommRing S]
    (M : Submonoid R) (a₁ a₂ : Algebra R S)
    (h : ∀ r, @algebraMap R S _ _ a₁ r = @algebraMap R S _ _ a₂ r)
    (hL : @IsLocalization R _ M S _ a₁) : @IsLocalization R _ M S _ a₂ := by
  let _ := a₂
  refine ⟨fun y ↦ by simpa only [← h y.1] using @IsLocalization.map_units R _ M S _ a₁ hL y,
    fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨⟨x, u⟩, hx⟩ := @IsLocalization.surj R _ M S _ a₁ hL z
    exact ⟨⟨x, u⟩, by simpa only [← h u.1, ← h x] using hx⟩
  · have he : @algebraMap R S _ _ a₁ x = @algebraMap R S _ _ a₁ y := by
      simpa only [h] using hxy
    exact @IsLocalization.exists_of_eq R _ M S _ a₁ hL x y he

include hW in
omit [CharZero K] [X.IsSeparated] in
theorem sectionLocalization (g : Sec s W) :
    letI : Algebra (Sec s W) (Sec s (X.basicOpen (secToΓ s W g))) :=
      (secRes s (X.basicOpen_le (secToΓ s W g))).toRingHom.toAlgebra
    IsLocalization.Away g (Sec s (X.basicOpen (secToΓ s W g))) := by
  exact localization_of_algebraMap_eq (Submonoid.powers g)
    (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ s W g))).op).hom.toAlgebra
    (secRes s (X.basicOpen_le (secToΓ s W g))).toRingHom.toAlgebra
    (fun _ ↦ rfl) (hW.isLocalization_basicOpen (secToΓ s W g))

attribute [local irreducible] Sec Sec.commRing Sec.algebra QcrGysinBTGlobalOuterConcentrated.positiveCoherentChartMap

omit [CharZero K] [X.IsSeparated] in
/-- The complement equation survives restriction to any smaller open. -/
theorem chartComplement_restrict (t : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) {T : X.Opens} (h : T ≤ W) :
    T ⊓ U = ⨆ i, basicOpenFam s ((secRes s h) ∘ t) i := by
  calc
    T ⊓ U = T ⊓ (W ⊓ U) := by rw [← inf_assoc, inf_eq_left.mpr h]
    _ = T ⊓ (⨆ i, basicOpenFam s t i) := congrArg (T ⊓ ·) ht
    _ = ⨆ i, T ⊓ basicOpenFam s t i := inf_iSup_eq _ _
    _ = _ := iSup_congr fun i ↦ (X.basicOpen_res (secToΓ s W (t i)) (homOfLE h).op).symm

attribute [local irreducible] secRes

include hW in
omit [CharZero K] [X.IsSeparated] in
private theorem section_genFracMap_det_injective (t t' : Fin 3 → Sec s W)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range t'))
    (hreg' : IsPermRegular (Sec s W) t') (P Q : Matrix (Fin 3) (Fin 3) (Sec s W))
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t) (p : ℕ) :
    Function.Injective (genFracMap (secRes s (X.basicOpen_le (secToΓ s W P.det))) t p) := by
  let D := X.basicOpen (secToΓ s W P.det)
  let φ := secRes s (X.basicOpen_le (secToΓ s W P.det))
  let : Algebra (Sec s W) (Sec s D) := φ.toRingHom.toAlgebra
  have : IsScalarTower K (Sec s W) (Sec s D) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (φ.commutes k).symm
  have : IsLocalization.Away P.det (Sec s D) := sectionLocalization s hW P.det
  exact genFracMap_det_injective t p t' hspan hreg' P Q hP hQ

include hV hW hcov in
/-- Equality of coherent coefficients is detected on the transition determinant
open. The determinant need only become a unit on that open. -/
theorem coherentTwo_eq_of_det_open (t t' : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range t'))
    (hreg' : IsPermRegular (Sec s W) t')
    (P Q : Matrix (Fin 3) (Fin 3) (Sec s W))
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t) (p : ℕ)
    (x y : coherentTwo s V p W)
    (hxy : coherentRes s V p (X.basicOpen_le (secToΓ s W P.det)) x =
      coherentRes s V p (X.basicOpen_le (secToΓ s W P.det)) y) : x = y :=
  let h := X.basicOpen_le (secToΓ s W P.det)
  let hD := hW.basicOpen (secToΓ s W P.det)
  let htD := chartComplement_restrict s t ht h
  eq_of_diagram (genFracToCoherentTwo s V hV hW hcov t ht p)
    (genFracToCoherentTwo s V hV hW hcov t ht p).surjective
    (genFracMap (secRes s h) t p)
    (section_genFracMap_det_injective s hW t t' hspan hreg' P Q hP hQ p)
    (genFracToCoherentTwo s V hV hD hcov ((secRes s h) ∘ t) htD p)
    (genFracToCoherentTwo s V hV hD hcov ((secRes s h) ∘ t) htD p).injective
    (coherentRes s V p h)
    (genFracToCoherentTwo_restrict s V hV hW hcov t ht hD h htD p) x y hxy

/-- The sole matrix input: positive normal rows are invariant under an
invertible change of equations, for arbitrary quotient differential forms. -/
def MatrixInvariant : Prop :=
  ∀ {W : X.Opens} (hW : IsAffineOpen W)
    (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (hM : IsUnit M.det)
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (htM : W ⊓ U = ⨆ i, basicOpenFam s (M.mulVec t) i) (a : ℕ)
    (η : deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a),
    positiveCoherentChartMap s V hV hW hcov (M.mulVec t) htM a
      (deRhamMap (Ideal.quotientEquivAlgOfEq K (span_mulVec_eq M hM t).symm).toAlgHom a η) =
        positiveCoherentChartMap s V hV hW hcov t ht a η

omit [CharZero K] in
private theorem quotientForms_eq {A : Type} [CommRing A] [Algebra K A]
    {I J : Ideal A} (h : I = J) (a : ℕ) (ω : deRhamModule K A a) :
    deRhamMap (Ideal.quotientEquivAlgOfEq K h).toAlgHom a
        (deRhamMap (Ideal.Quotient.mkₐ K I) a ω) =
      deRhamMap (Ideal.Quotient.mkₐ K J) a ω :=
  deRhamMap_comp_eq _ _ _ (fun _ ↦ rfl) a ω

private theorem chartLift_restrict (t : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) {T : X.Opens}
    (hT : IsAffineOpen T) (h : T ≤ W) (a : ℕ) (ω : deRhamSec s W a) :
    positiveCoherentChartMap s V hV hT hcov ((secRes s h) ∘ t)
      (chartComplement_restrict s t ht h) a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range ((secRes s h) ∘ t)))) a
        (deRhamSecRes s h a ω)) =
    coherentRes s V (3 + a) h (positiveCoherentChartMap s V hV hW hcov t ht a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω)) :=
  (congrArg (positiveCoherentChartMap s V hV hT hcov ((secRes s h) ∘ t)
      (chartComplement_restrict s t ht h) a)
      (deRhamMap_square_eq (quotientMap (secRes s h) t)
        (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t)))
        (Ideal.Quotient.mkₐ K (Ideal.span (Set.range ((secRes s h) ∘ t)))) (secRes s h)
        (fun _ ↦ rfl) a ω)).symm.trans
    (positiveCoherentChartMap_restrict s V hV hW hcov t ht hT h
      (chartComplement_restrict s t ht h) a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω))

private theorem chartLift_restrict_equations (t : Fin 3 → Sec s W)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) {T : X.Opens}
    (hT : IsAffineOpen T) (h : T ≤ W) (tT : Fin 3 → Sec s T)
    (htT : T ⊓ U = ⨆ i, basicOpenFam s tT i)
    (he : tT = (secRes s h) ∘ t) (a : ℕ) (ω : deRhamSec s W a) :
    positiveCoherentChartMap s V hV hT hcov tT htT a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range tT))) a
        (deRhamSecRes s h a ω)) =
    coherentRes s V (3 + a) h (positiveCoherentChartMap s V hV hW hcov t ht a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω)) := by
  subst tT
  exact chartLift_restrict s V hV hW hcov t ht hT h a ω

private theorem matrixInvariant_lift (hmat : MatrixInvariant s V hV hcov)
    (t t' : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (ht' : W ⊓ U = ⨆ i, basicOpenFam s t' i)
    (M : Matrix (Fin 3) (Fin 3) (Sec s W)) (hM : IsUnit M.det)
    (he : M.mulVec t = t') (a : ℕ) (ω : deRhamSec s W a) :
    positiveCoherentChartMap s V hV hW hcov t' ht' a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t'))) a ω) =
      positiveCoherentChartMap s V hV hW hcov t ht a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω) := by
  subst t'
  exact (congrArg (positiveCoherentChartMap s V hV hW hcov (M.mulVec t) ht' a)
    (quotientForms_eq (span_mulVec_eq M hM t).symm a ω)).symm.trans
    (hmat hW M hM t ht ht' a (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω))

private theorem chartLift_eq_on_restriction (hmat : MatrixInvariant s V hV hcov)
    (t t' : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (ht' : W ⊓ U = ⨆ i, basicOpenFam s t' i) {T : X.Opens}
    (hT : IsAffineOpen T) (h : T ≤ W)
    (M : Matrix (Fin 3) (Fin 3) (Sec s T)) (hM : IsUnit M.det)
    (he : M.mulVec ((secRes s h) ∘ t) = (secRes s h) ∘ t')
    (a : ℕ) (ω : deRhamSec s W a) :
    coherentRes s V (3 + a) h (positiveCoherentChartMap s V hV hW hcov t' ht' a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t'))) a ω)) =
    coherentRes s V (3 + a) h (positiveCoherentChartMap s V hV hW hcov t ht a
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω)) :=
  (chartLift_restrict s V hV hW hcov t' ht' hT h a ω).symm.trans
    ((matrixInvariant_lift s V hV hT hcov hmat ((secRes s h) ∘ t) ((secRes s h) ∘ t')
      (chartComplement_restrict s t ht h) (chartComplement_restrict s t' ht' h)
      M hM he a (deRhamSecRes s h a ω)).trans
      (chartLift_restrict s V hV hW hcov t ht hT h a ω))

/-- Invertible-matrix invariance extends to any two regular equation charts
with the same ideal, on every affine open. -/
theorem positiveCoherentNormalMap_eq_of_span_eq (hmat : MatrixInvariant s V hV hcov)
    (t t' : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (ht' : W ⊓ U = ⨆ i, basicOpenFam s t' i)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range t'))
    (hreg' : IsPermRegular (Sec s W) t') (a : ℕ)
    (η : deRhamModule K (Sec s W ⧸ Ideal.span (Set.range t)) a) :
    positiveCoherentChartMap s V hV hW hcov t' ht' a
        (deRhamMap (Ideal.quotientEquivAlgOfEq K hspan).toAlgHom a η) =
      positiveCoherentChartMap s V hV hW hcov t ht a η := by
  refine eq_of_lifts (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a)
    (QcrGysinBTCoherentGysinClose.deRhamMap_quotient_surjective (K := K) _ a)
    (fun z ↦ positiveCoherentChartMap s V hV hW hcov t' ht' a
      (deRhamMap (Ideal.quotientEquivAlgOfEq K hspan).toAlgHom a z))
    (positiveCoherentChartMap s V hV hW hcov t ht a) ?_ η
  intro ω
  refine (congrArg (positiveCoherentChartMap s V hV hW hcov t' ht' a)
    (quotientForms_eq hspan a ω)).trans ?_
  obtain ⟨P, Q, hP, hQ⟩ := exists_transition_matrices t t' hspan
  apply coherentTwo_eq_of_det_open s V hV hW hcov t t' ht hspan hreg' P Q hP hQ
  let D := X.basicOpen (secToΓ s W P.det)
  let h : D ≤ W := X.basicOpen_le _
  have hD : IsAffineOpen D := hW.basicOpen (secToΓ s W P.det)
  let φ := secRes s h
  let M := P.map φ.toRingHom
  have hu : IsUnit M.det := by
    let : Algebra (Sec s W) (Sec s D) := φ.toRingHom.toAlgebra
    have : IsLocalization.Away P.det (Sec s D) := sectionLocalization s hW P.det
    change IsUnit ((φ.toRingHom.mapMatrix P).det)
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit P.det
  have hm : M.mulVec (φ ∘ t) = φ ∘ t' := funext fun i ↦
    (φ.toRingHom.map_mulVec P t i).symm.trans (congrArg φ (congrFun hP i))
  exact chartLift_eq_on_restriction s V hV hW hcov hmat t t' ht ht' hD h M hu hm a ω

omit [CharZero K] in
private def quotientAlgebraEquiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (I : Ideal A)
    (hI : I = RingHom.ker φ.toRingHom) (hφ : Function.Surjective φ) : (A ⧸ I) ≃ₐ[K] B :=
  (Ideal.quotientEquivAlgOfEq K hI).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)

omit [CharZero K] in
private theorem quotientAlgebraEquiv_symm_comp {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (I : Ideal A)
    (hI : I = RingHom.ker φ.toRingHom) (hφ : Function.Surjective φ) (x : A) :
    (quotientAlgebraEquiv φ I hI hφ).symm (φ x) = Ideal.Quotient.mkₐ K I x :=
  (quotientAlgebraEquiv φ I hI hφ).injective ((quotientAlgebraEquiv φ I hI hφ).apply_symm_apply (φ x))

private def chartMapFromEquiv {B : Type} [CommRing B] [Algebra K B]
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (e : B ≃ₐ[K] (Sec s W ⧸ Ideal.span (Set.range t))) (a : ℕ) :
    deRhamModule K B a →ₗ[K] coherentTwo s V (3 + a) W :=
  (positiveCoherentChartMap s V hV hW hcov t ht a).comp (deRhamMap e.toAlgHom a)

private theorem chartMapFromEquiv_lift {B : Type} [CommRing B] [Algebra K B]
    (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)
    (e : B ≃ₐ[K] (Sec s W ⧸ Ideal.span (Set.range t)))
    (φ : Sec s W →ₐ[K] B)
    (he : ∀ x, e (φ x) = Ideal.Quotient.mkₐ K (Ideal.span (Set.range t)) x)
    (a : ℕ) (ω : deRhamSec s W a) :
    chartMapFromEquiv s V hV hW hcov t ht e a (deRhamMap φ a ω) =
      positiveCoherentChartMap s V hV hW hcov t ht a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω) :=
  congrArg (positiveCoherentChartMap s V hV hW hcov t ht a)
    (deRhamMap_comp_eq e.toAlgHom φ (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) he a ω)

end Charts

-- Use the field projections consistently when specializing the generic maps.
@[instance_reducible] private def normalField : Field GenericField := inferInstance
attribute [local instance 2000] normalField
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing

/-- The ambient structure morphism with the field's canonical ring projection. -/
def normalBase : ambientXL ⟶ Spec (CommRingCat.of GenericField) := sAmbientXL

section CurveMaps

/-- The single matrix hypothesis, specialized to the frozen ambient support. -/
abbrev AmbientMatrixInvariant : Prop :=
  MatrixInvariant normalBase CW.toAmbient CW.toAmbient_isAffine CW.toAmbient_iSup

private def curvePullback (W : ambientXL.Opens) :
    Sec normalBase W →ₐ[GenericField] Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W) :=
  secPullback (f := iC) rfl le_rfl

private theorem curvePullback_surjective {W : ambientXL.Opens} (hW : IsAffineOpen W) :
    Function.Surjective (curvePullback W) := by
  change Function.Surjective (iC.appLE W (iC ⁻¹ᵁ W) le_rfl).hom
  rw [Scheme.Hom.appLE_eq_app]
  exact iC.app_surjective W hW

private theorem curvePullback_ker {W : ambientXL.Opens} (hW : IsAffineOpen W) :
    RingHom.ker (curvePullback W).toRingHom = iC.ker.ideal ⟨W, hW⟩ := by
  rw [Scheme.Hom.ker_apply]
  change RingHom.ker (iC.appLE W (iC ⁻¹ᵁ W) le_rfl).hom = _
  rw [Scheme.Hom.appLE_eq_app]

private theorem curveChart_kernel_eq {W : ambientXL.Opens} (c : CurveDifferentialChart W) :
    Ideal.span (Set.range c.generators) = RingHom.ker (curvePullback W).toRingHom :=
  c.ideal_eq.symm.trans (curvePullback_ker c.isAffine).symm

private def curveChartQuotientEquiv {W : ambientXL.Opens} (c : CurveDifferentialChart W) :
    (Sec normalBase W ⧸ Ideal.span (Set.range c.generators)) ≃ₐ[GenericField]
      Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W) :=
  quotientAlgebraEquiv (curvePullback W) (Ideal.span (Set.range c.generators))
    (curveChart_kernel_eq c) (curvePullback_surjective c.isAffine)

private theorem curveChartQuotientEquiv_symm_apply {W : ambientXL.Opens}
    (c : CurveDifferentialChart W) (x : Sec normalBase W) :
    (curveChartQuotientEquiv c).symm (curvePullback W x) =
      Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range c.generators)) x :=
  quotientAlgebraEquiv_symm_comp (curvePullback W) (Ideal.span (Set.range c.generators))
    (curveChart_kernel_eq c) (curvePullback_surjective c.isAffine) x

private theorem curvePullback_forms_res {W T : ambientXL.Opens} (h : T ≤ W)
    (a : ℕ) (ω : deRhamSec normalBase W a) :
    deRhamSecRes (iC ≫ normalBase) (iC.preimage_mono h) a
        (deRhamMap (curvePullback W) a ω) =
      deRhamMap (curvePullback T) a (deRhamSecRes normalBase h a ω) :=
  deRhamSecRes_secPullback (f := iC) rfl h (iC.preimage_mono h) le_rfl le_rfl a ω

private theorem curveChart_span_eq {W : ambientXL.Opens} (c d : CurveDifferentialChart W) :
    Ideal.span (Set.range c.generators) = Ideal.span (Set.range d.generators) :=
  c.ideal_eq.symm.trans d.ideal_eq

attribute [local irreducible] Sec Sec.commRing Sec.algebra curvePullback curveChartQuotientEquiv
attribute [local irreducible] QcrGysinBTGlobalCurveGysin.coherentRes QcrGysinBTGlobalCurveGysin.coherentD QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo QcrGysinBTGlobalOuterConcentrated.positiveCoherentChartMap

private theorem curveChartComplement {W : ambientXL.Opens} (c : CurveDifferentialChart W) :
    W ⊓ U_C = ⨆ i, basicOpenFam normalBase c.generators i :=
  (inf_comm W U_C).trans
    (curveComplement_eq_basicOpenSup_of_span W c.isAffine c.generators c.ideal_eq)

/-- Positive coherent coefficients from actual forms on the curve chart. -/
def curveChartNormalMap {W : ambientXL.Opens} (c : CurveDifferentialChart W) (a : ℕ) :
    deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a →ₗ[GenericField]
      coherentTwo normalBase CW.toAmbient (3 + a) W :=
  chartMapFromEquiv normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
    CW.toAmbient_iSup c.generators (curveChartComplement c) (curveChartQuotientEquiv c).symm a

attribute [local irreducible] curveChartNormalMap

private theorem curveChartNormalMap_lift {W : ambientXL.Opens}
    (c : CurveDifferentialChart W) (a : ℕ) (ω : deRhamSec normalBase W a) :
    curveChartNormalMap c a (deRhamMap (curvePullback W) a ω) =
      positiveCoherentChartMap normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup c.generators (curveChartComplement c) a
          (deRhamMap (Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range c.generators))) a ω) := by
  unfold curveChartNormalMap
  exact chartMapFromEquiv_lift normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
    CW.toAmbient_iSup c.generators (curveChartComplement c) (curveChartQuotientEquiv c).symm
    (curvePullback W) (curveChartQuotientEquiv_symm_apply c) a ω

/-- The actual curve-chart map commutes strictly with exterior differentiation. -/
theorem curveChartNormalMap_diff {W : ambientXL.Opens} (c : CurveDifferentialChart W)
    (a : ℕ) (η : deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a) :
    coherentD normalBase CW.toAmbient (3 + a) W (curveChartNormalMap c a η) =
      curveChartNormalMap c (a + 1) (deRhamDiff GenericField (Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W)) a η) := by
  unfold curveChartNormalMap
  exact (positiveCoherentChartMap_diff normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
    CW.toAmbient_iSup c.generators (curveChartComplement c) a
    (deRhamMap (curveChartQuotientEquiv c).symm.toAlgHom a η)).trans
    (congrArg (positiveCoherentChartMap normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
      CW.toAmbient_iSup c.generators (curveChartComplement c) (a + 1))
      (deRhamMap_diff (curveChartQuotientEquiv c).symm.toAlgHom a η).symm)

/-- All choices of regular equations for the same affine curve open agree. -/
theorem curveChartNormalMap_eq (hmat : AmbientMatrixInvariant) {W : ambientXL.Opens}
    (c d : CurveDifferentialChart W) (a : ℕ) :
    curveChartNormalMap d a = curveChartNormalMap c a := by
  apply LinearMap.ext
  intro η
  refine eq_of_lifts (deRhamMap (curvePullback W) a)
    (QcrGysinBTCoherentGysinClose.deRhamMap_surjective (curvePullback W)
      (curvePullback_surjective c.isAffine) a)
    (curveChartNormalMap d a) (curveChartNormalMap c a) ?_ η
  intro ω
  have he := positiveCoherentNormalMap_eq_of_span_eq normalBase CW.toAmbient CW.toAmbient_isAffine
    c.isAffine CW.toAmbient_iSup hmat c.generators d.generators
    (curveChartComplement c) (curveChartComplement d) (curveChart_span_eq c d)
    (curveChart_generators_regular d) a
    (deRhamMap (Ideal.Quotient.mkₐ GenericField (Ideal.span (Set.range c.generators))) a ω)
  have hq := congrArg (positiveCoherentChartMap normalBase CW.toAmbient CW.toAmbient_isAffine d.isAffine
    CW.toAmbient_iSup d.generators (curveChartComplement d) a)
      (quotientForms_eq (curveChart_span_eq c d) a ω)
  exact (curveChartNormalMap_lift d a ω).trans
    (hq.symm.trans (he.trans (curveChartNormalMap_lift c a ω).symm))

/-- Restriction is independent of the equations chosen on the smaller chart. -/
theorem curveChartNormalMap_restrict (hmat : AmbientMatrixInvariant)
    {W T : ambientXL.Opens} (c : CurveDifferentialChart W) (d : CurveDifferentialChart T)
    (h : T ≤ W) (a : ℕ) (η : deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a) :
    curveChartNormalMap d a (deRhamSecRes (iC ≫ normalBase) (iC.preimage_mono h) a η) =
      coherentRes normalBase CW.toAmbient (3 + a) h (curveChartNormalMap c a η) :=
  eq_of_lifts (deRhamMap (curvePullback W) a)
    (QcrGysinBTCoherentGysinClose.deRhamMap_surjective (curvePullback W)
      (curvePullback_surjective c.isAffine) a)
    (fun z ↦ curveChartNormalMap d a (deRhamSecRes (iC ≫ normalBase) (iC.preimage_mono h) a z))
    (fun z ↦ coherentRes normalBase CW.toAmbient (3 + a) h (curveChartNormalMap c a z))
    (fun ω ↦
      let r := curveChart_restrict c d.isAffine h
      (LinearMap.congr_fun (curveChartNormalMap_eq hmat r d a) _).trans
        ((congrArg (curveChartNormalMap r a) (curvePullback_forms_res h a ω)).trans
          ((curveChartNormalMap_lift r a _).trans
            ((chartLift_restrict_equations normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
              CW.toAmbient_iSup c.generators (curveChartComplement c) d.isAffine h
              r.generators (curveChartComplement r) rfl a ω).trans
              (congrArg (coherentRes normalBase CW.toAmbient (3 + a) h)
                (curveChartNormalMap_lift c a ω).symm))))) η

private theorem curveChartNormalMap_unit {W : ambientXL.Opens} (c : CurveDifferentialChart W) :
    curveChartNormalMap c 0 (deRhamOne (K := GenericField)) =
      positiveCoherentChartMap normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine CW.toAmbient_iSup
        c.generators (curveChartComplement c) 0 (deRhamOne (K := GenericField)) := by
  unfold curveChartNormalMap
  exact congrArg (positiveCoherentChartMap normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
    CW.toAmbient_iSup c.generators (curveChartComplement c) 0)
    (QcrGysinBTCoherentRowCompat.deRhamMap_one (curveChartQuotientEquiv c).symm.toAlgHom)

/-- Choose coefficients only where an affine regular curve chart exists.
The restriction law below is asserted on the regular-data domain. -/
def positiveCoherentNormalMap (W : ambientXL.Opens) (a : ℕ) :
    deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a →ₗ[GenericField]
      coherentTwo normalBase CW.toAmbient (3 + a) W :=
  by
    classical
    exact if hc : Nonempty (CurveDifferentialChart W) then curveChartNormalMap hc.some a else 0

/-- The chosen coefficient is the positive map of every regular chart. -/
theorem positiveCoherentNormalMap_eq_chart (hmat : AmbientMatrixInvariant)
    {W : ambientXL.Opens} (c : CurveDifferentialChart W) (a : ℕ) :
    positiveCoherentNormalMap W a = curveChartNormalMap c a := by
  classical
  unfold positiveCoherentNormalMap
  exact (dite_eq_left (show Nonempty (CurveDifferentialChart W) from ⟨c⟩)).trans
    (curveChartNormalMap_eq hmat c _ a)

/-- Derivatives commute even before restricting to the regular-data domain. -/
theorem positiveCoherentNormalMap_diff (W : ambientXL.Opens) (a : ℕ)
    (η : deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a) :
    coherentD normalBase CW.toAmbient (3 + a) W (positiveCoherentNormalMap W a η) =
      positiveCoherentNormalMap W (a + 1) (deRhamDiff GenericField (Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W)) a η) := by
  classical
  unfold positiveCoherentNormalMap
  by_cases hc : Nonempty (CurveDifferentialChart W)
  · rw [dite_eq_left hc, dite_eq_left hc]
    exact curveChartNormalMap_diff hc.some a η
  · rw [dite_eq_right hc, dite_eq_right hc]
    exact map_zero _

private theorem chart_nonempty_of_regularData {W : ambientXL.Opens} (hW : IsAffineOpen W)
    (hD : RegularData W hW) (h : ¬ W ≤ U_C) : Nonempty (CurveDifferentialChart W) := by
  rcases hD with he | ⟨t, _, ht, _, hb⟩
  · exact (h he).elim
  · exact ⟨⟨hW, t, ht, hb⟩⟩

/-- Strict restrictions are needed only between affine regular-data opens. -/
theorem positiveCoherentNormalMap_restrict (hmat : AmbientMatrixInvariant)
    {W T : ambientXL.Opens} (hW : IsAffineOpen W) (hT : IsAffineOpen T)
    (hDW : RegularData W hW) (hDT : RegularData T hT) (h : T ≤ W) (a : ℕ)
    (η : deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a) :
    positiveCoherentNormalMap T a (deRhamSecRes (iC ≫ normalBase) (iC.preimage_mono h) a η) =
      coherentRes normalBase CW.toAmbient (3 + a) h (positiveCoherentNormalMap W a η) := by
  by_cases hc : T ≤ U_C
  · exact (ambientCoherentTwo_eq_zero_of_le (3 + a) hT hc _).trans
      (ambientCoherentTwo_eq_zero_of_le (3 + a) hT hc _).symm
  · let c := (chart_nonempty_of_regularData hW hDW (fun he ↦ hc (h.trans he))).some
    let d := (chart_nonempty_of_regularData hT hDT hc).some
    exact (LinearMap.congr_fun (positiveCoherentNormalMap_eq_chart hmat d a) _).trans
      ((curveChartNormalMap_restrict hmat c d h a η).trans
        (congrArg (coherentRes normalBase CW.toAmbient (3 + a) h)
          (LinearMap.congr_fun (positiveCoherentNormalMap_eq_chart hmat c a) η).symm))

end CurveMaps

section Intersections

attribute [local irreducible] QcrGysinBTGlobalCurveGysin.coherentRes QcrGysinBTGlobalCurveGysin.coherentD

variable {K : Type} [CommRing K] {X Z : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (iZ : Z ⟶ X)

/-- A family of maps with its two compatibility laws. -/
structure NormalMapData (M : Type) (d r : M → Prop) where
  map : M
  diff : d map
  res : r map

/-- Strict data only on intersections, for two complexes of section modules. -/
abbrev IntersectionSectionData (A B : SectionsComplex K X) {k : ℕ} (W : Fin k → X.Opens) :=
  NormalMapData
    (∀ a b (α : Fin (b + 1) → Fin k),
      (A.sections a).obj (opensInter W α) →ₗ[K] (B.sections a).obj (opensInter W α))
    (fun map ↦ ∀ a b α η,
      B.d a (opensInter W α) (map a b α η) = map (a + 1) b α (A.d a _ η))
    (fun map ↦ ∀ a b c α β (h : opensInter W β ≤ opensInter W α) η,
      map a c β ((A.sections a).res h η) = (B.sections a).res h (map a b α η))

namespace IntersectionSectionData

variable {A B : SectionsComplex K X} {k : ℕ} {W : Fin k → X.Opens}
variable (D : IntersectionSectionData A B W)

/-- The sectionwise strict map induces a strict outer bicomplex map. -/
def outerBicomplexMap : KBicomplexHom (A.outer W) (B.outer W) where
  map a b := LinearMap.pi fun α ↦ (D.map a b α).comp (LinearMap.proj α)
  commH a b x := funext fun α ↦ (D.diff a b α (x α)).symm
  commV a b x := funext fun α ↦
    map_sum_zsmul Finset.univ (D.map a (b + 1) α) (fun i : Fin (b + 2) ↦ (-1 : ℤ) ^ i.val)
      (fun i ↦ (A.sections a).res (opensInter_le_face W α i) (x (α ∘ i.succAbove)))
      (fun i ↦ (B.sections a).res (opensInter_le_face W α i) (D.map a b (α ∘ i.succAbove) (x (α ∘ i.succAbove))))
      (fun i ↦ D.res a b (b + 1) (α ∘ i.succAbove) α (opensInter_le_face W α i) (x (α ∘ i.succAbove)))

def Compatible {l : ℕ} {T : Fin l → X.Opens} (E : IntersectionSectionData A B T)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) : Prop :=
  ∀ a b (α : Fin (b + 1) → Fin l) η,
    E.map a b α ((A.sections a).res (refinementInter W T ρ hρ α) η) =
      (B.sections a).res (refinementInter W T ρ hρ α) (D.map a b (ρ ∘ α) η)

private theorem outer_natural {l : ℕ} {T : Fin l → X.Opens} (E : IntersectionSectionData A B T)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) (hc : D.Compatible E ρ hρ) :
    (B.outerRefinement W T ρ hρ).totMap.comp D.outerBicomplexMap.totMap =
      E.outerBicomplexMap.totMap.comp (A.outerRefinement W T ρ hρ).totMap :=
  KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun x ↦ funext fun a ↦ funext fun b ↦ funext fun e ↦ funext fun α ↦
        (hc a b α (x a b e (ρ ∘ α))).symm

end IntersectionSectionData

/-- Normal data is required only on the intersections of this family. -/
abbrev IntersectionNormalData {k : ℕ} (W : Fin k → X.Opens) :=
  IntersectionSectionData (sourceSectionsComplex s iZ) (normalTarget s V) W

attribute [local irreducible] augCoherentEquiv rowD

/-- Insert a normal coefficient in internal degree `a+6`. -/
def coherentRowSlot (W : X.Opens) (a : ℕ) :
    coherentTwo s V (3 + a) W →ₗ[K]
      (cohomologyRow (augFixedBicomplex s V W) 3).totObj (6 + a) :=
  (rowInsert (augFixedBicomplex s V W) (3 + a) (6 + a) (by omega)).comp
    (augCoherentEquiv s V (3 + a) W).symm.toLinearMap

private theorem coherentRowSlot_diff (W : X.Opens) (a : ℕ)
    (x : coherentTwo s V (3 + a) W) :
    (cohomologyRow (augFixedBicomplex s V W) 3).totD (6 + a) (coherentRowSlot s V W a x) =
      coherentRowSlot s V W (a + 1) (coherentD s V (3 + a) W x) := by
  have hx := linearEquiv_inverse_natural
    (augCoherentEquiv s V (3 + a) W) (augCoherentEquiv s V (3 + a + 1) W)
    (rowD (augFixedBicomplex s V W) 3 (3 + a)) (coherentD s V (3 + a) W)
    (augCoherentEquiv_derivative s V (3 + a) W) x
  exact (rowInsert_diff (augFixedBicomplex s V W) (3 + a) (6 + a) (Nat.add_right_comm 3 a 3)
    ((augCoherentEquiv s V (3 + a) W).symm x)).trans
    (congrArg (rowInsert (augFixedBicomplex s V W) (3 + a + 1) (6 + a + 1) (Nat.add_right_comm 3 (a + 1) 3)) hx)

private theorem coherentRowSlot_res (a : ℕ) {W T : X.Opens} (h : T ≤ W)
    (x : coherentTwo s V (3 + a) W) :
    (cohomologyRowMap (augFixedBicomplexRes s V h) 3).totMap.f (6 + a)
        (coherentRowSlot s V W a x) =
      coherentRowSlot s V T a (coherentRes s V (3 + a) h x) := by
  have hx := linearEquiv_inverse_natural
    (augCoherentEquiv s V (3 + a) W) (augCoherentEquiv s V (3 + a) T)
    (((augFixedBicomplexRes s V h).colMap (3 + a)).mapH 3) (coherentRes s V (3 + a) h)
    (augCoherentEquiv_restrict s V (3 + a) h) x
  exact (rowInsert_natural (augFixedBicomplexRes s V h) (3 + a) (6 + a) (Nat.add_right_comm 3 a 3)
    ((augCoherentEquiv s V (3 + a) W).symm x)).trans
    (congrArg (rowInsert (augFixedBicomplex s V T) (3 + a) (6 + a) (Nat.add_right_comm 3 a 3)) hx)

namespace IntersectionNormalData

variable {s V iZ} {k : ℕ} {W : Fin k → X.Opens} (D : IntersectionNormalData s V iZ W)

abbrev rowSlot (a b : ℕ) (α : Fin (b + 1) → Fin k) := D.map a b α

abbrev outerBicomplexMap := IntersectionSectionData.outerBicomplexMap D

end IntersectionNormalData

/-- Degree-six outer normal map assembled without a normal family on all opens. -/
def intersectionOuterNormalChainMap {k : ℕ} {W : Fin k → X.Opens}
    (D : IntersectionNormalData s V iZ W) :
    KChainMap (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i)).tot
      (QcrGysinBTHodge.shiftComplex (outerSupportedRow s V W) 6) :=
  (QcrGysinBTHodge.shiftRowIncl (((augSections s V).row 3).total.outer W) 6).comp
    ((normalTargetOuter s V W).totMap.comp
      (D.outerBicomplexMap.totMap.comp (sourceFamilyComparison s iZ W).totMap))

end Intersections

section Refinements

attribute [local irreducible] QcrGysinBTGlobalCurveGysin.coherentRes QcrGysinBTGlobalCurveGysin.coherentD

variable {K : Type} [CommRing K]

/-- Shift a chain map using the frozen unsigned differential convention. -/
def shiftChainMap {A B : KComplex K} (f : KChainMap A B) (k : ℕ) :
    KChainMap (shiftComplex A k) (shiftComplex B k) where
  f n := f.f (n + k)
  comm n := LinearMap.ext fun x ↦ by
    change A.obj (n + k) at x
    change B.objEq _ (B.d (n + k) (f.f (n + k) x)) =
      f.f ((n + 1) + k) (A.objEq _ (A.d (n + k) x))
    rw [KComplex.chainMap_objEq, f.comm_apply]

/-- Extension from a truncated row is natural before taking cohomology. -/
theorem shiftRowIncl_natural {B C : KBicomplex K} (f : KBicomplexHom B C) (k : ℕ) :
    (shiftChainMap f.totMap k).comp (shiftRowIncl B k) =
      (shiftRowIncl C k).comp (f.shiftRow k).totMap :=
  KChainMap.ext fun z ↦ match z with
    | .negSucc _ => LinearMap.ext fun _ ↦ map_zero _
    | .ofNat n => LinearMap.ext fun x ↦ funext fun p ↦ funext fun q ↦ funext fun h ↦ by
        by_cases hp : k ≤ p
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
          exact (congrArg (f.map (k + r) q) (shiftRowInclFun_add B k n x r q h)).trans
            (shiftRowInclFun_add C k n ((f.shiftRow k).totMap.f n x) r q h).symm
        · exact (congrArg (f.map p q) (shiftRowInclFun_of_lt B k n x p q h hp)).trans
            ((map_zero (f.map p q)).trans
              (shiftRowInclFun_of_lt C k n ((f.shiftRow k).totMap.f n x) p q h hp).symm)

variable {X Z : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
variable {m : ℕ} (V : Fin m → X.Opens) (iZ : Z ⟶ X)

/-- Indexed restriction on the source family, without an affineness assumption. -/
def sourceFamilyRestriction {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    KBicomplexHom (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))
      (familyBicomplex (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ T i)) where
  map a b := QcrGysinBTGlobalSupportEnlarge.familyCechRestriction (iZ ≫ s) _ _ ρ
    (fun i ↦ iZ.preimage_mono (hρ i)) a b
  commH a _ x := funext fun α ↦ deRhamMap_diff _ a (x (ρ ∘ α))
  commV a b x := (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction_diff
    (iZ ≫ s) _ _ ρ (fun i ↦ iZ.preimage_mono (hρ i)) a b x).symm

theorem sourceFamilyComparison_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (sourceFamilyComparison s iZ T).totMap.comp
        (sourceFamilyRestriction s iZ W T ρ hρ).totMap =
      ((sourceSectionsComplex s iZ).outerRefinement W T ρ hρ).totMap.comp
        (sourceFamilyComparison s iZ W).totMap :=
  KChainMap.ext fun n ↦ match n with
    | .negSucc _ => rfl
    | .ofNat _ => LinearMap.ext fun x ↦ funext fun a ↦ funext fun b ↦ funext fun h ↦ funext fun α ↦
        (deRhamSecRes_comp_apply (iZ ≫ s) _ _ a (x a b h (ρ ∘ α))).trans
          (deRhamSecRes_comp_apply (iZ ≫ s) _ _ a (x a b h (ρ ∘ α))).symm

private theorem normalTargetOuter_natural {k l : ℕ} (W : Fin k → X.Opens)
    (T : Fin l → X.Opens) (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (((((augSections s V).row 3).total.outerRefinement W T ρ hρ).shiftRow 6).totMap).comp
        (normalTargetOuter s V W).totMap =
      (normalTargetOuter s V T).totMap.comp
        ((normalTarget s V).outerRefinement W T ρ hρ).totMap :=
  KChainMap.ext fun n ↦ match n with | .ofNat _ => rfl | .negSucc _ => rfl

namespace IntersectionNormalData

variable {s V iZ} {k l : ℕ} {W : Fin k → X.Opens} {T : Fin l → X.Opens}
variable (D : IntersectionNormalData s V iZ W) (E : IntersectionNormalData s V iZ T)

/-- Compatibility is checked just on pairs of intersections in the refinement. -/
abbrev Compatible (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) : Prop :=
  IntersectionSectionData.Compatible D E ρ hρ

end IntersectionNormalData

/-- The degree-six normal maps commute strictly with indexed refinements. -/
theorem intersectionOuterNormalChainMap_natural {k l : ℕ}
    {W : Fin k → X.Opens} {T : Fin l → X.Opens}
    (D : IntersectionNormalData s V iZ W) (E : IntersectionNormalData s V iZ T)
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) (hc : D.Compatible E ρ hρ) :
    (shiftChainMap ((((augSections s V).row 3).total.outerRefinement W T ρ hρ).totMap) 6).comp
      (intersectionOuterNormalChainMap s V iZ D) =
        (intersectionOuterNormalChainMap s V iZ E).comp
          (sourceFamilyRestriction s iZ W T ρ hρ).totMap := by
  dsimp only [intersectionOuterNormalChainMap]
  rw [← KChainMap.comp_assoc, ← KChainMap.comp_assoc, ← KChainMap.comp_assoc,
    shiftRowIncl_natural]
  rw [KChainMap.comp_assoc (shiftRowIncl (((augSections s V).row 3).total.outer T) 6),
    normalTargetOuter_natural]
  simp only [KChainMap.comp_assoc]
  apply congrArg (fun f ↦ (shiftRowIncl (((augSections s V).row 3).total.outer T) 6).comp
    ((normalTargetOuter s V T).totMap.comp f))
  rw [← KChainMap.comp_assoc, IntersectionSectionData.outer_natural D E ρ hρ hc, KChainMap.comp_assoc,
    ← sourceFamilyComparison_natural]

end Refinements

private def normalRowMap (W : ambientXL.Opens) (a : ℕ) :=
  (coherentRowSlot normalBase CW.toAmbient W a).comp (positiveCoherentNormalMap W a)

private theorem normalRowMap_diff (W : ambientXL.Opens) (a : ℕ)
    (η : deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a) :
    (cohomologyRow (augFixedBicomplex normalBase CW.toAmbient W) 3).totD (6 + a)
      (normalRowMap W a η) =
        normalRowMap W (a + 1) (deRhamDiff GenericField (Sec (iC ≫ normalBase) (iC ⁻¹ᵁ W)) a η) := by
  have hd := coherentRowSlot_diff normalBase CW.toAmbient W a (positiveCoherentNormalMap W a η)
  have hc := congrArg (coherentRowSlot normalBase CW.toAmbient W (a + 1))
    (positiveCoherentNormalMap_diff W a η)
  exact hd.trans hc

private theorem normalRowMap_restrict (hmat : AmbientMatrixInvariant)
    {W T : ambientXL.Opens} (hW : IsAffineOpen W) (hT : IsAffineOpen T)
    (hDW : RegularData W hW) (hDT : RegularData T hT) (h : T ≤ W) (a : ℕ)
    (η : deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ W) a) :
    normalRowMap T a (deRhamSecRes (iC ≫ normalBase) (iC.preimage_mono h) a η) =
      (cohomologyRowMap (augFixedBicomplexRes normalBase CW.toAmbient h) 3).totMap.f (6 + a)
        (normalRowMap W a η) := by
  have hr := positiveCoherentNormalMap_restrict hmat hW hT hDW hDT h a η
  have hs := coherentRowSlot_res normalBase CW.toAmbient a h (positiveCoherentNormalMap W a η)
  exact (congrArg (coherentRowSlot normalBase CW.toAmbient T a) hr).trans hs.symm

/-- The regular-data trichotomy supplies the intersection data on any family. -/
def regularIntersectionNormalData (hmat : AmbientMatrixInvariant) {k : ℕ}
    (W : Fin k → ambientXL.Opens)
    (hW : ∀ b (α : Fin (b + 1) → Fin k), IsAffineOpen (opensInter W α))
    (hD : ∀ b α, RegularData (opensInter W α) (hW b α)) :
    IntersectionNormalData normalBase CW.toAmbient iC W where
  map a _b α := normalRowMap (opensInter W α) a
  diff a _b α η := normalRowMap_diff (opensInter W α) a η
  res a b c α β h η := normalRowMap_restrict hmat
    (hW b α) (hW c β) (hD b α) (hD c β) h a η

/-- The same chosen coefficients are compatible with every indexed refinement. -/
theorem regularIntersectionNormalData_compatible (hmat : AmbientMatrixInvariant)
    {k l : ℕ} (W : Fin k → ambientXL.Opens) (T : Fin l → ambientXL.Opens)
    (hW : ∀ b (α : Fin (b + 1) → Fin k), IsAffineOpen (opensInter W α))
    (hT : ∀ b (α : Fin (b + 1) → Fin l), IsAffineOpen (opensInter T α))
    (hDW : ∀ b α, RegularData (opensInter W α) (hW b α))
    (hDT : ∀ b α, RegularData (opensInter T α) (hT b α))
    (ρ : Fin l → Fin k) (hρ : ∀ i, T i ≤ W (ρ i)) :
    (regularIntersectionNormalData hmat W hW hDW).Compatible
      (regularIntersectionNormalData hmat T hT hDT) ρ hρ := by
  intro a b α η
  exact normalRowMap_restrict hmat (hW b (ρ ∘ α)) (hT b α)
    (hDW b (ρ ∘ α)) (hDT b α) (refinementInter W T ρ hρ α) a η

/-- All intersections of the original incidence cover. -/
def curveIntersectionNormalData (hmat : AmbientMatrixInvariant) :
    IntersectionNormalData normalBase CW.toAmbient iC curveCover.open_ :=
  regularIntersectionNormalData hmat curveCover.open_
    (fun _ α ↦ curveCover.inter_isAffine α) (fun _ α ↦ curveCover_inter_regular_data α)

/-- All intersections at each of the four projection vertices. -/
def mvIntersectionNormalData (hmat : AmbientMatrixInvariant) (v : Vertex) :
    IntersectionNormalData normalBase CW.toAmbient iC (restrictedFamily v) :=
  regularIntersectionNormalData hmat (restrictedFamily v)
    (fun _ α ↦ restrictedInter_isAffine v α) (fun _ α ↦ restrictedInter_regular_data v α)

/-- Strict normal map for the original incidence cover. -/
def curveOuterNormalMap (hmat : AmbientMatrixInvariant) :
    KChainMap (familyBicomplex (iC ≫ normalBase) (fun i ↦ iC ⁻¹ᵁ curveCover.open_ i)).tot
      (shiftComplex (outerSupportedRow normalBase CW.toAmbient curveCover.open_) 6) :=
  intersectionOuterNormalChainMap normalBase CW.toAmbient iC (curveIntersectionNormalData hmat)

/-- Uniform strict normal map on the projection square. -/
def mvOuterNormalMap (hmat : AmbientMatrixInvariant) (v : Vertex) :
    KChainMap (familyBicomplex (iC ≫ normalBase) (fun i ↦ iC ⁻¹ᵁ restrictedFamily v i)).tot
      (shiftComplex (outerSupportedRow normalBase CW.toAmbient (restrictedFamily v)) 6) :=
  intersectionOuterNormalChainMap normalBase CW.toAmbient iC (mvIntersectionNormalData hmat v)

abbrev mvUnionOuterNormalMap (hmat : AmbientMatrixInvariant) := mvOuterNormalMap hmat .union
abbrev mvOpen0OuterNormalMap (hmat : AmbientMatrixInvariant) := mvOuterNormalMap hmat .left
abbrev mvOpen1OuterNormalMap (hmat : AmbientMatrixInvariant) := mvOuterNormalMap hmat .right
abbrev mvOverlapOuterNormalMap (hmat : AmbientMatrixInvariant) := mvOuterNormalMap hmat .overlap

/-- Every edge of the four-vertex MV square commutes before taking cohomology. -/
theorem mvOuterNormalMap_natural (hmat : AmbientMatrixInvariant) {v w : Vertex}
    (h : vertexOpen w ≤ vertexOpen v) :
    (shiftChainMap ((((augSections normalBase CW.toAmbient).row 3).total.outerRefinement
      (restrictedFamily v) (restrictedFamily w) id (restrictedFamily_refinement h)).totMap) 6).comp
        (mvOuterNormalMap hmat v) =
      (mvOuterNormalMap hmat w).comp
        (sourceFamilyRestriction normalBase iC (restrictedFamily v) (restrictedFamily w)
          id (restrictedFamily_refinement h)).totMap :=
  intersectionOuterNormalChainMap_natural normalBase CW.toAmbient iC
    (mvIntersectionNormalData hmat v) (mvIntersectionNormalData hmat w)
    id (restrictedFamily_refinement h)
    (regularIntersectionNormalData_compatible hmat _ _ _ _ _ _ id (restrictedFamily_refinement h))

/-- The four projection vertices, expressed as actual strict chain-map squares. -/
def MVNormalSquare (hmat : AmbientMatrixInvariant) (v w : Vertex)
    (h : vertexOpen w ≤ vertexOpen v) : Prop :=
  (shiftChainMap ((((augSections normalBase CW.toAmbient).row 3).total.outerRefinement
    (restrictedFamily v) (restrictedFamily w) id (restrictedFamily_refinement h)).totMap) 6).comp
      (mvOuterNormalMap hmat v) =
    (mvOuterNormalMap hmat w).comp
      (sourceFamilyRestriction normalBase iC (restrictedFamily v) (restrictedFamily w)
        id (restrictedFamily_refinement h)).totMap

theorem mvUnionOpen0_comm (hmat : AmbientMatrixInvariant) :
    MVNormalSquare hmat .union .left le_sup_left := mvOuterNormalMap_natural hmat le_sup_left

theorem mvUnionOpen1_comm (hmat : AmbientMatrixInvariant) :
    MVNormalSquare hmat .union .right le_sup_right := mvOuterNormalMap_natural hmat le_sup_right

theorem mvOpen0Overlap_comm (hmat : AmbientMatrixInvariant) :
    MVNormalSquare hmat .left .overlap inf_le_left := mvOuterNormalMap_natural hmat inf_le_left

theorem mvOpen1Overlap_comm (hmat : AmbientMatrixInvariant) :
    MVNormalSquare hmat .right .overlap inf_le_right := mvOuterNormalMap_natural hmat inf_le_right

section UnitsAndSigns

open QcrGysinBTCoherentRowCompat

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
variable (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U)
variable (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)

/-- The positive unit cochain in the retained row on an arbitrary affine chart. -/
def positiveCoherentUnitCochainOn :
    (cohomologyRow (augFixedBicomplex s V W) 3).totObj 6 :=
  coherentRowSlot s V W 0
    (positiveCoherentChartMap s V hV hW hcov t ht 0 (deRhamOne (K := K)))

/-- At the top open this is exactly the frozen positive unit representative. -/
theorem positiveCoherentUnitCochainOn_top (hTop : IsAffineOpen (⊤ : X.Opens))
    (t₀ : Fin 3 → Sec s ⊤) (ht₀ : ⊤ ⊓ U = ⨆ i, basicOpenFam s t₀ i) :
    positiveCoherentUnitCochainOn s V hV hTop hcov t₀ ht₀ =
      positiveCoherentUnitCochain s V hV hTop hcov t₀ ht₀ := by
  funext p c h e
  obtain ⟨rfl⟩ := e
  have hp : p = 3 := Nat.add_right_cancel h.down
  subst p
  exact positiveCoherentChartMap_one s V hV hcov hTop t₀ ht₀

/-- Normal, Čech cup, and fiber-transport signs multiply to positive one. -/
theorem positiveRightCupSign (a : ℕ) :
    (-1 : ℤ) ^ (3 * a) * (-1 : ℤ) ^ (2 * a) * (-1 : ℤ) ^ a = 1 := by
  have he : 3 * a + 2 * a + a = 2 * (3 * a) := by omega
  exact (congrArg (· * (-1 : ℤ) ^ a) (pow_add (-1 : ℤ) (3 * a) (2 * a)).symm).trans
    ((pow_add (-1 : ℤ) (3 * a + 2 * a) a).symm.trans
      ((congrArg ((-1 : ℤ) ^ ·) he).trans ((pow_mul (-1 : ℤ) 2 (3 * a)).trans (one_pow _))))

omit [CharZero K] in
/-- The negation of the frozen projection-sign formula at retained degree two. -/
theorem positiveProjectionSign (q : ℕ) : -((-1 : Kˣ) ^ (2 * (3 * q) + 1)) = 1 := by
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_neg]

/-- The actual chart projection law, with both totalization signs included. -/
theorem positiveCoherentChartMap_fiber_cup_right (a : ℕ) (ω : deRhamSec s W a) :
    (-1 : ℤ) ^ (2 * a) • ((-1 : ℤ) ^ a •
      positiveCoherentChartMap s V hV hW hcov t ht a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω)) =
      coherentRightWedge s V W 3 a ω
        (positiveCoherentChartMap s V hV hW hcov t ht 0 (deRhamOne (K := K))) :=
  zsmul_cancel₂ ((-1 : ℤ) ^ (2 * a)) ((-1 : ℤ) ^ a) ((-1 : ℤ) ^ (3 * a))
    ((mul_comm _ _).trans ((mul_assoc _ _ _).symm.trans (positiveRightCupSign a)))
    (positiveCoherentChartMap_projection s V hV hW hcov t ht a ω)

/-- In the augmented support row the cup sign is `(-1)^(a*3)`. -/
theorem positiveAugmentedCupSign (a : ℕ) :
    (-1 : ℤ) ^ (3 * a) * (-1 : ℤ) ^ (a * 3) = 1 := by
  have he : 3 * a + a * 3 = 2 * (3 * a) := by omega
  exact (pow_add (-1 : ℤ) (3 * a) (a * 3)).symm.trans
    ((congrArg ((-1 : ℤ) ^ ·) he).trans ((pow_mul (-1 : ℤ) 2 (3 * a)).trans (one_pow _)))

/-- Right cup in the retained augmented row has exact positive sign. -/
theorem positiveCoherentChartMap_cup_right (a : ℕ) (ω : deRhamSec s W a) :
    (-1 : ℤ) ^ (a * 3) • positiveCoherentChartMap s V hV hW hcov t ht a
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) a ω) =
      coherentRightWedge s V W 3 a ω
        (positiveCoherentChartMap s V hV hW hcov t ht 0 (deRhamOne (K := K))) :=
  zsmul_cancel₁ ((-1 : ℤ) ^ (a * 3)) ((-1 : ℤ) ^ (3 * a))
    ((mul_comm _ _).trans (positiveAugmentedCupSign a))
    (positiveCoherentChartMap_projection s V hV hW hcov t ht a ω)

end UnitsAndSigns

/-- On every regular intersection the image of one has the frozen positive unit coefficient. -/
theorem positiveCoherentNormalMap_one (hmat : AmbientMatrixInvariant)
    {W : ambientXL.Opens} (c : CurveDifferentialChart W) :
    coherentRowSlot normalBase CW.toAmbient W 0
      (positiveCoherentNormalMap W 0 (deRhamOne (K := GenericField))) =
        positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
          CW.toAmbient_iSup c.generators (curveChartComplement c) :=
  congrArg (coherentRowSlot normalBase CW.toAmbient W 0)
    ((LinearMap.congr_fun (positiveCoherentNormalMap_eq_chart hmat c 0) _).trans
      (curveChartNormalMap_unit c))

/-- The ordinary degree-zero unit on an indexed family. -/
def familyUnit {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {k : ℕ} (W : Fin k → X.Opens) :
    (familyBicomplex s W).totObj 0 := fun p q h ↦ by
  have hp : p = 0 := Nat.eq_zero_of_add_eq_zero_right h.down
  have hq : q = 0 := Nat.eq_zero_of_add_eq_zero_left h.down
  subst p q
  exact fun _ ↦ deRhamOne (K := K)

/-- Degree-zero units are evaluated chartwise by the intersection normal map. -/
theorem intersectionOuterNormalChainMap_one {K : Type} [Field K] {X Z : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens) (iZ : Z ⟶ X)
    {k : ℕ} {W : Fin k → X.Opens} (D : IntersectionNormalData s V iZ W)
    (α : Fin 1 → Fin k) :
    ((intersectionOuterNormalChainMap s V iZ D).f 0
      (familyUnit (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))) 6 0 ⟨rfl⟩ α =
        D.rowSlot 0 0 α (deRhamOne (K := K)) :=
  let y := (normalTargetOuter s V W).totMap.f 0
    (D.outerBicomplexMap.totMap.f 0 ((sourceFamilyComparison s iZ W).totMap.f 0
      (familyUnit (iZ ≫ s) (fun i ↦ iZ ⁻¹ᵁ W i))))
  (congrFun (shiftRowInclFun_add (((augSections s V).row 3).total.outer W) 6 0 y 0 0 ⟨rfl⟩) α).trans
    (congrArg (D.rowSlot 0 0 α)
      (QcrGysinBTCoherentRowCompat.deRhamMap_one (secRes (iZ ≫ s) (preimageInter iZ W α).ge)))

/-- The strict outer map sends one to the positive unit cochain on every regular cover open. -/
theorem curveOuterNormalMap_one (hmat : AmbientMatrixInvariant)
    (α : Fin 1 → Fin curveCover.m) (c : CurveDifferentialChart (opensInter curveCover.open_ α)) :
    ((curveOuterNormalMap hmat).f 0
      (familyUnit (iC ≫ normalBase) (fun i ↦ iC ⁻¹ᵁ curveCover.open_ i))) 6 0 ⟨rfl⟩ α =
        positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
          CW.toAmbient_iSup c.generators (curveChartComplement c) :=
  (intersectionOuterNormalChainMap_one normalBase CW.toAmbient iC
    (curveIntersectionNormalData hmat) α).trans (positiveCoherentNormalMap_one hmat c)

end QcrGysinBTGlobalOuterNormal

end

end

section

/-!
# Determinant descent and intersection normal data

The ordered fraction realization agrees with the frozen inverse coefficient
roof, discharging ambient matrix invariance. The curve and vertex records use
`IntersectionNormalData`; their strict MV squares and positive chart units are
unconditional. The supported construction agrees with `globalGysinFromData`
on every coherent record.

An extension to arbitrary opens, the global right-wedge record, and the
four-normal overlap chart comparison are not established in this module.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing QcrTraceFormInstance
open QcrTraceForm QcrGysinBT
open QcrGysinBTGlobalCurveGysin
open QcrGysinBTGlobalOuterNormal hiding
  deRhamMap deRhamSecRes coherentFractionEquiv coherentQuotient
  genFracToCoherentTwo positiveCoherentChartMap formsModule
open QcrGysinBTCurveCoverMV
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinCoherent
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTCoherentRow
open QcrGysinBTMonicFractions QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTCoherentRowSeal
open QcrGysinBTHodge
open QcrGysinBTGlobalOuterRoof QcrGysinBTGlobalOuterFiber
open QcrGysinBTGlobalOuterSupport QcrGysinBTGlobalOuterPrism
open scoped BigOperators

namespace QcrGysinBTGlobalNormalInst

attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local irreducible] coefficientCoverEquiv principalToCoherentTwo

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsMonoid {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommMonoid (deRhamModule K A p) :=
  (formsGroup (K := K) (A := A) p).toAddCommMonoid

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module K (deRhamModule K A p) := inferInstance

attribute [local instance 2000] formsGroup formsMonoid formsModule

@[instance_reducible] private def cohomologyGroup {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommGroup (C.H n) := inferInstance

@[instance_reducible] private def cohomologyMonoid {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : AddCommMonoid (C.H n) :=
  (cohomologyGroup C n).toAddCommMonoid

@[instance_reducible] private def cohomologyModule {K : Type} [CommRing K]
    (C : KComplex K) (n : ℤ) : Module K (C.H n) := inferInstance

@[instance_reducible] private def totalGroup {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommGroup (C.totObj n) := inferInstance

@[instance_reducible] private def totalMonoid {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : AddCommMonoid (C.totObj n) :=
  (totalGroup C n).toAddCommMonoid

@[instance_reducible] private def totalModule {K : Type} [CommRing K]
    (C : KBicomplex K) (n : ℕ) : Module K (C.totObj n) := inferInstance

attribute [local instance 2000] cohomologyGroup cohomologyMonoid cohomologyModule
  totalGroup totalMonoid totalModule

private theorem linearChoicePos {K A B : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    {P : Prop} [Decidable P] (F : P → A →ₗ[K] B) (h : P) (x : A) :
    (if hp : P then F hp else 0) x = F h x := by
  rw [dite_eq_left h]

private theorem linearChoiceNeg {K A B : Type} [CommRing K]
    [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    {P : Prop} [Decidable P] (F : P → A →ₗ[K] B) (h : ¬ P) (x : A) :
    (if hp : P then F hp else 0) x = 0 := by
  rw [dite_eq_right h]
  rfl

section Realization

variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) (t : Fin 3 → Sec s W) (p : ℕ)

private def orderedRaw : algCechDeRhamObj K t p 3 →ₗ[K] cechObj s (basicOpenFam s t) p 2 :=
  LinearMap.pi fun γ ↦
    if hγ : StrictMono γ then
      (deRhamMap (localizationToIntersection s hW t
        (OrderEmbedding.ofStrictMono γ hγ)).toAlgHom p).comp
          (LinearMap.proj (OrderEmbedding.ofStrictMono γ hγ))
    else 0

private def orderedTop (g : algCechDeRhamObj K t p 3) :
    cechObj s (basicOpenFam s t) p 2 :=
  ((3 : ℕ).factorial : K) • cechAltProj s (basicOpenFam s t) p 2 (orderedRaw s hW t p g)

private theorem orderedTop_ord (g : algCechDeRhamObj K t p 3)
    (α : Fin 3 ↪o Fin 3) :
    orderedTop s hW t p g α =
      deRhamMap (localizationToIntersection s hW t α).toAlgHom p (g α) := by
  change ((3 : ℕ).factorial : K) • (((3 : ℕ).factorial : K)⁻¹ •
    ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm (basicOpenFam s t) α τ).symm) p
        (orderedRaw s hW t p g (α ∘ τ))) = _
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3)),
    one_smul]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin 3)) ?_ ?_).trans ?_
  · intro τ _ hτ
    have hn : ¬ StrictMono ((α : Fin 3 → Fin 3) ∘ τ) := by
      intro h
      have hm : StrictMono (τ : Fin 3 → Fin 3) :=
        fun _ _ hij ↦ α.lt_iff_lt.mp (h hij)
      have he := ordEmb_fin_self_eq_refl (OrderEmbedding.ofStrictMono τ hm)
      exact hτ (Equiv.ext fun i ↦ congrArg (fun e : Fin 3 ↪o Fin 3 ↦ e i) he)
    have hz : orderedRaw s hW t p g (α ∘ τ) = 0 := by
      unfold orderedRaw
      exact linearChoiceNeg (K := K) (A := algCechDeRhamObj K t p 3)
        (B := deRhamSec s (opensInter (basicOpenFam s t) (α ∘ τ)) p)
        (fun hγ ↦ (deRhamMap (localizationToIntersection s hW t
          (OrderEmbedding.ofStrictMono (α ∘ τ) hγ)).toAlgHom p).comp
            (LinearMap.proj (OrderEmbedding.ofStrictMono (α ∘ τ) hγ))) hn g
    rw [hz, map_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim
  · simp only [map_one, Units.val_one, one_zsmul]
    change deRhamSecRes s (le_refl (opensInter (basicOpenFam s t) α)) p
      (orderedRaw s hW t p g α) = _
    rw [deRhamSecRes_id, LinearMap.id_apply]
    exact linearChoicePos (K := K) (A := algCechDeRhamObj K t p 3)
      (B := deRhamSec s (opensInter (basicOpenFam s t) α) p)
      (fun hγ ↦ (deRhamMap (localizationToIntersection s hW t
        (OrderEmbedding.ofStrictMono _ hγ)).toAlgHom p).comp
          (LinearMap.proj (OrderEmbedding.ofStrictMono _ hγ))) α.strictMono g

private theorem orderedTop_restrict (g : algCechDeRhamObj K t p 3) :
    principalCoefficientRestriction s hW t p 2 (orderedTop s hW t p g) = g := by
  funext α
  change deRhamMap (localizationToIntersection s hW t α).symm.toAlgHom p
    (orderedTop s hW t p g α) = g α
  rw [orderedTop_ord]
  exact (formsEquiv (localizationToIntersection s hW t α) p).symm_apply_apply (g α)

private def topLift (ω : deRhamModule K (LocFull (Sec s W) t) p) :
    algCechDeRhamObj K t p 3 :=
  fun α ↦ deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
    rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p ω

omit [CharZero K] in
private theorem topLift_eval (ω : deRhamModule K (LocFull (Sec s W) t) p) :
    algCechDeRhamTopEval (K := K) t p (topLift s t p ω) = ω := by
  change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
    (deRhamMap (locSubMapK (K := K) t _) p ω) = ω
  rw [← deRhamMap_comp_apply]
  have he : (locSubMapK (K := K) t (Finset.subset_univ _)).comp
      (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset (ordRefl 3) by
        rw [ordFinset_refl])) = AlgHom.id K (LocFull (Sec s W) t) := by
    apply AlgHom.ext
    intro a
    change locSubMap t (Finset.subset_univ (ordFinset (ordRefl 3)))
      (locSubMap t (show Finset.univ ⊆ ordFinset (ordRefl 3) by
        rw [ordFinset_refl]) a) = a
    rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id]
    rfl
  rw [he, deRhamMap_id, LinearMap.id_apply]

private theorem principalRealization (x : GenFrac (deRhamSec s W p) t) :
    (principalCechToOrdered s hW t p).mapH 2
        (QcrGysinBTMatrixUnionDet.genFracToPrincipalCech s hW t p x) =
      fractionToAlgebraicColumn t p x := by
  apply (fractionToAlgebraicColumn t p).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨y, rfl⟩ := (coherentFractionEquiv t p).symm.surjective x
  simp only [QcrGysinBTMatrixUnionDet.genFracToPrincipalCech, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  induction y using Submodule.Quotient.induction_on with
  | H ω =>
    unfold KChainMap.mapH
    change coherentQuotient t p (algCechDeRhamTopEval (K := K) t p
        (principalCoefficientRestriction s hW t p 2
          (orderedTop s hW t p (topLift s t p ω)))) =
      (coherentFractionEquiv t p).symm ((localDeRhamSub K (Sec s W) t p).mkQ ω)
    exact congrArg (coherentQuotient t p)
      ((congrArg (algCechDeRhamTopEval (K := K) t p)
        (orderedTop_restrict s hW t p (topLift s t p ω))).trans (topLift_eval s t p ω))

omit [CharZero K] in
private theorem principalComparison (z : (augFixedColumn s (basicOpenFam s t) p W).H 3) :
    (principalCechToOrdered s hW t p).mapH 2
        (((principalUnfix_isQuasiIso s t p).equiv 2)
          (augCoherentEquiv s (basicOpenFam s t) p W z)) =
      ((algebraicToOriginal t).colMap p).mapH 3
        ((principalAugColumnToAlgebraic s hW t p).mapH 3 z) := by
  unfold KChainMap.mapH
  induction z using Submodule.Quotient.induction_on with
  | H z => rfl

variable [X.IsSeparated]

private theorem canonicalPrincipalRealization (x : GenFrac (deRhamSec s W p) t) :
    (principalCechToOrdered s hW t p).mapH 2
        (principalFractionEquivOfQuasiIso s hW t p
          (principalAugColumnToAlgebraic_isQuasiIso s hW t p) x) =
      fractionToAlgebraicColumn t p x := by
  let e := (principalAugColumnToAlgebraic_isQuasiIso s hW t p).equiv 3
  let f := (algebraicToOriginal_isQuasiIso (K := K) t p).equiv 3
  exact (principalComparison s hW t p (e.symm (fractionToNormalizedColumn t p x))).trans
    ((congrArg f (e.apply_symm_apply (fractionToNormalizedColumn t p x))).trans
      (f.apply_symm_apply (fractionToAlgebraicColumn t p x)))

/-- Ordered Čech realization agrees with the frozen inverse coefficient roof. -/
theorem genFracToCoherentTwo_eq {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) {U : X.Opens} (hcov : ⨆ i, V i = U)
    (ht : W ⊓ U = ⨆ i, basicOpenFam s t i) (x : GenFrac (deRhamSec s W p) t) :
    QcrGysinBTMatrixUnionDet.genFracToCoherentTwo s hW V hV hcov t ht p x =
      QcrGysinBTGlobalCurveGysinQuasiIso.genFracToCoherentTwo s V hV hW hcov t ht p x := by
  change principalToCoherentTwo s V hV hW hcov t ht p
      (QcrGysinBTMatrixUnionDet.genFracToPrincipalCech s hW t p x) =
    principalToCoherentTwo s V hV hW hcov t ht p
      (principalFractionEquivOfQuasiIso s hW t p
        (principalAugColumnToAlgebraic_isQuasiIso s hW t p) x)
  exact congrArg (principalToCoherentTwo s V hV hW hcov t ht p)
    (((principalCechToOrdered_isQuasiIso s hW t p).equiv 2).injective
      ((principalRealization s hW t p x).trans (canonicalPrincipalRealization s hW t p x).symm))

end Realization

/-- The determinant numerator cancels the denominator transition in the frozen roof. -/
theorem ambientMatrixInvariant : QcrGysinBTGlobalOuterNormal.AmbientMatrixInvariant := by
  intro W hW M hM t ht htM a η
  have h := QcrGysinBTMatrixUnionDet.coherentTwo_mulVec_normalRowMap
    normalBase hW CW.toAmbient CW.toAmbient_isAffine CW.toAmbient_iSup M hM t ht a η
  simp only [genFracToCoherentTwo_eq] at h
  simpa only [QcrGysinBTGlobalOuterConcentrated.positiveCoherentChartMap,
    LinearMap.comp_apply, LinearEquiv.coe_coe, QcrGysinBTMatrixUnionDet.matrixQuotientEquiv]
    using h

/-- Unconditional normal data on all intersections of the incidence cover. -/
def curveNormalData : IntersectionNormalData normalBase CW.toAmbient iC curveCover.open_ :=
  QcrGysinBTGlobalOuterNormal.curveIntersectionNormalData ambientMatrixInvariant

/-- Unconditional normal data on all intersections at every projection vertex. -/
def mvNormalData (v : Vertex) :
    IntersectionNormalData normalBase CW.toAmbient iC (restrictedFamily v) :=
  QcrGysinBTGlobalOuterNormal.mvIntersectionNormalData ambientMatrixInvariant v

/-- The actual strict normal chain map on the incidence cover. -/
abbrev curveOuterNormalMap := QcrGysinBTGlobalOuterNormal.curveOuterNormalMap ambientMatrixInvariant

/-- The actual strict normal chain map at every projection vertex. -/
abbrev mvOuterNormalMap (v : Vertex) :=
  QcrGysinBTGlobalOuterNormal.mvOuterNormalMap ambientMatrixInvariant v

theorem mvUnionOpen0_comm : MVNormalSquare ambientMatrixInvariant .union .left le_sup_left :=
  QcrGysinBTGlobalOuterNormal.mvUnionOpen0_comm ambientMatrixInvariant

theorem mvUnionOpen1_comm : MVNormalSquare ambientMatrixInvariant .union .right le_sup_right :=
  QcrGysinBTGlobalOuterNormal.mvUnionOpen1_comm ambientMatrixInvariant

theorem mvOpen0Overlap_comm : MVNormalSquare ambientMatrixInvariant .left .overlap inf_le_left :=
  QcrGysinBTGlobalOuterNormal.mvOpen0Overlap_comm ambientMatrixInvariant

theorem mvOpen1Overlap_comm : MVNormalSquare ambientMatrixInvariant .right .overlap inf_le_right :=
  QcrGysinBTGlobalOuterNormal.mvOpen1Overlap_comm ambientMatrixInvariant

/-- Positive unit normalization on every regular incidence-cover intersection. -/
theorem curveNormalData_unit (b : ℕ) (α : Fin (b + 1) → Fin curveCover.m)
    (c : CurveDifferentialChart (opensInter curveCover.open_ α)) :
    curveNormalData.rowSlot 0 b α (QcrGysinBTCoherentRow.deRhamOne (K := GenericField)) =
      positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup c.generators
        ((inf_comm _ U_C).trans (curveComplement_eq_basicOpenSup_of_span _ c.isAffine
          c.generators c.ideal_eq)) :=
  QcrGysinBTGlobalOuterNormal.positiveCoherentNormalMap_one ambientMatrixInvariant c

/-- Positive unit normalization at every regular projection-vertex intersection. -/
theorem mvNormalData_unit (v : Vertex) (b : ℕ) (α : Fin (b + 1) → Fin coverSize)
    (c : CurveDifferentialChart (opensInter (restrictedFamily v) α)) :
    (mvNormalData v).rowSlot 0 b α (QcrGysinBTCoherentRow.deRhamOne (K := GenericField)) =
      positiveCoherentUnitCochainOn normalBase CW.toAmbient CW.toAmbient_isAffine c.isAffine
        CW.toAmbient_iSup c.generators
        ((inf_comm _ U_C).trans (curveComplement_eq_basicOpenSup_of_span _ c.isAffine
          c.generators c.ideal_eq)) :=
  QcrGysinBTGlobalOuterNormal.positiveCoherentNormalMap_one ambientMatrixInvariant c

/-- The normal, Čech and fiber right-cup signs multiply to positive one. -/
theorem rightCupSign (a : ℕ) :
    (-1 : ℤ) ^ (3 * a) * (-1 : ℤ) ^ (2 * a) * (-1 : ℤ) ^ a = 1 :=
  positiveRightCupSign a

/-- The augmented-row sign cancels the normal right-wedge sign. -/
theorem augmentedCupSign (a : ℕ) : (-1 : ℤ) ^ (3 * a) * (-1 : ℤ) ^ (a * 3) = 1 :=
  positiveAugmentedCupSign a

section IntersectionBridge

variable {K : Type} [CommRing K] {X Z : Scheme}
variable {s : X ⟶ Spec (CommRingCat.of K)} {m : ℕ} {V : Fin m → X.Opens}
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}
variable {k : ℕ} {W : Fin k → X.Opens}

/-- Restrict a global coefficient record to exactly the slots used by outer totalization. -/
def intersectionOfCoherent (D : CoherentNormalData s V iZ hZ W) :
    IntersectionNormalData s V iZ W where
  map a _ α := D.rowSlot a (opensInter W α)
  diff a _ α x := D.rowSlot_diff a (opensInter W α) x
  res a _ _ _ _ h x := (D.rowSlot_natural a h x).symm

/-- Passing to intersection data preserves the frozen chain map literally. -/
theorem intersectionOuterNormalChainMap_of_coherent (D : CoherentNormalData s V iZ hZ W) :
    intersectionOuterNormalChainMap s V iZ (intersectionOfCoherent D) = outerNormalChainMap D := rfl

end IntersectionBridge

section SupportedBridge

variable {K : Type} [CommRing K] {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
variable {m : ℕ} (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U)
variable (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
variable (W : FinAffineCover X) (ρ : Fin m → Fin W.m) (hρ : ∀ i, V i ≤ W.open_ (ρ i))
variable {iZ : Z ⟶ X} {hZ : Nonempty (FinAffineCover Z)}

/-- The frozen support roof uses only intersection normal data. -/
def globalGysinFromIntersectionData (D : IntersectionNormalData s V iZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ) :
    H_dR (iZ ≫ s) hZ n →ₗ[K] H_dR_support (j := U.ι) (sX := s) rfl hX hU (n + 6) :=
  (augmentationFiberToSupportEquiv s U V hVle hV hcov W ρ hρ hX hU (n + 6)).toLinearMap.comp
    (((supportedRowFiberEquiv s V W.open_ hW (n + 6)).toLinearMap.comp
      ((shiftCohomologyEquiv (outerSupportedRow s V W.open_) 6 n).toLinearMap.comp
        ((intersectionOuterNormalChainMap s V iZ D).mapH n))).comp
      (H_dR_equiv (iZ ≫ s) hZ (normalSourceCover haff hZcov) n).symm.toLinearMap)

/-- The intersection construction agrees with `globalGysinFromData` on every coherent record. -/
theorem globalGysinFromIntersectionData_of_coherent (D : CoherentNormalData s V iZ hZ W.open_)
    (hW : OuterConcentrated s V W.open_)
    (haff : ∀ i, IsAffineOpen (iZ ⁻¹ᵁ W.open_ i))
    (hZcov : ⨆ i, iZ ⁻¹ᵁ W.open_ i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)) (n : ℕ) :
    globalGysinFromIntersectionData s U V hVle hV hcov W ρ hρ
        (intersectionOfCoherent D) hW haff hZcov hX hU n =
      globalGysinFromData s U V hVle hV hcov W ρ hρ D hW haff hZcov hX hU n := rfl

end SupportedBridge

/-- Transport the original overlap forms to the source of the frozen normal map. -/
def overlapSourceTransport : QcrGysinBTOverlapDivisorBridge.OverlapSource →ₗ[GenericField]
    deRhamSec (iC ≫ normalBase) (iC ⁻¹ᵁ X₀₁) 3 := by
  rw [show iC ≫ normalBase = curveToK from iC_comp_sAmbientXL, overlap_preimage]
  exact LinearMap.id

/-- The degree-three overlap normal image, before the divisor comparison. -/
def overlapNormalImage : QcrGysinBTOverlapDivisorBridge.OverlapSource →ₗ[GenericField]
    QcrGysinBTOverlapDivisorBridge.OverlapNormalRow :=
  (positiveCoherentNormalMap X₀₁ 3).comp overlapSourceTransport

theorem overlapNormalImage_apply (θ : QcrGysinBTOverlapDivisorBridge.OverlapSource) :
    overlapNormalImage θ = positiveCoherentNormalMap X₀₁ 3 (overlapSourceTransport θ) := rfl

end QcrGysinBTGlobalNormalInst

end

end
