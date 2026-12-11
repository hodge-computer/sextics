import Proposal.QcrGysinBT
import Proposal.QcrGysinClassClosing

/-!
# QcrGysinBTSealed

Consolidated module combining: `QcrGysinBTFinal`, `QcrGysinBTSealed`.
-/

set_option autoImplicit false

section

/-!
# Gysin pushforward with a smaller support

The logarithmic residue quasi-isomorphisms extend to mapping fibers of a morphism
of smooth divisors. Double-fiber interchange then gives a supported pushforward,
its logarithmic representative formula, and compatibility with forgetting support.
It is a purity isomorphism when the divisor complement is unchanged.

For the actual projective pair the construction is specialized below with explicit
logarithmic chart data. Constructing that data, identifying the pushforward with
the Künneth Gysin component, and comparing projective trace with finite differential
trace and Laurent residue are still required for the unconditional trace binding.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrHypersurfaceResidue

namespace QcrGysinBTFinal

section SmoothBaseChange

variable {K A B T : Type} [Field K] [CommRing A] [CommRing B] [CommRing T]
variable [Algebra K A] [Algebra K B] [Algebra K T]
variable [Algebra A T] [Algebra B T] [IsScalarTower K A T] [IsScalarTower K B T]
variable [Algebra.IsPushout K A B T] [Module.Flat A T]

/-- A smooth local equation remains smooth after a flat product base change with
finite free absolute cotangent module. The extra absolute differentials are retained. -/
theorem isSmoothPrincipal_of_pushout {t : A} (ht : IsSmoothPrincipal K t)
    {m : ℕ} (bB : Module.Basis (Fin m) B (KaehlerDifferential K B)) :
    IsSmoothPrincipal K (algebraMap A T t) := by
  refine ⟨?_⟩
  rcases ht.isUnit_or_basis with hu | ⟨hr, n, bA, hbA⟩
  · exact Or.inl (hu.map (algebraMap A T))
  · refine Or.inr ⟨hr.of_flat, n + m, ?_⟩
    let e : Fin (n + 1) ⊕ Fin m ≃ Fin (n + m + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    have he : e.symm 0 = Sum.inl 0 := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Fin.ext
      rfl
    let b := ((bA.baseChange T).prod (bB.baseChange T)).map
      (kaehlerPushoutEquiv K A B T)
    refine ⟨b.reindex e, ?_⟩
    rw [Module.Basis.reindex_apply, he]
    dsimp only [b]
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    rw [Module.Basis.baseChange_apply, hbA, kaehlerPushoutEquiv_inl,
      one_smul, KaehlerDifferential.map_D]

end SmoothBaseChange

section QuotientBaseChange

open scoped TensorProduct

variable {K A B C : Type} [Field K] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]

/-- Principal quotient equations are preserved by extension of the coefficient algebra. -/
theorem isAlgQuotBy_tensor (g : A →ₐ[K] C) (t : A) (hg : IsAlgQuotBy g t) :
    IsAlgQuotBy (Algebra.TensorProduct.map (AlgHom.id K B) g)
      (Algebra.TensorProduct.includeRight t) where
  surj := Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hg.surj
  ker_eq := by
    exact (Algebra.TensorProduct.lTensor_ker (A := B) g hg.surj).trans
      ((congrArg (Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[K] B ⊗[K] A))
        hg.ker_eq).trans (by rw [Ideal.map_span, Set.image_singleton]))

end QuotientBaseChange

section DoubleFiber

variable {K : Type} [CommRing K]
variable {A B C D : KComplex K}

theorem fib_subsingleton_of_quasiIso (f : KChainMap A B) (hf : f.IsQuasiIso) (n : ℤ) :
    Subsingleton ((KComplex.fib f).H n) := by
  have hz (z : (KComplex.fib f).H n) : z = 0 := by
    have hp : (KComplex.fibProj f).mapH n z = 0 :=
      (hf n).1 (((KComplex.fib_exact_at_A f n _).mpr ⟨z, rfl⟩).trans (map_zero _).symm)
    obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib f n z).mp hp
    obtain ⟨a, ha⟩ := (hf (n - 1)).2 b
    exact hb.symm.trans ((KComplex.fib_exact_at_B f n b).mpr ⟨a, ha⟩)
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

theorem fibProj_isQuasiIso_of_acyclic (f : KChainMap A B)
    (hB : ∀ n : ℤ, Subsingleton (B.H n)) : (KComplex.fibProj f).IsQuasiIso := by
  intro n
  constructor
  · intro x y hxy
    have h0 : (KComplex.fibProj f).mapH n (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib f n (x - y)).mp h0
    have hb0 : b = 0 := (hB (n - 1)).elim _ _
    apply sub_eq_zero.mp
    exact hb.symm.trans ((congrArg (KComplex.fibConnecting f n) hb0).trans (map_zero _))
  · intro a
    exact (KComplex.fib_exact_at_A f n a).mp ((hB n).elim _ _)

/-- Project the double logarithmic fiber to the fiber of ambient restriction. -/
def doubleFiberProjection (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f) :
    KChainMap (KComplex.fib (KComplex.fibMap g h hsq)) (KComplex.fib g) :=
  (KComplex.fibProj (KComplex.fibMap f k hsq.symm)).comp
    (KComplex.fibSwap f k g h hsq)

theorem doubleFiberProjection_forget (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f) :
    (KComplex.fibProj g).comp (doubleFiberProjection f k g h hsq) =
      (KComplex.fibProj f).comp (KComplex.fibProj (KComplex.fibMap g h hsq)) := by
  apply KChainMap.ext
  intro n
  exact LinearMap.ext fun _ ↦ rfl

theorem doubleFiberProjection_forget_mapH (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f) (n : ℤ)
    (z : (KComplex.fib (KComplex.fibMap g h hsq)).H n) :
    (KComplex.fibProj g).mapH n ((doubleFiberProjection f k g h hsq).mapH n z) =
      (KComplex.fibProj f).mapH n ((KComplex.fibProj (KComplex.fibMap g h hsq)).mapH n z) := by
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, doubleFiberProjection_forget,
    KChainMap.mapH_comp, LinearMap.comp_apply]

/-- When the off-divisor restriction is an equivalence, projection of the double
fiber is itself a quasi-isomorphism. -/
theorem doubleFiberProjection_isQuasiIso (f : KChainMap A B) (k : KChainMap C D)
    (g : KChainMap A C) (h : KChainMap B D) (hsq : k.comp g = h.comp f)
    (hh : h.IsQuasiIso) : (doubleFiberProjection f k g h hsq).IsQuasiIso :=
  (fibProj_isQuasiIso_of_acyclic (KComplex.fibMap f k hsq.symm)
    (fib_subsingleton_of_quasiIso h hh)).comp (KComplex.fibSwap_isQuasiIso f k g h hsq)

end DoubleFiber

section DivisorSupport

variable {K : Type} [Field K] [CharZero K]
variable {M₁ U₁ Z₁ M₂ U₂ Z₂ : Scheme.{0}}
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

abbrev ambientRestriction : KChainMap (cechDeRhamComplex sM₁ D₁.covM)
    (cechDeRhamComplex sM₂ D₂.covM) :=
  pullbackChainMap hfM D₂.covM D₁.covM F.ρ F.hρM

abbrev divisorRestriction : KChainMap (cechDeRhamComplex sZ₁ D₁.covZ)
    (cechDeRhamComplex sZ₂ D₂.covZ) :=
  pullbackChainMap hfZ D₂.covZ D₁.covZ F.ρ F.hρZ

abbrev logSupportRestriction : KChainMap (KComplex.fib D₁.incl1) (KComplex.fib D₂.incl1) :=
  KComplex.fibMap (ambientRestriction F) F.logPullback F.incl1_natural

/-- Naturality of residue induces the residue comparison with the smaller support. -/
def supportedResidueChain : KChainMap (KComplex.fib (logSupportRestriction F))
    (KComplex.fib F.shift2ZPullback) :=
  KComplex.fibMap D₁.fibResMap D₂.fibResMap F.fibResMap_natural.symm

theorem supportedResidueChain_isQuasiIso : (supportedResidueChain F).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso D₁.fibResMap D₂.fibResMap F.fibResMap_natural.symm
    D₁.fibResMap_isQuasiIso D₂.fibResMap_isQuasiIso

/-- The degree shift on the two divisor complexes also shifts their mapping fiber. -/
def shiftedDivisorSupportEquiv : (KComplex.fib F.shift2ZPullback).H 12 ≃ₗ[K]
    (KComplex.fib (divisorRestriction F)).H 10 :=
  LinearEquiv.refl K _

omit [CharZero K] in
theorem shiftedDivisorSupportEquiv_forget (z : (KComplex.fib F.shift2ZPullback).H 12) :
    D₁.shift2ZEquiv 10 ((KComplex.fibProj F.shift2ZPullback).mapH 12 z) =
      (KComplex.fibProj (divisorRestriction F)).mapH 10 (shiftedDivisorSupportEquiv F z) := by
  induction z using Submodule.Quotient.induction_on with
  | H z => rfl

/-- Supported Gysin on the chosen compatible covers, obtained by inverting residue. -/
def supportedGysinCover : (KComplex.fib (divisorRestriction F)).H 10 →ₗ[K]
    (KComplex.fib (ambientRestriction F)).H 12 :=
  ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
    F.logPullback F.incl1_natural).mapH 12).comp
      (((supportedResidueChain_isQuasiIso F).equiv 12).symm.toLinearMap.comp
        (shiftedDivisorSupportEquiv F).symm.toLinearMap)

/-- On a logarithmic representative the inverse residue cancels, with its sign fixed
by double-fiber interchange. -/
theorem supportedGysinCover_residue (w : (KComplex.fib (logSupportRestriction F)).H 12) :
    supportedGysinCover F
      (shiftedDivisorSupportEquiv F ((supportedResidueChain F).mapH 12 w)) =
      (doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
        F.logPullback F.incl1_natural).mapH 12 w := by
  change (doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
    F.logPullback F.incl1_natural).mapH 12
      ((supportedResidueChain_isQuasiIso F).equiv 12 |>.symm
        ((shiftedDivisorSupportEquiv F).symm
          (shiftedDivisorSupportEquiv F (((supportedResidueChain_isQuasiIso F).equiv 12) w)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The ambient part of a logarithmic double-fiber cocycle is the supported Gysin
representative. This formula includes the primitive on the support complement. -/
theorem supportedGysinCover_residue_mkH
    (w : (KComplex.fib (logSupportRestriction F)).obj 12)
    (hw : (KComplex.fib (logSupportRestriction F)).d 12 w = 0) :
    supportedGysinCover F (shiftedDivisorSupportEquiv F
      ((supportedResidueChain F).mapH 12
        ((KComplex.fib (logSupportRestriction F)).mkH 12 w hw))) =
      (KComplex.fib (ambientRestriction F)).mkH 12 (w.1.1, w.2.1)
        (by
          change (KComplex.fib (ambientRestriction F)).d 12
            ((doubleFiberProjection D₁.incl1 D₂.incl1 (ambientRestriction F)
              F.logPullback F.incl1_natural).f 12 w) = 0
          rw [KChainMap.comm_apply, hw, map_zero]) := by
  rw [supportedGysinCover_residue, KChainMap.mapH_mkH]
  rfl

theorem supportedGysinCover_forget (z : (KComplex.fib (divisorRestriction F)).H 10) :
    (KComplex.fibProj (ambientRestriction F)).mapH 12 (supportedGysinCover F z) =
      (KComplex.fibProj D₁.incl1).mapH 12
        ((D₁.fibResMap_isQuasiIso.equiv 12).symm
          ((D₁.shift2ZEquiv 10).symm
            ((KComplex.fibProj (divisorRestriction F)).mapH 10 z))) := by
  let w := (supportedResidueChain_isQuasiIso F).equiv 12 |>.symm
    ((shiftedDivisorSupportEquiv F).symm z)
  have hw : (supportedResidueChain F).mapH 12 w =
      (shiftedDivisorSupportEquiv F).symm z :=
    (supportedResidueChain_isQuasiIso F).equiv 12 |>.apply_symm_apply _
  have hp : (KComplex.fibProj (logSupportRestriction F)).mapH 12 w =
      (D₁.fibResMap_isQuasiIso.equiv 12).symm
        ((D₁.shift2ZEquiv 10).symm
          ((KComplex.fibProj (divisorRestriction F)).mapH 10 z)) := by
    apply (D₁.fibResMap_isQuasiIso.equiv 12).injective
    rw [LinearEquiv.apply_symm_apply]
    apply (D₁.shift2ZEquiv 10).injective
    rw [LinearEquiv.apply_symm_apply]
    change D₁.shift2ZEquiv 10
      (D₁.fibResMap.mapH 12 ((KComplex.fibProj (logSupportRestriction F)).mapH 12 w)) = _
    calc
      _ = D₁.shift2ZEquiv 10 ((KComplex.fibProj F.shift2ZPullback).mapH 12
          ((supportedResidueChain F).mapH 12 w)) :=
        congrArg (D₁.shift2ZEquiv 10) (KComplex.fibMap_proj_mapH D₁.fibResMap D₂.fibResMap
          F.fibResMap_natural.symm 12 w).symm
      _ = _ := by
        rw [hw, shiftedDivisorSupportEquiv_forget, LinearEquiv.apply_symm_apply]
  exact (doubleFiberProjection_forget_mapH D₁.incl1 D₂.incl1
    (ambientRestriction F) F.logPullback F.incl1_natural 12 w).trans
      (congrArg ((KComplex.fibProj D₁.incl1).mapH 12) hp)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback

/-- A morphism of smooth divisors induces Gysin on the mapping fibers of restriction.
For an open restriction this is the codimension-one pushforward with the smaller support. -/
def supportedDivisorGysin
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂)) :
    H_dR_support hfZ hZ₁ hZ₂ 10 →ₗ[K] H_dR_support hfM hM₁ hM₂ 12 :=
  (H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 12).toLinearMap.comp
    ((supportedGysinCover F).comp
      (H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 10).symm.toLinearMap)

/-- Removing a subset of the divisor leaves its complement unchanged. At the
cochain level, only a quasi-isomorphism on that complement is needed for purity. -/
theorem logPullback_isQuasiIso
    (hU : (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).IsQuasiIso) :
    F.logPullback.IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_comp_left (g := D₂.incl2) _ D₂.incl2_isQuasiIso
  rw [F.incl2_natural]
  exact hU.comp D₁.incl2_isQuasiIso

/-- Purity for the smaller support, before changing to canonical covers. -/
def supportedGysinCoverEquiv
    (hU : (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).IsQuasiIso) :
    (KComplex.fib (divisorRestriction F)).H 10 ≃ₗ[K]
      (KComplex.fib (ambientRestriction F)).H 12 :=
  (shiftedDivisorSupportEquiv F).symm.trans
    (((supportedResidueChain_isQuasiIso F).equiv 12).symm.trans
      ((doubleFiberProjection_isQuasiIso D₁.incl1 D₂.incl1 (ambientRestriction F)
        F.logPullback F.incl1_natural (logPullback_isQuasiIso F hU)).equiv 12))

theorem supportedGysinCoverEquiv_apply
    (hU : (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).IsQuasiIso)
    (z : (KComplex.fib (divisorRestriction F)).H 10) :
    supportedGysinCoverEquiv F hU z = supportedGysinCover F z := rfl

/-- The supported divisor pushforward is an equivalence when restriction does not
change the complement of the divisor. -/
def supportedDivisorGysinEquiv
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂))
    (hU : (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).IsQuasiIso) :
    H_dR_support hfZ hZ₁ hZ₂ 10 ≃ₗ[K] H_dR_support hfM hM₁ hM₂ 12 :=
  (H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 10).symm.trans
    ((supportedGysinCoverEquiv F hU).trans
      (H_dR_support_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 12))

theorem supportedDivisorGysinEquiv_apply
    (hM₁ : Nonempty (FinAffineCover M₁)) (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂))
    (hU : (pullbackChainMap hfU D₂.covU D₁.covU F.ρ F.hρU).IsQuasiIso)
    (z : H_dR_support hfZ hZ₁ hZ₂ 10) :
    supportedDivisorGysinEquiv F hM₁ hM₂ hZ₁ hZ₂ hU z =
      supportedDivisorGysin F hM₁ hM₂ hZ₁ hZ₂ z := rfl

/-- The ordinary Gysin pushforward is the ambient component of the inverse residue. -/
theorem gysinPushforward_eq_logarithmic
    (hM₁ : Nonempty (FinAffineCover M₁)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (β : H_dR sZ₁ hZ₁ 10) :
    D₁.gysinPushforward hM₁ hU₁ hZ₁ 10 β =
      H_dR_equiv sM₁ hM₁ D₁.covM 12
        ((KComplex.fibProj D₁.incl1).mapH 12
          ((D₁.fibResMap_isQuasiIso.equiv 12).symm
            ((D₁.shift2ZEquiv 10).symm ((H_dR_equiv sZ₁ hZ₁ D₁.covZ 10).symm β)))) := by
  let w := (D₁.fibResMap_isQuasiIso.equiv 12).symm
    ((D₁.shift2ZEquiv 10).symm ((H_dR_equiv sZ₁ hZ₁ D₁.covZ 10).symm β))
  have h := H_dR_support_to_H_dR_equiv hj₁ hM₁ hU₁ D₁.covM D₁.covU id D₁.hUle 12
    (D₁.fibIncl2Map.mapH 12 w)
  change D₁.gysinPushforward hM₁ hU₁ hZ₁ 10 β = _ at h
  rw [h]
  congr 1
  exact (KComplex.fibMap_proj_mapH (KChainMap.id _) D₁.incl2
    (by rw [KChainMap.comp_id]; exact D₁.incl2_comp_incl1.symm) 12 w).trans
      (by rw [KChainMap.mapH_id]; rfl)

/-- Forgetting the smaller support recovers the ordinary divisor Gysin pushforward. -/
theorem supportedDivisorGysin_forget
    (hM₁ : Nonempty (FinAffineCover M₁)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hM₂ : Nonempty (FinAffineCover M₂))
    (hZ₁ : Nonempty (FinAffineCover Z₁)) (hZ₂ : Nonempty (FinAffineCover Z₂))
    (z : H_dR_support hfZ hZ₁ hZ₂ 10) :
    H_dR_support_to_H_dR hfM hM₁ hM₂ 12
      (supportedDivisorGysin F hM₁ hM₂ hZ₁ hZ₂ z) =
        D₁.gysinPushforward hM₁ hU₁ hZ₁ 10 (H_dR_support_to_H_dR hfZ hZ₁ hZ₂ 10 z) := by
  let e := H_dR_support_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 10
  let w : (KComplex.fib (divisorRestriction F)).H 10 := e.symm z
  have hz : H_dR_support_to_H_dR hfZ hZ₁ hZ₂ 10 z =
      H_dR_equiv sZ₁ hZ₁ D₁.covZ 10
        ((KComplex.fibProj (divisorRestriction F)).mapH 10 w) :=
    (congrArg (H_dR_support_to_H_dR hfZ hZ₁ hZ₂ 10) (e.apply_symm_apply z).symm).trans
      (H_dR_support_to_H_dR_equiv hfZ hZ₁ hZ₂ D₁.covZ D₂.covZ F.ρ F.hρZ 10 w)
  calc
    _ = H_dR_equiv sM₁ hM₁ D₁.covM 12
        ((KComplex.fibProj (ambientRestriction F)).mapH 12 (supportedGysinCover F w)) :=
      H_dR_support_to_H_dR_equiv hfM hM₁ hM₂ D₁.covM D₂.covM F.ρ F.hρM 12 _
    _ = H_dR_equiv sM₁ hM₁ D₁.covM 12
        ((KComplex.fibProj D₁.incl1).mapH 12
          ((D₁.fibResMap_isQuasiIso.equiv 12).symm ((D₁.shift2ZEquiv 10).symm
            ((KComplex.fibProj (divisorRestriction F)).mapH 10 w)))) :=
      congrArg (H_dR_equiv sM₁ hM₁ D₁.covM 12) (supportedGysinCover_forget F w)
    _ = _ := by
      rw [gysinPushforward_eq_logarithmic, hz, LinearEquiv.symm_apply_apply]

end DivisorSupport

section ProjectiveSupportPair

open QcrSymbols QcrGysinBT QcrGysinClass

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] SmoothDivisorData.gysinPushforward supportedDivisorGysin

/-- The hypersurface complement after extension to the Pfaffian field. -/
def projectiveHypersurfaceComplement : ambientP5L.Opens :=
  projectivePr5 ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen

/-- Removing the incidence curve does not remove any point of the hypersurface complement. -/
theorem projectiveHypersurfaceComplement_le_curveComplement :
    projectiveHypersurfaceComplement ≤ projectiveCurveComplement := by
  intro x hx
  change x ∉ Set.range iCP5
  rintro ⟨y, rfl⟩
  change projectivePr5 (iCP5 y) ∈ QcrHypersurfaceBridge.complementOpen at hx
  have hp : projectivePr5 (iCP5 y) = genericCurveToProjective y :=
    congrArg (fun f : QcrCurveIncidence.genericCurveScheme ⟶ P5_K ↦ f y)
      iCP5_comp_pr5
  have hi : genericCurveToProjective y ∈
      Set.range QcrHypersurfaceBridge.iX :=
    ⟨genericCurveToX y,
      congrArg (fun f : QcrCurveIncidence.genericCurveScheme ⟶ P5_K ↦ f y)
        genericCurveToX_comp_iX⟩
  rw [QcrHypersurfaceBridge.range_iX] at hi
  exact hi (hp ▸ hx)

theorem ambientToProjective_comp_structure :
    ambientToProjective ≫ sAmbientP5L = sAmbientXL := by
  change ambientToProjective ≫ (projectivePrP ≫ sP) = prP ≫ sP
  rw [← Category.assoc, ambientToProjective_comp_prP]

/-- The inclusion of the hypersurface complement into the curve complement. -/
def projectiveComplementInCurveComplement :
    projectiveHypersurfaceComplement.toScheme ⟶ projectiveCurveComplement.toScheme :=
  ambientP5L.homOfLE projectiveHypersurfaceComplement_le_curveComplement

/-- Restriction of the hypersurface immersion to the complements of the curve. -/
def ambientCurveComplementMap : U_C.toScheme ⟶ projectiveCurveComplement.toScheme :=
  ambientToProjective.resLE projectiveCurveComplement U_C
    ambientToProjective_preimage_curveComplement.ge

theorem projectiveComplementInCurveComplement_comp_structure :
    projectiveComplementInCurveComplement ≫
        (projectiveCurveComplement.ι ≫ sAmbientP5L) =
      projectiveHypersurfaceComplement.ι ≫ sAmbientP5L := by
  rw [← Category.assoc]
  exact congrArg (· ≫ sAmbientP5L)
    (Scheme.homOfLE_ι ambientP5L projectiveHypersurfaceComplement_le_curveComplement)

theorem ambientCurveComplementMap_comp_structure :
    ambientCurveComplementMap ≫ (projectiveCurveComplement.ι ≫ sAmbientP5L) =
      U_C.ι ≫ sAmbientXL := by
  rw [← Category.assoc, ambientCurveComplementMap, Scheme.Hom.resLE_comp_ι,
    Category.assoc, ambientToProjective_comp_structure]

attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveCurveSupportExcision

/-- Logarithmic divisor charts on the actual projective product and its curve
complement. This data must be constructed from the base-changed local equations. -/
structure ProjectiveDivisorSupportModel where
  ambient : SmoothDivisorData (K := GenericField)
    (j := projectiveHypersurfaceComplement.ι) rfl ambientToProjective_comp_structure
  restricted : SmoothDivisorData (K := GenericField)
    projectiveComplementInCurveComplement_comp_structure ambientCurveComplementMap_comp_structure
  restriction : SmoothDivisorHom ambient restricted
    (fM := projectiveCurveComplement.ι) rfl
    (fU := 𝟙 projectiveHypersurfaceComplement.toScheme) (Category.id_comp _)
    (fZ := U_C.ι) rfl

theorem projectiveComplementRestriction_isQuasiIso (D : ProjectiveDivisorSupportModel) :
    (pullbackChainMap (f := 𝟙 projectiveHypersurfaceComplement.toScheme)
      (Category.id_comp (projectiveHypersurfaceComplement.ι ≫ sAmbientP5L))
      D.restricted.covU D.ambient.covU D.restriction.ρ D.restriction.hρU).IsQuasiIso :=
  refinementMap_isQuasiIso (projectiveHypersurfaceComplement.ι ≫ sAmbientP5L)
    D.ambient.covU D.restricted.covU D.restriction.ρ D.restriction.hρU

/-- The concrete support pair admits a Gysin map once its logarithmic charts are supplied.
No trace comparison is assumed in this construction. -/
def gysinX_L_support_of_divisorModel (D : ProjectiveDivisorSupportModel) :
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 →ₗ[GenericField]
      H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 :=
  supportedDivisorGysin D.restriction hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC

/-- Supported codimension-one purity on the actual projective pair. -/
def gysinX_L_supportEquiv_of_divisorModel (D : ProjectiveDivisorSupportModel) :
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 ≃ₗ[GenericField]
      H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 :=
  supportedDivisorGysinEquiv D.restriction hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
      (projectiveComplementRestriction_isQuasiIso D)

theorem gysinX_L_supportEquiv_of_divisorModel_apply (D : ProjectiveDivisorSupportModel)
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    gysinX_L_supportEquiv_of_divisorModel D z = gysinX_L_support_of_divisorModel D z := by
  unfold gysinX_L_supportEquiv_of_divisorModel gysinX_L_support_of_divisorModel
  unfold supportedDivisorGysin
  rfl

theorem gysinX_L_support_of_divisorModel_forget (D : ProjectiveDivisorSupportModel)
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin D.restriction hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z) =
      D.ambient.gysinPushforward hAmbientP5L (hProjectiveOpen projectiveHypersurfaceComplement)
        hAmbient 10 (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL)
          rfl hAmbient hUC 10 z) := by
  have h := supportedDivisorGysin_forget (D₁ := D.ambient) (D₂ := D.restricted) D.restriction hAmbientP5L
    (hProjectiveOpen projectiveHypersurfaceComplement)
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z
  exact h

/-- Excision transports the constructed supported pushforward to the two projection charts. -/
def gysinX_L_support_excision_of_divisorModel (D : ProjectiveDivisorSupportModel) :
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 →ₗ[GenericField]
      H_dR_support (j := ambientP5L.homOfLE
        (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
          projectiveProjectionNeighbourhood))
        (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (hProjectiveOpen projectiveProjectionNeighbourhood)
        (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) 12 :=
  (projectiveCurveSupportExcision 12).toLinearMap.comp (gysinX_L_support_of_divisorModel D)

end ProjectiveSupportPair

/-!
The following sections construct the concrete divisor charts, their restriction to
its curve complement, the supported purity map, and ordinary Gysin base-change
naturality. The Künneth projection formula and the projective-to-finite-trace
comparison are still needed to prove the universal trace binding.
-/

section ProductDivisorCharts

open QcrSymbols QcrPfaffianFamily QcrGysinBinding QcrGysinClass QcrGysinBT
open scoped TensorProduct

variable {Y T : Scheme.{0}} {sY : Y ⟶ Spec (CommRingCat.of GenericField)}
  {sT : T ⟶ Spec (CommRingCat.of GenericField)}

/-- Sections on a product with the affine coefficient scheme. -/
def affineProductSectionsEquiv (D : KProdData sP sY sT)
    {V : Y.Opens} (hV : IsAffineOpen V) :
    Sec sP ⊤ ⊗[GenericField] Sec sY V ≃ₐ[GenericField] Sec sT (D.π₂ ⁻¹ᵁ V) :=
  (AlgEquiv.ofBijective (Algebra.TensorProduct.lift
    (secPullback D.h₁ (prodRect_le_fst D.π₁ D.π₂ ⊤ V))
    (secPullback D.h₂ (prodRect_le_snd D.π₁ D.π₂ ⊤ V))
    (fun _ _ ↦ Commute.all _ _)) (D.rect_bij (isAffineOpen_top P) hV)).trans
      (secEquivOfEq sT (by simp only [prodRect, Scheme.Hom.preimage_top, top_inf_eq]))

theorem affineProductSectionsEquiv_tmul (D : KProdData sP sY sT)
    {V : Y.Opens} (hV : IsAffineOpen V) (a : Sec sP ⊤) (b : Sec sY V) :
    affineProductSectionsEquiv D hV (a ⊗ₜ[GenericField] b) =
      secPullback D.h₁ (le_preimage_top D.π₁ _) a * secPullback D.h₂ le_rfl b := by
  change (secEquivOfEq sT (by simp only [prodRect, Scheme.Hom.preimage_top, top_inf_eq]))
    (_ * _) = _
  rw [map_mul]
  congr 1
  · change (D.π₁.appLE _ _ _ ≫ T.presheaf.map _).hom a = _
    rw [Scheme.Hom.appLE_map]
    rfl
  · change (D.π₂.appLE _ _ _ ≫ T.presheaf.map _).hom b = _
    rw [Scheme.Hom.appLE_map]
    rfl

/-- The chart ring is the original chart ring tensored with the Pfaffian field. -/
def pfaffianProductSectionsEquiv (D : KProdData sP sY sT)
    {V : Y.Opens} (hV : IsAffineOpen V) :
    Sec sY V ⊗[GenericField] PfaffianField ≃ₐ[GenericField] Sec sT (D.π₂ ⁻¹ᵁ V) :=
  (Algebra.TensorProduct.comm GenericField (Sec sY V) PfaffianField).trans
    ((Algebra.TensorProduct.congr coefficientSectionsEquiv.symm
      (AlgEquiv.refl (R := GenericField) (A₁ := Sec sY V))).trans
        (affineProductSectionsEquiv D hV))

theorem pfaffianProductSectionsEquiv_tmul_one (D : KProdData sP sY sT)
    {V : Y.Opens} (hV : IsAffineOpen V) (t : Sec sY V) :
    pfaffianProductSectionsEquiv D hV (t ⊗ₜ[GenericField] (1 : PfaffianField)) =
      secPullback D.h₂ le_rfl t := by
  change affineProductSectionsEquiv D hV
    (coefficientSectionsEquiv.symm 1 ⊗ₜ[GenericField] t) = _
  rw [affineProductSectionsEquiv_tmul, map_one, map_one, one_mul]

/-- Smoothness of a principal equation on the actual product chart, over the original base. -/
theorem productEquation_smooth (D : KProdData sP sY sT)
    {V : Y.Opens} (hV : IsAffineOpen V) {t : Sec sY V}
    (ht : IsSmoothPrincipal GenericField t) :
    IsSmoothPrincipal GenericField (secPullback D.h₂ le_rfl t) := by
  let := Algebra.TensorProduct.rightAlgebra (R := GenericField)
    (A := Sec sY V) (B := PfaffianField)
  have h := isSmoothPrincipal_of_pushout
    (T := Sec sY V ⊗[GenericField] PfaffianField) ht pfaffianKaehlerBasis
  have h' := isSmoothPrincipal_of_algEquiv (pfaffianProductSectionsEquiv D hV) h
  exact (pfaffianProductSectionsEquiv_tmul_one D hV t) ▸ h'

/-- The Jacobian affine cover after extension of the coefficient field. -/
def projectiveDivisorCover : FinAffineCover ambientP5L where
  m := QcrHypersurfaceBridge.jacobianAmbientCover.m
  open_ k := projectivePr5 ⁻¹ᵁ QcrHypersurfaceBridge.jacobianAmbientCover.open_ k
  isAffine k := (QcrHypersurfaceBridge.jacobianAmbientCover.isAffine k).preimage projectivePr5
  covers := projectivePr5.iSup_preimage_eq_top QcrHypersurfaceBridge.jacobianAmbientCover.covers

/-- The base-changed hypersurface equation on each Jacobian chart. -/
def projectiveDivisorEquation (k : Fin projectiveDivisorCover.m) :
    Sec sAmbientP5L (projectiveDivisorCover.open_ k) :=
  secPullback (KProdData.ofPullback sP (sProjSpace GenericField 5)).h₂ le_rfl
    (QcrHypersurfaceBridge.ambientChartSection k)

theorem projectiveDivisorEquation_smooth (k : Fin projectiveDivisorCover.m) :
    IsSmoothPrincipal GenericField (projectiveDivisorEquation k) :=
  productEquation_smooth (KProdData.ofPullback sP (sProjSpace GenericField 5))
    (QcrHypersurfaceBridge.jacobianAmbientCover.isAffine k)
    (QcrHypersurfaceBridge.ambientChartSection_smooth k)

theorem projectiveDivisorEquation_basicOpen (k : Fin projectiveDivisorCover.m) :
    ambientP5L.basicOpen (projectiveDivisorEquation k) =
      projectiveDivisorCover.open_ k ⊓ projectiveHypersurfaceComplement.ι.opensRange := by
  change Fin QcrHypersurfaceBridge.jacobianAmbientCover.m at k
  have h := Scheme.basicOpen_appLE projectivePr5 _ _ le_rfl
    (QcrHypersurfaceBridge.ambientChartSection k)
  change ambientP5L.basicOpen (projectiveDivisorEquation k) = _ at h
  have hU : QcrHypersurfaceBridge.jU.opensRange = QcrHypersurfaceBridge.complementOpen :=
    Scheme.Opens.opensRange_ι _
  rw [h, QcrHypersurfaceBridge.ambientChartSection_basicOpen, hU,
    Scheme.Opens.opensRange_ι]
  change projectiveDivisorCover.open_ k ⊓
      (projectiveDivisorCover.open_ k ⊓ projectiveHypersurfaceComplement) = _
  exact (inf_assoc _ _ _).symm.trans (congrArg (· ⊓ projectiveHypersurfaceComplement) (inf_idem _))

/-- The product chart of the hypersurface is the preimage of its ambient chart. -/
theorem productDivisorChart_preimage (V : P5_K.Opens) :
    prX ⁻¹ᵁ (iX ⁻¹ᵁ V) = ambientToProjective ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ V) :=
  (congrArg (fun f : ambientXL ⟶ P5_K ↦ f ⁻¹ᵁ V)
    ambientToProjective_comp_pr5).symm

/-- The product chart equivalences identify restriction to the hypersurface with
extension of scalars of its original quotient map. -/
theorem productDivisorSections_natural {V : P5_K.Opens} (hV : IsAffineOpen V)
    (x : Sec sP ⊤ ⊗[GenericField] Sec (sProjSpace GenericField 5) V) :
    affineProductSectionsEquiv ambientProductData (hV.preimage iX)
      (Algebra.TensorProduct.map (AlgHom.id GenericField (Sec sP ⊤))
        (secPullback QcrHypersurfaceBridge.iX_comp_sP5 le_rfl) x) =
      secPullback ambientToProjective_comp_structure (productDivisorChart_preimage V).le
        (affineProductSectionsEquiv (KProdData.ofPullback sP (sProjSpace GenericField 5)) hV x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, affineProductSectionsEquiv_tmul,
      affineProductSectionsEquiv_tmul]
    erw [map_mul]
    congr 1
    · change (prP.appLE ⊤ (prX ⁻¹ᵁ (iX ⁻¹ᵁ V)) (le_preimage_top prP _)).hom a =
        (projectivePrP.appLE ⊤ (projectivePr5 ⁻¹ᵁ V) (le_preimage_top projectivePrP _) ≫
          ambientToProjective.appLE (projectivePr5 ⁻¹ᵁ V) (prX ⁻¹ᵁ (iX ⁻¹ᵁ V))
            (productDivisorChart_preimage V).le).hom a
      rw [Scheme.Hom.appLE_comp_appLE]
      exact (congrArg (fun f : Γ(P, ⊤) ⟶ Γ(ambientXL, prX ⁻¹ᵁ (iX ⁻¹ᵁ V)) ↦ f.hom a)
        (KunnethPullbackAux.appLE_eq_of_eq ambientToProjective_comp_prP ⊤
          (prX ⁻¹ᵁ (iX ⁻¹ᵁ V)) (le_preimage_top (ambientToProjective ≫ projectivePrP) _))).symm
    · change (iX.appLE V (iX ⁻¹ᵁ V) le_rfl ≫
          prX.appLE (iX ⁻¹ᵁ V) (prX ⁻¹ᵁ (iX ⁻¹ᵁ V)) le_rfl).hom b =
        (projectivePr5.appLE V (projectivePr5 ⁻¹ᵁ V) le_rfl ≫
          ambientToProjective.appLE (projectivePr5 ⁻¹ᵁ V) (prX ⁻¹ᵁ (iX ⁻¹ᵁ V))
            (productDivisorChart_preimage V).le).hom b
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact (congrArg (fun f : Γ(P5_K, V) ⟶ Γ(ambientXL, prX ⁻¹ᵁ (iX ⁻¹ᵁ V)) ↦ f.hom b)
        (KunnethPullbackAux.appLE_eq_of_eq ambientToProjective_comp_pr5 V
          (prX ⁻¹ᵁ (iX ⁻¹ᵁ V)) (productDivisorChart_preimage V).le)).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact (map_add (secPullback ambientToProjective_comp_structure
      (productDivisorChart_preimage V).le) _ _).symm

/-- A quotient presentation on the exact inverse-image open computes the immersion ideal. -/
theorem immersionIdeal_of_quotient {M Z : Scheme.{0}}
    (i : Z ⟶ M) [IsClosedImmersion i]
    {sM : M ⟶ Spec (CommRingCat.of GenericField)}
    {sZ : Z ⟶ Spec (CommRingCat.of GenericField)} (hi : i ≫ sM = sZ)
    {V : M.Opens} (hV : IsAffineOpen V) {W : Z.Opens}
    (hW : W = i ⁻¹ᵁ V) (t : Sec sM V)
    (hq : IsAlgQuotBy (secPullback hi hW.le) t) :
    i.ker.ideal ⟨V, hV⟩ = Ideal.span {t} := by
  subst W
  rw [Scheme.Hom.ker_apply]
  change RingHom.ker (i.app V).hom = _
  exact (congrArg (fun f ↦ RingHom.ker f.hom) (i.appLE_eq_app (U := V))).symm.trans hq.ker_eq

theorem projectiveDivisorEquation_ideal (k : Fin projectiveDivisorCover.m) :
    ambientToProjective.ker.ideal
      ⟨projectiveDivisorCover.open_ k, projectiveDivisorCover.isAffine k⟩ =
        Ideal.span {projectiveDivisorEquation k} := by
  change Fin QcrHypersurfaceBridge.jacobianAmbientCover.m at k
  let V := QcrHypersurfaceBridge.jacobianAmbientCover.open_ k
  have hV : IsAffineOpen V := QcrHypersurfaceBridge.jacobianAmbientCover.isAffine k
  have hq := QcrHypersurfaceBridge.closedRestriction_isQuotient iX (sProjSpace GenericField 5)
    QcrHypersurfaceBridge.iX_comp_sP5 QcrHypersurfaceBridge.hypersurfaceIdeal
    QcrHypersurfaceBridge.hypersurfaceIdeal.ker_subschemeι hV
    (QcrHypersurfaceBridge.ambientChartSection k)
    (QcrHypersurfaceBridge.ambientChartSection_ideal k) (iX ⁻¹ᵁ V) rfl le_rfl
  have hbase := isAlgQuotBy_tensor _ _ hq (B := Sec sP ⊤)
  have hprod := isAlgQuotBy_of_equiv
    (affineProductSectionsEquiv (KProdData.ofPullback sP (sProjSpace GenericField 5)) hV)
    (affineProductSectionsEquiv ambientProductData (hV.preimage iX))
    (productDivisorSections_natural hV) hbase
  have ht : affineProductSectionsEquiv (KProdData.ofPullback sP (sProjSpace GenericField 5)) hV
      (Algebra.TensorProduct.includeRight (QcrHypersurfaceBridge.ambientChartSection k)) =
        projectiveDivisorEquation k := by
    change affineProductSectionsEquiv (KProdData.ofPullback sP (sProjSpace GenericField 5))
      (QcrHypersurfaceBridge.jacobianAmbientCover.isAffine k)
      (1 ⊗ₜ[GenericField] QcrHypersurfaceBridge.ambientChartSection k) = _
    rw [affineProductSectionsEquiv_tmul, map_one, one_mul]
    rfl
  rw [ht] at hprod
  exact immersionIdeal_of_quotient ambientToProjective ambientToProjective_comp_structure
    (projectiveDivisorCover.isAffine k) (productDivisorChart_preimage V)
    (projectiveDivisorEquation k) hprod

/-- Smooth logarithmic divisor data for the actual base-changed hypersurface immersion. -/
def projectiveHypersurfaceDivisorData : SmoothDivisorData (K := GenericField)
    (j := projectiveHypersurfaceComplement.ι) rfl ambientToProjective_comp_structure :=
  QcrHypersurfaceBridge.divisorFromAffineCover sAmbientP5L ambientToProjective.ker
    ambientToProjective rfl projectiveHypersurfaceComplement.ι rfl
    ambientToProjective_comp_structure projectiveDivisorCover projectiveDivisorEquation
    projectiveDivisorEquation_smooth projectiveDivisorEquation_ideal
    projectiveDivisorEquation_basicOpen

end ProductDivisorCharts

section RestrictedDivisorCharts

open QcrSymbols QcrGysinClass QcrGysinBT

/-- The square restricting the hypersurface immersion to the complement of the curve. -/
theorem ambientCurveComplementMap_isPullback :
    IsPullback ambientCurveComplementMap U_C.ι projectiveCurveComplement.ι
      ambientToProjective := by
  apply IsOpenImmersion.isPullback
  · exact (Scheme.Hom.resLE_comp_ι ambientToProjective _).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact ambientToProjective_preimage_curveComplement

instance ambientCurveComplementMap_isClosedImmersion :
    IsClosedImmersion ambientCurveComplementMap :=
  MorphismProperty.of_isPullback ambientCurveComplementMap_isPullback.flip
    (inferInstanceAs (IsClosedImmersion ambientToProjective))

instance projectiveComplementInCurveComplement_isOpenImmersion :
    IsOpenImmersion projectiveComplementInCurveComplement :=
  inferInstanceAs (IsOpenImmersion
    (ambientP5L.homOfLE projectiveHypersurfaceComplement_le_curveComplement))

theorem ambientCurveComplementMap_ker :
    ambientCurveComplementMap.ker = ambientToProjective.ker.comap projectiveCurveComplement.ι := by
  rw [← ambientCurveComplementMap_isPullback.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem projectiveComplementInCurveComplement_opensRange :
    projectiveComplementInCurveComplement.opensRange =
      projectiveCurveComplement.ι ⁻¹ᵁ projectiveHypersurfaceComplement :=
  Scheme.opensRange_homOfLE _

/-- An affine refinement is needed because deleting the curve need not preserve affineness. -/
def projectiveRestrictedCover : FinAffineCover projectiveCurveComplement.toScheme :=
  Classical.choose (FinAffineCover.exists_refining_preimage
    (hProjectiveOpen projectiveCurveComplement) projectiveCurveComplement.ι projectiveDivisorCover)

def projectiveRestrictedIndex : Fin projectiveRestrictedCover.m → Fin projectiveDivisorCover.m :=
  Classical.choose (Classical.choose_spec (FinAffineCover.exists_refining_preimage
    (hProjectiveOpen projectiveCurveComplement) projectiveCurveComplement.ι projectiveDivisorCover))

theorem projectiveRestrictedCover_le (k : Fin projectiveRestrictedCover.m) :
    projectiveRestrictedCover.open_ k ≤
      projectiveCurveComplement.ι ⁻¹ᵁ projectiveDivisorCover.open_ (projectiveRestrictedIndex k) :=
  Classical.choose_spec (Classical.choose_spec (FinAffineCover.exists_refining_preimage
    (hProjectiveOpen projectiveCurveComplement) projectiveCurveComplement.ι projectiveDivisorCover)) k

/-- Restrict the same equation to each affine chart of the curve complement. -/
def projectiveRestrictedEquation (k : Fin projectiveRestrictedCover.m) :
    Sec (projectiveCurveComplement.ι ≫ sAmbientP5L) (projectiveRestrictedCover.open_ k) :=
  secPullback rfl (projectiveRestrictedCover_le k)
    (projectiveDivisorEquation (projectiveRestrictedIndex k))

theorem projectiveRestrictedEquation_smooth (k : Fin projectiveRestrictedCover.m) :
    IsSmoothPrincipal GenericField (projectiveRestrictedEquation k) :=
  QcrHypersurfaceBridge.isSmoothPrincipal_of_etale _
    (projectiveCurveComplement.ι.etale_appLE
      (projectiveDivisorCover.isAffine (projectiveRestrictedIndex k))
      (projectiveRestrictedCover.isAffine k) (projectiveRestrictedCover_le k))
    (projectiveDivisorEquation_smooth (projectiveRestrictedIndex k))

theorem projectiveRestrictedEquation_ideal (k : Fin projectiveRestrictedCover.m) :
    ambientCurveComplementMap.ker.ideal
      ⟨projectiveRestrictedCover.open_ k, projectiveRestrictedCover.isAffine k⟩ =
        Ideal.span {projectiveRestrictedEquation k} := by
  rw [ambientCurveComplementMap_ker]
  have h := QcrHypersurfaceBridge.ideal_comap_appLE projectiveCurveComplement.ι
    ambientToProjective.ker (projectiveDivisorCover.isAffine (projectiveRestrictedIndex k))
    (projectiveRestrictedCover.isAffine k) (projectiveRestrictedCover_le k)
  refine h.symm.trans ?_
  exact (congrArg (Ideal.map (projectiveCurveComplement.ι.appLE _ _
    (projectiveRestrictedCover_le k)).hom)
      (projectiveDivisorEquation_ideal (projectiveRestrictedIndex k))).trans
        ((Ideal.map_span _ _).trans (congrArg Ideal.span (Set.image_singleton)))

theorem projectiveRestrictedEquation_basicOpen (k : Fin projectiveRestrictedCover.m) :
    projectiveCurveComplement.toScheme.basicOpen (projectiveRestrictedEquation k) =
      projectiveRestrictedCover.open_ k ⊓ projectiveComplementInCurveComplement.opensRange := by
  have h := Scheme.basicOpen_appLE projectiveCurveComplement.ι _ _
    (projectiveRestrictedCover_le k) (projectiveDivisorEquation (projectiveRestrictedIndex k))
  change projectiveCurveComplement.toScheme.basicOpen (projectiveRestrictedEquation k) = _ at h
  rw [h, projectiveDivisorEquation_basicOpen, Scheme.Opens.opensRange_ι,
    Scheme.Hom.preimage_inf, ← inf_assoc, inf_eq_left.mpr (projectiveRestrictedCover_le k),
    projectiveComplementInCurveComplement_opensRange]

/-- The actual logarithmic divisor data on the complement of the incidence curve. -/
def projectiveRestrictedDivisorData : SmoothDivisorData (K := GenericField)
    projectiveComplementInCurveComplement_comp_structure ambientCurveComplementMap_comp_structure :=
  QcrHypersurfaceBridge.divisorFromAffineCover
    (projectiveCurveComplement.ι ≫ sAmbientP5L) ambientCurveComplementMap.ker
    ambientCurveComplementMap rfl projectiveComplementInCurveComplement
    projectiveComplementInCurveComplement_comp_structure ambientCurveComplementMap_comp_structure
    projectiveRestrictedCover projectiveRestrictedEquation projectiveRestrictedEquation_smooth
    projectiveRestrictedEquation_ideal projectiveRestrictedEquation_basicOpen

theorem projectiveComplementInCurveComplement_square :
    projectiveComplementInCurveComplement ≫ projectiveCurveComplement.ι =
      projectiveHypersurfaceComplement.ι :=
  Scheme.homOfLE_ι _ _

theorem ambientCurveComplementMap_square :
    ambientCurveComplementMap ≫ projectiveCurveComplement.ι = U_C.ι ≫ ambientToProjective :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The local equations on both support pairs agree under restriction, with unit one. -/
def projectiveDivisorRestrictionHom : SmoothDivisorHom
    projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
    (fM := projectiveCurveComplement.ι) rfl
    (fU := 𝟙 projectiveHypersurfaceComplement.toScheme) (Category.id_comp _)
    (fZ := U_C.ι) rfl where
  hsqU := (Category.id_comp _).trans projectiveComplementInCurveComplement_square.symm
  hsqZ := ambientCurveComplementMap_square.symm
  ρ := projectiveRestrictedIndex
  hρM := projectiveRestrictedCover_le
  hρU k := by
    have h := projectiveComplementInCurveComplement.preimage_mono (projectiveRestrictedCover_le k)
    change projectiveComplementInCurveComplement ⁻¹ᵁ projectiveRestrictedCover.open_ k ≤
      (projectiveComplementInCurveComplement ≫ projectiveCurveComplement.ι) ⁻¹ᵁ
        projectiveDivisorCover.open_ (projectiveRestrictedIndex k) at h
    rw [projectiveComplementInCurveComplement_square] at h
    exact h
  hρZ k := by
    have h := ambientCurveComplementMap.preimage_mono (projectiveRestrictedCover_le k)
    change ambientCurveComplementMap ⁻¹ᵁ projectiveRestrictedCover.open_ k ≤
      (ambientCurveComplementMap ≫ projectiveCurveComplement.ι) ⁻¹ᵁ
        projectiveDivisorCover.open_ (projectiveRestrictedIndex k) at h
    rw [ambientCurveComplementMap_square] at h
    exact h
  hUnit {q} α := by
    change Fin (q + 1) → Fin projectiveRestrictedCover.m at α
    refine ⟨1, ?_⟩
    simp only [Units.val_one, one_mul]
    change secPullback rfl _
      (secRes sAmbientP5L (opensInter_le projectiveDivisorCover.open_
        (projectiveRestrictedIndex ∘ α) 0) (projectiveDivisorEquation _)) =
      secRes (projectiveCurveComplement.ι ≫ sAmbientP5L)
        (opensInter_le projectiveRestrictedCover.open_ α 0)
        (secPullback rfl (projectiveRestrictedCover_le (α 0)) (projectiveDivisorEquation _))
    exact (congrArg (fun f ↦ f (projectiveDivisorEquation (projectiveRestrictedIndex (α 0))))
      (secRes_comp_secPullback (rfl : projectiveCurveComplement.ι ≫ sAmbientP5L = _)
        (opensInter_le projectiveDivisorCover.open_ (projectiveRestrictedIndex ∘ α) 0)
        (opensInter_le projectiveRestrictedCover.open_ α 0) _
        (projectiveRestrictedCover_le (α 0)))).symm

/-- Concrete divisor data for the supported Gysin map, constructed from the hypersurface equations. -/
def projectiveDivisorSupportModel : ProjectiveDivisorSupportModel where
  ambient := projectiveHypersurfaceDivisorData
  restricted := projectiveRestrictedDivisorData
  restriction := projectiveDivisorRestrictionHom

end RestrictedDivisorCharts

section ConcreteGysin

open QcrSymbols QcrGysinClass QcrGysinBT

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] SmoothDivisorData.gysinPushforward supportedDivisorGysin
attribute [local irreducible] projectiveCurveSupportExcision
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL

/-- The supported divisor Gysin map for the actual incidence support. -/
def gysinX_L_support :
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 →ₗ[GenericField]
      H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 :=
  supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC

/-- Purity identifies the actual supported cohomology groups in degrees ten and twelve. -/
def gysinX_L_supportEquiv :
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 ≃ₗ[GenericField]
      H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 :=
  supportedDivisorGysinEquiv projectiveDivisorRestrictionHom hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
    (projectiveComplementRestriction_isQuasiIso projectiveDivisorSupportModel)

/-- Forgetting incidence support recovers the Gysin map of the constructed hypersurface divisor. -/
theorem gysinX_L_support_forget
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z) =
      projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
        (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient 10
          (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 z) := by
  have h := supportedDivisorGysin_forget
    (D₁ := projectiveHypersurfaceDivisorData) (D₂ := projectiveRestrictedDivisorData)
    projectiveDivisorRestrictionHom hAmbientP5L
    (hProjectiveOpen projectiveHypersurfaceComplement)
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z
  exact h

/-- The supported pushforward transported to the two projection charts. -/
def gysinX_L_support_excision :
    H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 →ₗ[GenericField]
      H_dR_support (j := ambientP5L.homOfLE
        (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
          projectiveProjectionNeighbourhood))
        (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (hProjectiveOpen projectiveProjectionNeighbourhood)
        (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) 12 :=
  gysinX_L_support_excision_of_divisorModel projectiveDivisorSupportModel

end ConcreteGysin

section DivisorBaseChangeNaturality

open QcrSymbols QcrGysinClass QcrGysinBT

attribute [local irreducible] H_dR H_dR_pullback H_dR.addCommGroup H_dR.module
attribute [local irreducible] SmoothDivisorData.gysinPushforward

theorem projectivePr5_comp_structure :
    projectivePr5 ≫ sProjSpace GenericField 5 = sAmbientP5L :=
  (KProdData.ofPullback sP sP5).h₂

/-- Projection of the base-changed hypersurface complement to the original complement. -/
def projectiveComplementPr5 :
    projectiveHypersurfaceComplement.toScheme ⟶ QcrHypersurfaceBridge.U_X :=
  projectivePr5 ∣_ QcrHypersurfaceBridge.complementOpen

theorem projectiveComplementPr5_square :
    projectiveComplementPr5 ≫ QcrHypersurfaceBridge.jU =
      projectiveHypersurfaceComplement.ι ≫ projectivePr5 :=
  morphismRestrict_ι _ _

theorem projectiveComplementPr5_comp_structure :
    projectiveComplementPr5 ≫ QcrHypersurfaceBridge.sU =
      projectiveHypersurfaceComplement.ι ≫ sAmbientP5L := by
  change projectiveComplementPr5 ≫ (QcrHypersurfaceBridge.jU ≫ sProjSpace GenericField 5) = _
  rw [← Category.assoc, projectiveComplementPr5_square, Category.assoc,
    projectivePr5_comp_structure]

/-- The actual product divisor is a morphism of logarithmic divisor data over the original one. -/
def projectiveDivisorBaseChangeHom : SmoothDivisorHom
    QcrHypersurfaceBridge.hypersurfaceDivisorData projectiveHypersurfaceDivisorData
    projectivePr5_comp_structure projectiveComplementPr5_comp_structure prX_comp_sX where
  hsqU := projectiveComplementPr5_square
  hsqZ := ambientToProjective_comp_pr5.symm
  ρ := id
  hρM _ := le_rfl
  hρU k := by
    change projectiveHypersurfaceComplement.ι ⁻¹ᵁ
        (projectivePr5 ⁻¹ᵁ QcrHypersurfaceBridge.jacobianAmbientCover.open_ k) ≤
      projectiveComplementPr5 ⁻¹ᵁ
        (QcrHypersurfaceBridge.jU ⁻¹ᵁ QcrHypersurfaceBridge.jacobianAmbientCover.open_ k)
    exact (congrArg (fun f ↦ f ⁻¹ᵁ QcrHypersurfaceBridge.jacobianAmbientCover.open_ k)
      projectiveComplementPr5_square).ge
  hρZ k := by
    change ambientToProjective ⁻¹ᵁ
        (projectivePr5 ⁻¹ᵁ QcrHypersurfaceBridge.jacobianAmbientCover.open_ k) ≤
      prX ⁻¹ᵁ (iX ⁻¹ᵁ QcrHypersurfaceBridge.jacobianAmbientCover.open_ k)
    exact (productDivisorChart_preimage _).ge
  hUnit {q} α := by
    change Fin (q + 1) → Fin projectiveDivisorCover.m at α
    refine ⟨1, ?_⟩
    simp only [Units.val_one, one_mul]
    change secPullback projectivePr5_comp_structure _
      (secRes (sProjSpace GenericField 5)
        (opensInter_le QcrHypersurfaceBridge.jacobianAmbientCover.open_ α 0)
          (QcrHypersurfaceBridge.ambientChartSection (α 0))) =
      secRes sAmbientP5L (opensInter_le projectiveDivisorCover.open_ α 0)
        (secPullback projectivePr5_comp_structure le_rfl
          (QcrHypersurfaceBridge.ambientChartSection (α 0)))
    exact (congrArg (fun f ↦ f (QcrHypersurfaceBridge.ambientChartSection (α 0)))
      (secRes_comp_secPullback projectivePr5_comp_structure
        (opensInter_le QcrHypersurfaceBridge.jacobianAmbientCover.open_ α 0)
        (opensInter_le projectiveDivisorCover.open_ α 0) _ le_rfl)).symm

attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveDivisorBaseChangeHom
attribute [local irreducible] QcrHypersurfaceBridge.hypersurfaceDivisorData
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL

/-- Ordinary Gysin commutes with the actual coefficient-field base change. -/
theorem projectiveGysin_pullback (n : ℕ) (z : H_dR sX hX (Int.ofNat n)) :
    projectiveHypersurfaceDivisorData.gysinPushforward hAmbientP5L
        (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient n
        (H_dR_pullback prX_comp_sX hAmbient hX (Int.ofNat n) z) =
      H_dR_pullback projectivePr5_comp_structure hAmbientP5L hP5 (Int.ofNat (n + 2))
        (QcrHypersurfaceBridge.hypersurfaceDivisorData.gysinPushforward hP5
          QcrHypersurfaceBridge.hU hX n z) := by
  have h := projectiveDivisorBaseChangeHom.gysinPushforward_natural hP5
    QcrHypersurfaceBridge.hU hX hAmbientP5L
    (hProjectiveOpen projectiveHypersurfaceComplement) hAmbient n z
  exact h.symm

end DivisorBaseChangeNaturality

end QcrGysinBTFinal

end

end

section

/-!
# Logarithmic residue and cup products

Regular Čech–de Rham cochains act on the logarithmic complex and its mapping fiber.
Poincaré residue commutes with the right cup product, including degree transports
and the zero-form summand. The mapping-fiber comparison preserves supported cup
products on cohomology.

The Gysin–Künneth identification and the comparison of global projective trace with
finite differential trace and Laurent residue remain unproved in this module.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrHypersurfaceResidue

namespace QcrGysinBTSealed

universe u

section Helpers

private theorem nat_succ_add_comm (p q : ℕ) : (p + 1) + q = p + q + 1 :=
  Nat.add_right_comm p 1 q

private theorem nat_cup_deg {p q m n p₁ : ℕ} (h : p + q = m + n)
    (h1 : p₁ ≤ p) (h2 : p₁ ≤ m) (h3 : m - p₁ ≤ q) :
    (p - p₁) + (q - (m - p₁)) = n := by
  have hL : p₁ + (m - p₁) + ((p - p₁) + (q - (m - p₁))) = p + q := by
    rw [Nat.add_add_add_comm, Nat.add_sub_of_le h1, Nat.add_sub_of_le h3]
  rw [Nat.add_sub_of_le h2, h] at hL
  exact Nat.add_left_cancel hL

private theorem ring_log_diff_aux {E₁ E₂ B : Type u} [Ring E₁] [Ring E₂]
    [CommRing B] [Module B E₂] [IsScalarTower B E₂ E₂] [SMulCommClass B ℤ E₂]
    (φ : E₁ →+* E₂) (dA : E₁ → E₁) (dB : E₂ → E₂) (par : E₂ → E₂)
    (c : B) (s : ℤ) (x y η : E₁) (w : E₂)
    (hx : φ x = c • w) (hy : φ y = c • dB w)
    (hφd : dB (φ η) = φ (dA η))
    (hleib : dB (w * φ η) = dB w * φ η + par w * dB (φ η))
    (hpar : par w = s • w) :
    φ (y * η + s • (x * dA η)) = c • dB (w * φ η) := by
  rw [map_add, map_mul, map_zsmul, map_mul, hy, hx, hleib, hpar, hφd,
    smul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_comm c s]

private theorem ring_unit_inv_smul {B M : Type u} [CommRing B] [AddCommMonoid M]
    [Module B M] (u : Bˣ) {c : B} (hu : (u : B) = c) (z : M) :
    c • ((↑u⁻¹ : B) • z) = z := by
  rw [← hu, smul_smul, Units.mul_inv, one_smul]

private theorem ring_sq_zero_smul {B E : Type u} [CommRing B] [Ring E]
    [Module B E] [SMulCommClass B E E] [IsScalarTower B E E]
    (u : B) (d z w : E) (hw : w = d * z) (hd : d * d = 0) :
    d * (u • w) = 0 := by
  rw [hw, mul_smul_comm, ← mul_assoc, hd, zero_mul, smul_zero]

private theorem ring_pow_one_leib {B E : Type u} [CommRing B] [Ring E] [Module B E]
    (c : B) (d : E → E) (x dterm : E)
    (h : d (c ^ 1 • x) = (((1 : ℕ) : B) * c ^ (1 - 1)) • dterm + c ^ 1 • d x) :
    d (c • x) = dterm + c • d x := by
  rw [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul] at h
  exact h

private theorem ring_zero_add_cancel {M : Type u} [AddCommMonoid M]
    {a b c : M} (h1 : a = b + c) (h2 : b = 0) : a = c := by
  rw [h2, zero_add] at h1
  exact h1

private theorem mod_smul_sub_add {B M : Type u} [CommRing B] [AddCommGroup M]
    [Module B M] (c : B) (w v : M) :
    c • w = c • v + c • (w - v) := by
  rw [← smul_add, add_sub_cancel]

private theorem ring_dt_mul_aux {A E₁ E₂ B : Type u} [CommRing A] [CommRing B]
    [Ring E₁] [Ring E₂] [Module A E₁] [Module B E₂]
    [IsScalarTower A E₁ E₁] [IsScalarTower B E₂ E₂]
    (φ : E₁ →+* E₂) (c : B) (t : A) (d a b η : E₁) (w lw : E₂)
    (hlw : lw = w * φ η) (hab : c • w = φ (d * a + t • b)) :
    c • lw = φ (d * (a * η) + t • (b * η)) := by
  rw [hlw, ← smul_mul_assoc, hab, ← map_mul, add_mul, smul_mul_assoc, mul_assoc]

private theorem ring_neg_mul_leibniz {E : Type u} [Ring E]
    (d par : E → E) (x y : E)
    (hleib : d (x * y) = d x * y + par x * d y) (hpar : par x = -x) (hdx : d x = 0) :
    -(x * d y) = d (x * y) := by
  rw [hleib, hdx, zero_mul, zero_add, hpar, neg_mul]

private theorem ring_zsmul_mul_map {E₁ E₂ : Type u} [Ring E₁] [Ring E₂]
    (φ : E₁ →+* E₂) (s : ℤ) (a b : E₁) (w lw : E₂)
    (ha : φ a = w) (hlw : lw = s • (w * φ b)) :
    φ (s • (a * b)) = lw := by
  rw [map_zsmul, map_mul, ha, hlw]

private theorem lin_sum_zsmul_eq {K M N : Type u} {ι : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {S : Submodule K M} (L : S →ₗ[K] N) (s : Finset ι) (c : ι → ℤ)
    (f : ι → M) (hf : ∀ k, f k ∈ S) (g : ι → N)
    (h : ∀ k, L ⟨f k, hf k⟩ = g k) (z : S) (hz : z.1 = ∑ k ∈ s, c k • f k) :
    L z = ∑ k ∈ s, c k • g k := by
  have hz' : z = ∑ k ∈ s, c k • (⟨f k, hf k⟩ : S) := by
    apply Subtype.ext
    change z.1 = S.subtype _
    rw [hz, map_sum]
    rfl
  rw [hz', map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, h k]

private def mkBilinearOfInj {K M₁ M₂ N N' : Type u} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']
    (F : M₁ →ₗ[K] M₂ →ₗ[K] N) (i : N' →ₗ[K] N) (hi : Function.Injective i)
    (g : M₁ → M₂ → N') (hg : ∀ x y, i (g x y) = F x y) :
    M₁ →ₗ[K] M₂ →ₗ[K] N' where
  toFun x :=
    { toFun := g x
      map_add' := fun y₁ y₂ => hi <| (hg x (y₁ + y₂)).trans <|
        ((F x).map_add y₁ y₂).trans <|
          (congrArg₂ (· + ·) (hg x y₁).symm (hg x y₂).symm).trans (i.map_add _ _).symm
      map_smul' := fun c y => hi <| (hg x (c • y)).trans <|
        ((F x).map_smul c y).trans <|
          (congrArg (c • ·) (hg x y).symm).trans (i.map_smul c _).symm }
  map_add' x₁ x₂ := LinearMap.ext fun y => hi <| (hg (x₁ + x₂) y).trans <|
    (LinearMap.congr_fun (F.map_add x₁ x₂) y).trans <|
      (congrArg₂ (· + ·) (hg x₁ y).symm (hg x₂ y).symm).trans (i.map_add _ _).symm
  map_smul' c x := LinearMap.ext fun y => hi <| (hg (c • x) y).trans <|
    (LinearMap.congr_fun (F.map_smul c x) y).trans <|
      (congrArg (c • ·) (hg x y).symm).trans (i.map_smul c _).symm

private def dMap {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (p : ℕ) (x : deRhamModule K A p) :
    deRhamModule K B p := deRhamMap φ p x

private def dWedge {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (p q : ℕ) (x : deRhamModule K A p) (y : deRhamModule K A q) :
    deRhamModule K A (p + q) := deRhamWedge K A p q x y

private theorem dWedge_val {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (p q : ℕ) (x : deRhamModule K A p) (y : deRhamModule K A q) :
    (deRhamWedge K A p q x y).1 = x.1 * y.1 := rfl

private def dSecRes {K : Type u} [CommRing K] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (CommRingCat.of K)) {U V : Y.Opens} (h : U ≤ V) (p : ℕ)
    (x : deRhamSec sY V p) : deRhamSec sY U p := deRhamSecRes sY h p x

end Helpers

section LocalProjection

variable {K A B C : Type u} [Field K] [CharZero K]
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]
variable {f : A →ₐ[K] B} {g : A →ₐ[K] C} {t : A}

omit [CharZero K] in
/-- A regular right factor preserves logarithmic poles, including the differential condition. -/
theorem logForms_wedge_regular (p q : ℕ) (ω : logForms (K := K) f t p)
    (η : deRhamModule K A q) :
    deRhamWedge K B p q ω.1 (deRhamMap f q η) ∈ logForms (K := K) f t (p + q) := by
  obtain ⟨x, hx⟩ := ω.2.1
  obtain ⟨y, hy⟩ := ω.2.2
  refine ⟨⟨deRhamWedge K A p q x η, ?_⟩, ?_⟩
  · exact (deRhamMap_wedge f p q x η).trans <|
      (congrArg (fun z => deRhamWedge K B p q z (deRhamMap f q η)) hx).trans <|
        LinearMap.congr_fun ((deRhamWedge K B p q).map_smul (f t) ω.1) _
  · have hyη : y.1 * η.1 ∈ ⋀[A]^(p + q + 1) (KaehlerDifferential K A) :=
      nat_succ_add_comm p q ▸ SetLike.GradedMul.mul_mem y.2 η.2
    have hxη : x.1 * (deRhamDiff K A q η).1 ∈
        ⋀[A]^(p + q + 1) (KaehlerDifferential K A) :=
      (Nat.add_assoc p q 1).symm ▸ SetLike.GradedMul.mul_mem x.2 (deRhamDiff K A q η).2
    refine ⟨⟨y.1 * η.1 + (-1 : ℤ) ^ p • (x.1 * (deRhamDiff K A q η).1),
      Submodule.add_mem _ hyη (zsmul_mem hxη _)⟩, Subtype.ext ?_⟩
    exact ring_log_diff_aux (deRhamAlgMap f).toRingHom
      (deRhamTotalDiff K A) (deRhamTotalDiff K B) (deRhamParity K B)
      (f t) ((-1 : ℤ) ^ p) x.1 y.1 η.1 ω.1.1
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)
      (deRhamAlgMap_totalDiff f η.1).symm
      (deRhamTotalDiff_mul K B ω.1.1 _)
      (deRhamParity_mem_exteriorPower K B ω.1.2)

omit [CharZero K] in
private theorem localDlogLift_mem (hf : IsAlgLocAway f t) (p : ℕ) (η : deRhamModule K A p) :
    ((↑hf.map_unit.unit⁻¹ : B) • dMap f (p + 1) (dtWedge (K := K) t p η)) ∈
      logForms (K := K) f t (p + 1) := by
  let u : Bˣ := hf.map_unit.unit
  have hu : (u : B) = f t := hf.map_unit.unit_spec
  let ω := (↑u⁻¹ : B) • dMap f (p + 1) (dtWedge (K := K) t p η)
  have hω : f t • ω = dMap f (p + 1) (dtWedge (K := K) t p η) :=
    ring_unit_inv_smul u hu _
  refine ⟨⟨dtWedge (K := K) t p η, hω.symm⟩,
    ⟨-dtWedge (K := K) t (p + 1) (deRhamDiff K A p η), ?_⟩⟩
  have hdt : dtWedge (K := K) (f t) (p + 1) ω = 0 := Subtype.ext <|
    ring_sq_zero_smul (↑u⁻¹ : B) (ExteriorAlgebra.ι B (KaehlerDifferential.D K B (f t)))
      (deRhamMap f p η).1 (deRhamMap f (p + 1) (dtWedge (K := K) t p η)).1
      (congrArg Subtype.val (deRhamMap_dtWedge (K := K) f t p η))
      (ExteriorAlgebra.ι_sq_zero _)
  have hd : deRhamDiff K B (p + 1) (f t • ω) = f t • deRhamDiff K B (p + 1) ω :=
    ring_zero_add_cancel
      (Subtype.ext (ring_pow_one_leib (f t) (deRhamTotalDiff K B) ω.1 _
        (deRhamTotalDiff_pow_smul (K := K) (f t) 1 ω.1)))
      hdt
  have hneg : -dtWedge (K := K) t (p + 1) (deRhamDiff K A p η) =
      deRhamDiff K A (p + 1) (dtWedge (K := K) t p η) := Subtype.ext <|
    ring_neg_mul_leibniz (deRhamTotalDiff K A) (deRhamParity K A)
      (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t)) η.1
      (deRhamTotalDiff_mul K A _ _) (deRhamParity_ι K A _) (deRhamTotalDiff_ι_D K A t)
  exact (congrArg (deRhamMap f (p + 2)) hneg).trans <|
    (deRhamMap_diff f (p + 1) (dtWedge (K := K) t p η)).trans <|
      (congrArg (deRhamDiff K B (p + 1)) hω.symm).trans hd

/-- A logarithmic lift of a regular form, normalized by its cleared numerator. -/
def localDlogLift (hf : IsAlgLocAway f t) (p : ℕ) (η : deRhamModule K A p) :
    logForms (K := K) f t (p + 1) :=
  ⟨(↑hf.map_unit.unit⁻¹ : B) • dMap f (p + 1) (dtWedge (K := K) t p η),
    localDlogLift_mem hf p η⟩

omit [CharZero K] in
theorem localDlogLift_cleared (hf : IsAlgLocAway f t) (p : ℕ) (η : deRhamModule K A p) :
    f t • (localDlogLift hf p η).1 = deRhamMap f (p + 1) (dtWedge (K := K) t p η) :=
  ring_unit_inv_smul hf.map_unit.unit hf.map_unit.unit_spec _

theorem localRes_localDlogLift (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p : ℕ) (η : deRhamModule K A p) :
    localRes f g t hf hg hs p (localDlogLift hf p η) = deRhamMap g p η :=
  localRes_spec hf hg hs p _ η 0
    ((localDlogLift_cleared hf p η).trans <|
      congrArg (deRhamMap f (p + 1)) ((add_zero _).symm.trans (congrArg (_ + ·) (smul_zero t).symm)))

/-- Every logarithmic form has a global numerator decomposition on the chosen affine chart. -/
theorem logForm_decomposition (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p : ℕ) (ω : logForms (K := K) f t (p + 1)) :
    ∃ (η : deRhamModule K A p) (γ : deRhamModule K A (p + 1)),
      f t • ω.1 = deRhamMap f (p + 1) (dtWedge (K := K) t p η + t • γ) := by
  obtain ⟨η, hη⟩ := deRhamMap_surjective_of_surjective hg.surj p (localRes f g t hf hg hs p ω)
  have hz : localRes f g t hf hg hs p (ω - localDlogLift hf p η) = 0 :=
    (map_sub (localRes f g t hf hg hs p) ω (localDlogLift hf p η)).trans
      (sub_eq_zero.mpr (hη.symm.trans (localRes_localDlogLift hf hg hs p η).symm))
  obtain ⟨γ, hγ⟩ := ((localRes_exact hf hg hs).2 p (ω - localDlogLift hf p η)).mp hz
  refine ⟨η, γ, ?_⟩
  exact (mod_smul_sub_add (f t) ω.1 (localDlogLift hf p η).1).trans <|
    (congrArg₂ (· + ·) (localDlogLift_cleared hf p η)
      ((deRhamMap_smul f (p + 1) t γ).trans (congrArg (f t • ·) hγ)).symm).trans
      (map_add (deRhamMap f (p + 1)) _ _).symm

/-- Change only the displayed degree of a logarithmic form. -/
def logFormCast {p q : ℕ} (h : p = q) (ω : logForms (K := K) f t p) :
    logForms (K := K) f t q := h ▸ ω

omit [CharZero K] in
theorem logFormCast_coe {p q : ℕ} (h : p = q) (ω : logForms (K := K) f t p) :
    (logFormCast h ω).1.1 = ω.1.1 := by
  subst q
  rfl

/-- Right multiplication by a regular form, with the residue degree made explicit. -/
def logWedgeRight (p q : ℕ) (ω : logForms (K := K) f t (p + 1))
    (η : deRhamModule K A q) : logForms (K := K) f t (p + q + 1) :=
  logFormCast (nat_succ_add_comm p q)
    ⟨dWedge (p + 1) q ω.1 (dMap f q η), logForms_wedge_regular (p + 1) q ω η⟩

omit [CharZero K] in
theorem logWedgeRight_coe (p q : ℕ) (ω : logForms (K := K) f t (p + 1))
    (η : deRhamModule K A q) :
    (logWedgeRight p q ω η).1.1 = ω.1.1 * (deRhamMap f q η).1 :=
  logFormCast_coe _ _

/-- Local Poincaré residue satisfies the right projection formula, with no condition
on the exterior derivative of the regular factor. -/
theorem localRes_wedge_right (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p q : ℕ)
    (ω : logForms (K := K) f t (p + 1)) (η : deRhamModule K A q) :
    localRes f g t hf hg hs (p + q) (logWedgeRight p q ω η) =
      deRhamWedge K C p q (localRes f g t hf hg hs p ω) (deRhamMap g q η) := by
  obtain ⟨a, b, hab⟩ := logForm_decomposition hf hg hs p ω
  let bη : deRhamModule K A (p + q + 1) :=
    ⟨b.1 * η.1, nat_succ_add_comm p q ▸ SetLike.GradedMul.mul_mem b.2 η.2⟩
  have hprod : f t • (logWedgeRight p q ω η).1 =
      deRhamMap f (p + q + 1) (dtWedge (K := K) t (p + q)
        (deRhamWedge K A p q a η) + t • bη) := Subtype.ext <|
    ring_dt_mul_aux (deRhamAlgMap f).toRingHom (f t) t
      (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t)) a.1 b.1 η.1 ω.1.1
      (logWedgeRight p q ω η).1.1 (logWedgeRight_coe p q ω η) (congrArg Subtype.val hab)
  exact (localRes_spec hf hg hs (p + q) _ _ bη hprod).trans <|
    (deRhamMap_wedge g p q a η).trans <|
      congrArg (fun z => deRhamWedge K C p q z (deRhamMap g q η))
        (localRes_spec hf hg hs p ω a b hab).symm

private theorem localRes_eq_smul_wedge (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p₁ p₂ : ℕ) (s : ℤ)
    (front : logForms (K := K) f t (p₁ + 1)) (back : deRhamModule K A p₂)
    (w : logForms (K := K) f t (p₁ + p₂ + 1))
    (hw : w.1.1 = s • (front.1.1 * (deRhamMap f p₂ back).1)) :
    localRes f g t hf hg hs (p₁ + p₂) w =
      s • deRhamWedge K C p₁ p₂ (localRes f g t hf hg hs p₁ front) (deRhamMap g p₂ back) := by
  have hlog : w = s • logWedgeRight p₁ p₂ front back :=
    Subtype.ext (Subtype.ext (hw.trans (congrArg (s • ·) (logWedgeRight_coe p₁ p₂ front back)).symm))
  exact (congrArg (localRes f g t hf hg hs (p₁ + p₂)) hlog).trans <|
    (map_zsmul (localRes f g t hf hg hs (p₁ + p₂)) s _).trans <|
      congrArg (s • ·) (localRes_wedge_right hf hg hs p₁ p₂ front back)

private theorem localRes_zero_of_smul_wedge (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p : ℕ) (s : ℤ)
    (front : logForms (K := K) f t 0) (back : deRhamModule K A (p + 1))
    (w : logForms (K := K) f t (p + 1))
    (hw : w.1.1 = s • (front.1.1 * (deRhamMap f (p + 1) back).1)) :
    localRes f g t hf hg hs p w = 0 := by
  obtain ⟨a, ha⟩ := (localRes_exact hf hg hs).1 front
  exact ((localRes_exact hf hg hs).2 p w).mpr
    ⟨s • (⟨a.1 * back.1, by simpa only [Nat.zero_add] using SetLike.GradedMul.mul_mem a.2 back.2⟩ :
        deRhamModule K A (p + 1)),
      Subtype.ext <| ring_zsmul_mul_map (deRhamAlgMap f).toRingHom s a.1 back.1 front.1.1 w.1.1
        (congrArg Subtype.val ha) hw⟩

private def locResVal (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p : ℕ) (ω : deRhamModule K B (p + 1))
    (hω : ω ∈ logForms (K := K) f t (p + 1)) : deRhamModule K C p :=
  localRes f g t hf hg hs p ⟨ω, hω⟩

private theorem locResVal_add (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p : ℕ) (x y : deRhamModule K B (p + 1))
    (hx : x ∈ logForms (K := K) f t (p + 1)) (hy : y ∈ logForms (K := K) f t (p + 1))
    (hxy : x + y ∈ logForms (K := K) f t (p + 1)) :
    locResVal hf hg hs p (x + y) hxy = locResVal hf hg hs p x hx + locResVal hf hg hs p y hy :=
  map_add (localRes f g t hf hg hs p) ⟨x, hx⟩ ⟨y, hy⟩

private theorem locResVal_smul (hf : IsAlgLocAway f t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal K t) (p : ℕ) (c : K) (x : deRhamModule K B (p + 1))
    (hx : x ∈ logForms (K := K) f t (p + 1)) (hcx : c • x ∈ logForms (K := K) f t (p + 1)) :
    locResVal hf hg hs p (c • x) hcx = c • locResVal hf hg hs p x hx :=
  map_smul (localRes f g t hf hg hs p) c ⟨x, hx⟩

private def logWedgeRightVal (p q : ℕ) (ω : deRhamModule K B (p + 1))
    (hω : ω ∈ logForms (K := K) f t (p + 1)) (η : deRhamModule K A q) :
    deRhamModule K B (p + q + 1) :=
  (logWedgeRight p q ⟨ω, hω⟩ η).1

omit [CharZero K] in
private theorem logWedgeRightMem (p q : ℕ) (ω : deRhamModule K B (p + 1))
    (hω : ω ∈ logForms (K := K) f t (p + 1)) (η : deRhamModule K A q) :
    logWedgeRightVal p q ω hω η ∈ logForms (K := K) f t (p + q + 1) :=
  (logWedgeRight p q ⟨ω, hω⟩ η).2

end LocalProjection

section CupComponents

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap deRhamWedge

variable {K : Type u} [CommRing K] {Y : Scheme.{u}}

private theorem inter_finCongr {m q₁ q₂ : ℕ} (V : Fin m → Y.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply TopologicalSpace.Opens.ext
  ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    simpa only [Equiv.apply_symm_apply] using hz ((finCongr h).symm k)⟩

private def formCast {A : Type u} [CommRing A] [Algebra K A] {p p' : ℕ} (h : p = p') :
    deRhamModule K A p →ₗ[K] deRhamModule K A p' := h ▸ LinearMap.id

private def formCastFn {A : Type u} [CommRing A] [Algebra K A] {p p' : ℕ} (h : p = p')
    (x : deRhamModule K A p) : deRhamModule K A p' := formCast (K := K) h x

/-- The individual summand in the total Alexander–Whitney cup product, with its
form and Čech degrees explicitly transported. -/
def cupComponent (sY : Y ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover Y)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sY V.open_ p₁ q₁) (y : cechObj sY V.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin V.m) : deRhamSec sY (V.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin V.m := α ∘ finCongr (congrArg (· + 1) hq)
  (-1 : ℤ) ^ (q₁ * p₂) • formCastFn (K := K) hp
    (dSecRes sY (le_of_eq (inter_finCongr V.open_ α (congrArg (· + 1) hq))) (p₁ + p₂)
      (dWedge p₁ p₂
        (dSecRes sY (opensInter_le_awFront V.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
        (dSecRes sY (opensInter_le_awBack V.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

/-- When both degree equalities are reflexive, the component is the ordinary cup summand. -/
theorem cupComponent_refl (sY : Y ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover Y)
    (p₁ q₁ p₂ q₂ : ℕ) (x : cechObj sY V.open_ p₁ q₁)
    (y : cechObj sY V.open_ p₂ q₂) (α : Fin (q₁ + q₂ + 1) → Fin V.m) :
    cupComponent sY V rfl rfl x y α = cechCupTerm sY V p₁ q₁ p₂ q₂ x y α :=
  congrArg (((-1 : ℤ) ^ (q₁ * p₂)) • ·)
    (LinearMap.congr_fun (deRhamSecRes_id sY (V.inter α) (p₁ + p₂)) _)

end CupComponents

section LogarithmicCochains

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap deRhamWedge

variable {K : Type u} [Field K] [CharZero K]
variable {M U Z : Scheme.{u}} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
variable {sM : M ⟶ Spec (CommRingCat.of K)}
variable {sU : U ⟶ Spec (CommRingCat.of K)}
variable {sZ : Z ⟶ Spec (CommRingCat.of K)}
variable {j : U ⟶ M} {i : Z ⟶ M}
variable {hj : j ≫ sM = sU} {hi : i ≫ sM = sZ}
variable (D : SmoothDivisorData (K := K) hj hi)

omit [CharZero K] in
private theorem cechCup_apply_eq {Y : Scheme.{u}} (sY : Y ⟶ Spec (CommRingCat.of K))
    (V : FinAffineCover Y) (m n : ℕ)
    (x : (cechDeRhamBicomplex sY V).totObj m)
    (y : (cechDeRhamBicomplex sY V).totObj n)
    (p q : ℕ) (h : PLift (p + q = m + n)) (α : Fin (q + 1) → Fin V.m) :
    cechCup sY V m n x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hh : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          cupComponent sY V (p₁ := p₁.1) (q₁ := m - p₁.1)
            (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
            (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2))
            (Nat.add_sub_of_le hh.2)
            (x p₁.1 (m - p₁.1) ⟨Nat.add_sub_of_le hh.1⟩)
            (y (p - p₁.1) (q - (m - p₁.1))
              ⟨nat_cup_deg h.down (Nat.le_of_lt_succ p₁.2) hh.1 hh.2⟩) α
        else 0 := rfl

/-- Poincaré residue on one row of the logarithmic Čech bicomplex. -/
def logCechResidue (p q : ℕ) :
    D.logBicomplex.obj (p + 1) q →ₗ[K] cechObj sZ D.covZ.open_ p q where
  toFun z α := locResVal (D.hLoc α) (D.hQuot α) (D.hSmooth α) p (z.1 α) (z.2 α)
  map_add' x y := funext fun α =>
    locResVal_add (D.hLoc α) (D.hQuot α) (D.hSmooth α) p (x.1 α) (y.1 α) (x.2 α) (y.2 α) ((x + y).2 α)
  map_smul' c x := funext fun α =>
    locResVal_smul (D.hLoc α) (D.hQuot α) (D.hSmooth α) p c (x.1 α) (x.2 α) ((c • x).2 α)

/-- Multiplication by a regular form on every intersection of the same Čech row. -/
def logCechWedgeRight (p q r : ℕ) (η : cechObj sM D.covM.open_ r q)
    (z : D.logBicomplex.obj (p + 1) q) : D.logBicomplex.obj (p + r + 1) q :=
  ⟨fun α => logWedgeRightVal p r (z.1 α) (z.2 α) (η α),
    fun α => logWedgeRightMem p r (z.1 α) (z.2 α) (η α)⟩

/-- The local projection identity holds simultaneously on every affine intersection. -/
theorem logCechResidue_wedge_right (p q r : ℕ)
    (η : cechObj sM D.covM.open_ r q) (z : D.logBicomplex.obj (p + 1) q) :
    logCechResidue D (p + r) q (logCechWedgeRight D p q r η z) =
      fun α => deRhamWedge K (Sec sZ (D.covZ.inter α)) p r
        (logCechResidue D p q z α) (deRhamMap (D.mapZ α) r (η α)) :=
  funext fun α => localRes_wedge_right (D.hLoc α) (D.hQuot α) (D.hSmooth α) p r
    ⟨z.1 α, z.2 α⟩ (η α)

/-- Row residue anti-commutes with the de Rham differential. -/
theorem logCechResidue_dH (p q : ℕ) (z : D.logBicomplex.obj (p + 1) q) :
    logCechResidue D (p + 1) q (D.logBicomplex.dH (p + 1) q z) =
      -(cechDeRhamBicomplex sZ D.covZ).dH p q (logCechResidue D p q z) :=
  funext fun α => localRes_diff (D.hLoc α) (D.hQuot α) (D.hSmooth α) p ⟨z.1 α, z.2 α⟩

/-- Row residue commutes with the Čech differential, including changes of local equation. -/
theorem logCechResidue_dV (p q : ℕ) (z : D.logBicomplex.obj (p + 1) q) :
    logCechResidue D p (q + 1) (D.logBicomplex.dV (p + 1) q z) =
      (cechDeRhamBicomplex sZ D.covZ).dV p q (logCechResidue D p q z) := by
  funext α
  refine lin_sum_zsmul_eq
    (localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p)
    Finset.univ (fun k : Fin (q + 2) => (-1 : ℤ) ^ k.1)
    (fun k => deRhamMap (secRes sU (opensInter_le_face D.covU.open_ α k)) (p + 1)
      (z.1 (α ∘ k.succAbove)))
    (fun k => let ⟨v, hv⟩ := D.hFace α k;
      deRhamMap_mem_logForms_of_unit_mul (D.mapU_face_sq α k) v hv (p + 1)
        (z.2 (α ∘ k.succAbove)))
    (fun k => deRhamSecRes sZ (opensInter_le_face D.covZ.open_ α k) p
      (logCechResidue D p q z (α ∘ k.succAbove)))
    (fun k => let ⟨v, hv⟩ := D.hFace α k;
      localRes_natural (D.hLoc (α ∘ k.succAbove)) (D.hQuot (α ∘ k.succAbove))
        (D.hSmooth (α ∘ k.succAbove)) (D.hLoc α) (D.hQuot α) (D.hSmooth α)
        (D.mapU_face_sq α k) (D.mapZ_face_sq α k) v hv p
        ⟨z.1 (α ∘ k.succAbove), z.2 (α ∘ k.succAbove)⟩)
    ⟨(D.logBicomplex.dV (p + 1) q z).1 α, (D.logBicomplex.dV (p + 1) q z).2 α⟩ rfl

omit [CharZero K] in
/-- The local divisor equations remain associated after restricting to an Alexander–Whitney
front face. This derives the needed overlap compatibility from the single-face data. -/
theorem equation_awFront (q₁ q₂ : ℕ) (α : Fin (q₁ + q₂ + 1) → Fin D.covM.m) :
    ∃ v : (Sec sM (D.covM.inter α))ˣ,
      secRes sM (opensInter_le_awFront D.covM.open_ α) (D.t (α ∘ awFront q₁ q₂)) =
        (v : Sec sM (D.covM.inter α)) * D.t α := by
  induction q₂ with
  | zero =>
    refine ⟨1, ?_⟩
    change secRes sM (show D.covM.inter α ≤ D.covM.inter α from le_rfl) (D.t α) = 1 * D.t α
    rw [secRes_id, AlgHom.id_apply, one_mul]
  | succ q₂ ih =>
    let β : Fin (q₁ + q₂ + 1) → Fin D.covM.m := α ∘ Fin.castSucc
    obtain ⟨v, hv⟩ := ih β
    obtain ⟨w, hw⟩ := D.hFace α (Fin.last (q₁ + q₂ + 1))
    have hβ : α ∘ (Fin.last (q₁ + q₂ + 1)).succAbove = β :=
      congrArg (α ∘ ·) Fin.succAbove_last
    have hface : D.covM.inter α ≤ D.covM.inter β :=
      hβ ▸ opensInter_le_face D.covM.open_ α (Fin.last (q₁ + q₂ + 1))
    have hw' : secRes sM hface (D.t β) = (w : Sec sM (D.covM.inter α)) * D.t α := by
      have transport : ∀ (β' : Fin (q₁ + q₂ + 1) → Fin D.covM.m), β' = β →
          ∀ (h : D.covM.inter α ≤ D.covM.inter β'),
          secRes sM h (D.t β') = (w : Sec sM (D.covM.inter α)) * D.t α →
          secRes sM hface (D.t β) = (w : Sec sM (D.covM.inter α)) * D.t α := by
        rintro _ rfl _ h; exact h
      exact transport _ hβ _ hw
    refine ⟨Units.map (secRes sM hface).toMonoidHom v * w, ?_⟩
    calc
      _ = secRes sM hface
          (secRes sM (opensInter_le_awFront D.covM.open_ β) (D.t (β ∘ awFront q₁ q₂))) :=
        (AlgHom.congr_fun (secRes_comp sM hface
          (opensInter_le_awFront D.covM.open_ β)) _).symm
      _ = _ := by rw [hv, map_mul, hw', ← mul_assoc]; rfl

omit [CharZero K] in
/-- Restriction of a logarithmic cochain to a front face stays logarithmic. -/
theorem logCech_front_mem (p q₁ q₂ : ℕ) (z : D.logBicomplex.obj p q₁)
    (α : Fin (q₁ + q₂ + 1) → Fin D.covM.m) :
    deRhamSecRes sU (opensInter_le_awFront D.covU.open_ α) p
      (z.1 (α ∘ awFront q₁ q₂)) ∈ logForms (K := K) (D.mapU α) (D.t α) p := by
  obtain ⟨v, hv⟩ := equation_awFront D q₁ q₂ α
  exact deRhamMap_mem_logForms_of_unit_mul
    (secRes_comp_secPullback hj (opensInter_le_awFront D.covM.open_ α)
      (opensInter_le_awFront D.covU.open_ α) (D.interU_le α)
      (D.interU_le (α ∘ awFront q₁ q₂))).symm v hv p (z.2 (α ∘ awFront q₁ q₂))

/-- Logarithmic residue commutes with front-face restriction. -/
theorem logCechResidue_front (p q₁ q₂ : ℕ) (z : D.logBicomplex.obj (p + 1) q₁)
    (α : Fin (q₁ + q₂ + 1) → Fin D.covM.m) :
    localRes (D.mapU α) (D.mapZ α) (D.t α) (D.hLoc α) (D.hQuot α) (D.hSmooth α) p
      ⟨deRhamSecRes sU (opensInter_le_awFront D.covU.open_ α) (p + 1)
        (z.1 (α ∘ awFront q₁ q₂)), logCech_front_mem D (p + 1) q₁ q₂ z α⟩ =
      deRhamSecRes sZ (opensInter_le_awFront D.covZ.open_ α) p
        (logCechResidue D p q₁ z (α ∘ awFront q₁ q₂)) := by
  obtain ⟨v, hv⟩ := equation_awFront D q₁ q₂ α
  exact localRes_natural (D.hLoc (α ∘ awFront q₁ q₂)) (D.hQuot (α ∘ awFront q₁ q₂))
    (D.hSmooth (α ∘ awFront q₁ q₂)) (D.hLoc α) (D.hQuot α) (D.hSmooth α)
    (secRes_comp_secPullback hj (opensInter_le_awFront D.covM.open_ α)
      (opensInter_le_awFront D.covU.open_ α) (D.interU_le α)
      (D.interU_le (α ∘ awFront q₁ q₂))).symm
    (secRes_comp_secPullback hi (opensInter_le_awFront D.covM.open_ α)
      (opensInter_le_awFront D.covZ.open_ α) (D.interZ_le α)
      (D.interZ_le (α ∘ awFront q₁ q₂))).symm v hv p
    ⟨z.1 (α ∘ awFront q₁ q₂), z.2 (α ∘ awFront q₁ q₂)⟩

/-- Pullback of a regular cochain to the divisor complement, with the common index set. -/
def regularCechToOpen (p q : ℕ) (z : cechObj sM D.covM.open_ p q) :
    cechObj sU D.covU.open_ p q := fun α => dMap (D.mapU α) p (z α)

/-- Pullback of a regular cochain to the divisor, with the common index set. -/
def regularCechToDivisor (p q : ℕ) (z : cechObj sM D.covM.open_ p q) :
    cechObj sZ D.covZ.open_ p q := fun α => dMap (D.mapZ α) p (z α)

omit [CharZero K] in
/-- Each Alexander–Whitney cup summand of a logarithmic and a regular cochain
is logarithmic. -/
theorem logCech_cupTerm_mem (p₁ q₁ p₂ q₂ : ℕ)
    (x : D.logBicomplex.obj p₁ q₁) (y : cechObj sM D.covM.open_ p₂ q₂) :
    cechCupTerm sU D.covU p₁ q₁ p₂ q₂ x.1 (regularCechToOpen D p₂ q₂ y) ∈
      D.logSub (p₁ + p₂) (q₁ + q₂) := by
  intro α
  have hr := deRhamSecRes_secPullback hj
    (opensInter_le_awBack D.covM.open_ α) (opensInter_le_awBack D.covU.open_ α)
    (D.interU_le α) (D.interU_le (α ∘ awBack q₁ q₂)) p₂ (y (α ∘ awBack q₁ q₂))
  refine Eq.mpr (congrArg (fun w => (-1 : ℤ) ^ (q₁ * p₂) •
    dWedge p₁ p₂
      (dSecRes sU (opensInter_le_awFront D.covU.open_ α) p₁ (x.1 (α ∘ awFront q₁ q₂))) w ∈
      logForms (K := K) (D.mapU α) (D.t α) (p₁ + p₂)) hr) ?_
  exact zsmul_mem (logForms_wedge_regular p₁ p₂
    ⟨_, logCech_front_mem D p₁ q₁ q₂ x α⟩
    (dSecRes sM (opensInter_le_awBack D.covM.open_ α) p₂ (y (α ∘ awBack q₁ q₂)))) _

/-- Alexander–Whitney cup summand valued in the logarithmic subcomplex. -/
def logCechCupTerm (p₁ q₁ p₂ q₂ : ℕ)
    (x : D.logBicomplex.obj p₁ q₁) (y : cechObj sM D.covM.open_ p₂ q₂) :
    D.logBicomplex.obj (p₁ + p₂) (q₁ + q₂) :=
  ⟨cechCupTerm sU D.covU p₁ q₁ p₂ q₂ x.1 (regularCechToOpen D p₂ q₂ y),
    logCech_cupTerm_mem D p₁ q₁ p₂ q₂ x y⟩

/-- Change the form degree of a logarithmic Čech row. -/
def logCechFormCast {p p' q : ℕ} (hp : p = p') (z : D.logBicomplex.obj p q) :
    D.logBicomplex.obj p' q := hp ▸ z

omit [CharZero K] in
theorem logCechFormCast_coe {p p' q : ℕ} (hp : p = p') (z : D.logBicomplex.obj p q)
    (α : Fin (q + 1) → Fin D.covM.m) :
    ((logCechFormCast D hp z).1 α).1 = (z.1 α).1 := by
  subst p'
  rfl

/-- Poincaré residue commutes with an Alexander–Whitney cup summand whose
logarithmic factor has positive form degree. -/
theorem logCechResidue_cupTerm (p₁ q₁ p₂ q₂ : ℕ)
    (x : D.logBicomplex.obj (p₁ + 1) q₁) (y : cechObj sM D.covM.open_ p₂ q₂) :
    logCechResidue D (p₁ + p₂) (q₁ + q₂)
      (logCechFormCast D (by omega) (logCechCupTerm D (p₁ + 1) q₁ p₂ q₂ x y)) =
      cechCupTerm sZ D.covZ p₁ q₁ p₂ q₂ (logCechResidue D p₁ q₁ x)
        (regularCechToDivisor D p₂ q₂ y) := by
  funext α
  let front : logForms (K := K) (D.mapU α) (D.t α) (p₁ + 1) :=
    ⟨dSecRes sU (opensInter_le_awFront D.covU.open_ α) (p₁ + 1)
      (x.1 (α ∘ awFront q₁ q₂)), logCech_front_mem D (p₁ + 1) q₁ q₂ x α⟩
  let back := dSecRes sM (opensInter_le_awBack D.covM.open_ α) p₂
    (y (α ∘ awBack q₁ q₂))
  have h1 := localRes_eq_smul_wedge (D.hLoc α) (D.hQuot α) (D.hSmooth α) p₁ p₂
    ((-1 : ℤ) ^ (q₁ * p₂)) front back
    ⟨_, (logCechFormCast D (nat_succ_add_comm p₁ p₂) (logCechCupTerm D (p₁ + 1) q₁ p₂ q₂ x y)).2 α⟩
    ((logCechFormCast_coe D (nat_succ_add_comm p₁ p₂) _ α).trans <|
      (congrArg (((-1 : ℤ) ^ (q₁ * p₂)) • ·) (dWedge_val (p₁ + 1) p₂ _ _)).trans <|
      congrArg (fun w : deRhamSec sU (D.covU.inter α) p₂ => (-1 : ℤ) ^ (q₁ * p₂) • (front.1.1 * w.1))
        (deRhamSecRes_secPullback hj (opensInter_le_awBack D.covM.open_ α)
          (opensInter_le_awBack D.covU.open_ α) (D.interU_le α)
          (D.interU_le (α ∘ awBack q₁ q₂)) p₂ (y (α ∘ awBack q₁ q₂))))
  exact h1.trans <| congrArg₂
    (fun a b => (-1 : ℤ) ^ (q₁ * p₂) • dWedge p₁ p₂ a b)
    (logCechResidue_front D p₁ q₁ q₂ x α)
    (deRhamSecRes_secPullback hi (opensInter_le_awBack D.covM.open_ α)
      (opensInter_le_awBack D.covZ.open_ α) (D.interZ_le α)
      (D.interZ_le (α ∘ awBack q₁ q₂)) p₂ (y (α ∘ awBack q₁ q₂))).symm

/-- A zero-form logarithmic factor contributes no residue to a cup summand. -/
theorem logCechResidue_cupTerm_zero (q₁ p₂ q₂ : ℕ)
    (x : D.logBicomplex.obj 0 q₁) (y : cechObj sM D.covM.open_ (p₂ + 1) q₂) :
    logCechResidue D p₂ (q₁ + q₂)
      (logCechFormCast D (Nat.zero_add _) (logCechCupTerm D 0 q₁ (p₂ + 1) q₂ x y)) = 0 := by
  funext α
  let front : logForms (K := K) (D.mapU α) (D.t α) 0 :=
    ⟨dSecRes sU (opensInter_le_awFront D.covU.open_ α) 0
      (x.1 (α ∘ awFront q₁ q₂)), logCech_front_mem D 0 q₁ q₂ x α⟩
  let back := dSecRes sM (opensInter_le_awBack D.covM.open_ α) (p₂ + 1)
    (y (α ∘ awBack q₁ q₂))
  exact localRes_zero_of_smul_wedge (D.hLoc α) (D.hQuot α) (D.hSmooth α) p₂
    ((-1 : ℤ) ^ (q₁ * (p₂ + 1))) front back
    ⟨_, (logCechFormCast D (Nat.zero_add _) (logCechCupTerm D 0 q₁ (p₂ + 1) q₂ x y)).2 α⟩
    ((logCechFormCast_coe D (Nat.zero_add _) _ α).trans <|
      (congrArg (((-1 : ℤ) ^ (q₁ * (p₂ + 1))) • ·) (dWedge_val 0 (p₂ + 1) _ _)).trans <|
      congrArg (fun w : deRhamSec sU (D.covU.inter α) (p₂ + 1) => (-1 : ℤ) ^ (q₁ * (p₂ + 1)) • (front.1.1 * w.1))
        (deRhamSecRes_secPullback hj (opensInter_le_awBack D.covM.open_ α)
          (opensInter_le_awBack D.covU.open_ α) (D.interU_le α)
          (D.interU_le (α ∘ awBack q₁ q₂)) (p₂ + 1) (y (α ∘ awBack q₁ q₂))))

omit [CharZero K] in
/-- Degree transport preserves logarithmic membership of a cup summand. -/
theorem logCupComponent_mem {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p)
    (hq : q₁ + q₂ = q) (x : D.logBicomplex.obj p₁ q₁)
    (y : cechObj sM D.covM.open_ p₂ q₂) (α : Fin (q + 1) → Fin D.covM.m) :
    cupComponent sU D.covU hp hq x.1 (regularCechToOpen D p₂ q₂ y) α ∈
      logForms (K := K) (D.mapU α) (D.t α) p := by
  subst p
  subst q
  exact Eq.mpr (congrArg (fun w => w ∈ logForms (K := K) (D.mapU α) (D.t α) (p₁ + p₂))
    (cupComponent_refl sU D.covU p₁ q₁ p₂ q₂ x.1 (regularCechToOpen D p₂ q₂ y) α))
    (logCech_cupTerm_mem D p₁ q₁ p₂ q₂ x y α)

omit [CharZero K] in
/-- The full total cup product preserves the logarithmic subcomplex when its
right factor is regular. -/
theorem logTotCup_mem (m n : ℕ) (x : D.logBicomplex.totObj m)
    (y : (cechDeRhamBicomplex sM D.covM).totObj n)
    (p q : ℕ) (h : PLift (p + q = m + n)) :
    cechCup sU D.covU m n (D.incl2.f (Int.ofNat m) x)
      ((pullbackChainMap hj D.covU D.covM id D.hUle).f (Int.ofNat n) y) p q h ∈
      D.logSub p q := by
  intro α
  refine Eq.mpr (congrArg (fun w => w ∈ logForms (K := K) (D.mapU α) (D.t α) p)
    (cechCup_apply_eq sU D.covU m n (D.incl2.f (Int.ofNat m) x)
      ((pullbackChainMap hj D.covU D.covM id D.hUle).f (Int.ofNat n) y) p q h α).symm) ?_
  refine (logForms (K := K) (D.mapU α) (D.t α) p).sum_mem fun p₁ _ => ?_
  split_ifs with hh
  · exact logCupComponent_mem D
      (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2)) (Nat.add_sub_of_le hh.2)
      (x p₁.1 (m - p₁.1) ⟨Nat.add_sub_of_le hh.1⟩)
      (y (p - p₁.1) (q - (m - p₁.1)) ⟨nat_cup_deg h.down (Nat.le_of_lt_succ p₁.2) hh.1 hh.2⟩) α
  · exact Submodule.zero_mem _

omit [CharZero K] in
/-- Forgetting logarithmic membership is injective on cochains in every degree. -/
theorem incl2_f_injective (a : ℤ) : Function.Injective (D.incl2.f a) := by
  cases a with
  | ofNat a =>
    intro x y hxy
    funext p q h
    exact Subtype.ext (congrFun (congrFun (congrFun hxy p) q) h)
  | negSucc _ =>
    intro x y _
    exact @Subsingleton.elim PUnit inferInstance x y

/-- Total multiplication of logarithmic cochains by regular cochains. -/
def logTotCup (m n : ℕ) : D.logBicomplex.totObj m →ₗ[K]
    (cechDeRhamBicomplex sM D.covM).totObj n →ₗ[K] D.logBicomplex.totObj (m + n) :=
  mkBilinearOfInj
    ((cechCup sU D.covU m n).compl₁₂ (D.incl2.f (Int.ofNat m))
      ((pullbackChainMap hj D.covU D.covM id D.hUle).f (Int.ofNat n)))
    (D.incl2.f (Int.ofNat (m + n)))
    (incl2_f_injective D (Int.ofNat (m + n)))
    (fun x y p q h => ⟨cechCup sU D.covU m n (D.incl2.f (Int.ofNat m) x)
      ((pullbackChainMap hj D.covU D.covM id D.hUle).f (Int.ofNat n) y) p q h,
      logTotCup_mem D m n x y p q h⟩)
    (fun _ _ => rfl)

/-- Integer-graded logarithmic multiplication, extended by zero in negative degrees. -/
def logCupInt : ∀ a b : ℤ, D.logComplex.obj a →ₗ[K]
    (cechDeRhamComplex sM D.covM).obj b →ₗ[K] D.logComplex.obj (a + b)
  | .ofNat a, .ofNat b => logTotCup D a b
  | .negSucc _, _ => 0
  | .ofNat _, .negSucc _ => 0

omit [CharZero K] in
/-- The logarithmic multiplication is the actual cup product on the complement. -/
theorem incl2_logCupInt (a b : ℤ) (x : D.logComplex.obj a)
    (y : (cechDeRhamComplex sM D.covM).obj b) :
    D.incl2.f (a + b) (logCupInt D a b x y) =
      cechCupInt sU D.covU a b (D.incl2.f a x)
        ((pullbackChainMap hj D.covU D.covM id D.hUle).f b y) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b => simp only [logCupInt, cechCupInt, LinearMap.zero_apply, map_zero]
  | negSucc a => simp only [logCupInt, cechCupInt, LinearMap.zero_apply, map_zero]

omit [CharZero K] in
/-- The full logarithmic cup product has the cohomological Leibniz rule. -/
theorem logCupInt_d (a b : ℤ) (x : D.logComplex.obj a)
    (y : (cechDeRhamComplex sM D.covM).obj b) :
    D.logComplex.d (a + b) (logCupInt D a b x y) =
      D.logComplex.objEq (by omega : (a + 1) + b = (a + b) + 1)
        (logCupInt D (a + 1) b (D.logComplex.d a x) y) +
      (a.negOnePow : ℤ) •
        D.logComplex.objEq (by omega : a + (b + 1) = (a + b) + 1)
          (logCupInt D a (b + 1) x ((cechDeRhamComplex sM D.covM).d b y)) := by
  apply incl2_f_injective D (a + b + 1)
  rw [← D.incl2.comm_apply, incl2_logCupInt, map_add, map_zsmul,
    KComplex.chainMap_objEq, KComplex.chainMap_objEq, incl2_logCupInt, incl2_logCupInt,
    ← D.incl2.comm_apply, ← (pullbackChainMap hj D.covU D.covM id D.hUle).comm_apply]
  exact cechCupInt_d sU D.covU a b (D.incl2.f a x)
    ((pullbackChainMap hj D.covU D.covM id D.hUle).f b y)

/-- The logarithmic complex is a right module over the regular Čech–de Rham complex. -/
def logGradedPairing : KComplex.GradedPairing D.logComplex
    (cechDeRhamComplex sM D.covM) D.logComplex where
  cup := logCupInt D
  leibniz := logCupInt_d D

omit [CharZero K] in
/-- The inclusion of regular forms respects the logarithmic module action. -/
theorem logCupInt_incl1 (a b : ℤ) (x : (cechDeRhamComplex sM D.covM).obj a)
    (y : (cechDeRhamComplex sM D.covM).obj b) :
    D.incl1.f (a + b) (cechCupInt sM D.covM a b x y) =
      logCupInt D a b (D.incl1.f a x) y := by
  have hcomp (d : ℤ) (z : (cechDeRhamComplex sM D.covM).obj d) :
      D.incl2.f d (D.incl1.f d z) =
        (pullbackChainMap hj D.covU D.covM id D.hUle).f d z :=
    congrArg (fun f => f.f d z) D.incl2_comp_incl1
  apply incl2_f_injective D (a + b)
  rw [hcomp, incl2_logCupInt, hcomp]
  exact cechCupInt_pullback hj D.covM D.covU id D.hUle a b x y

/-- Module action on the logarithmic mapping fiber used to define smooth-divisor Gysin. -/
def logFiberPairing : KComplex.GradedPairing (KComplex.fib D.incl1)
    (cechDeRhamComplex sM D.covM) (KComplex.fib D.incl1) :=
  KComplex.fibRightPairing D.incl1 (cechGradedPairing sM D.covM)
    (logGradedPairing D) (logCupInt_incl1 D)

omit [CharZero K] in
/-- The logarithmic mapping-fiber comparison preserves the supported cup product
on cohomology. -/
theorem fibIncl2Map_logFiberPairing (a b : ℤ) (x : (KComplex.fib D.incl1).H a)
    (y : (cechDeRhamComplex sM D.covM).H b) :
    D.fibIncl2Map.mapH (a + b) ((logFiberPairing D).mapH a b x y) =
      (supportCupPairing hj D.covM D.covU id D.hUle).mapH a b
        (D.fibIncl2Map.mapH a x) y := by
  have h := (logFiberPairing D).mapH_natural
    (supportCupPairing hj D.covM D.covU id D.hUle)
    D.fibIncl2Map (KChainMap.id _) D.fibIncl2Map (fun a b z w => Prod.ext rfl <|
      (KComplex.chainMap_objEq D.incl2 _ _).trans <|
        congrArg ((cechDeRhamComplex sU D.covU).objEq _) (incl2_logCupInt D (a - 1) b z.2 w))
    a b x y
  simpa only [KChainMap.mapH_id, LinearMap.id_apply] using h

/-- A transported cup component in the logarithmic complex. -/
def logCupComponent {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p)
    (hq : q₁ + q₂ = q) (x : D.logBicomplex.obj p₁ q₁)
    (y : cechObj sM D.covM.open_ p₂ q₂) : D.logBicomplex.obj p q :=
  ⟨fun α => cupComponent sU D.covU hp hq x.1 (regularCechToOpen D p₂ q₂ y) α,
    logCupComponent_mem D hp hq x y⟩

omit [CharZero K] in
/-- Form-degree transport of a logarithmic cup summand agrees with the total-cup component. -/
theorem logCupComponent_eq_cast {p₁ q₁ p₂ q₂ p : ℕ} (hp : p₁ + p₂ = p)
    (x : D.logBicomplex.obj p₁ q₁) (y : cechObj sM D.covM.open_ p₂ q₂) :
    logCupComponent D hp rfl x y = logCechFormCast D hp (logCechCupTerm D p₁ q₁ p₂ q₂ x y) := by
  subst p
  exact Subtype.ext <| funext fun α =>
    cupComponent_refl sU D.covU p₁ q₁ p₂ q₂ x.1 (regularCechToOpen D p₂ q₂ y) α

/-- Residue on an arbitrary transported component is the corresponding regular cup component. -/
theorem logCechResidue_cupComponent {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p)
    (hq : q₁ + q₂ = q) (x : D.logBicomplex.obj (p₁ + 1) q₁)
    (y : cechObj sM D.covM.open_ p₂ q₂) :
    logCechResidue D p q (logCupComponent D (by omega : (p₁ + 1) + p₂ = p + 1) hq x y) =
      fun α => cupComponent sZ D.covZ hp hq (logCechResidue D p₁ q₁ x)
        (regularCechToDivisor D p₂ q₂ y) α := by
  subst p
  subst q
  refine (congrArg (logCechResidue D (p₁ + p₂) (q₁ + q₂))
    (logCupComponent_eq_cast D _ x y)).trans ?_
  refine (logCechResidue_cupTerm D p₁ q₁ p₂ q₂ x y).trans ?_
  exact funext fun α => (cupComponent_refl sZ D.covZ p₁ q₁ p₂ q₂
    (logCechResidue D p₁ q₁ x) (regularCechToDivisor D p₂ q₂ y) α).symm

/-- The transported component with logarithmic form degree zero has zero residue. -/
theorem logCechResidue_cupComponent_zero {q₁ q₂ p q : ℕ} (hq : q₁ + q₂ = q)
    (x : D.logBicomplex.obj 0 q₁) (y : cechObj sM D.covM.open_ (p + 1) q₂) :
    logCechResidue D p q (logCupComponent D (Nat.zero_add _) hq x y) = 0 := by
  subst q
  exact (congrArg (logCechResidue D p (q₁ + q₂))
    (logCupComponent_eq_cast D (Nat.zero_add _) x y)).trans
      (logCechResidue_cupTerm_zero D q₁ p q₂ x y)

omit [CharZero K] in
/-- Explicit finite-sum formula for one bidegree of the total logarithmic cup product. -/
theorem logTotCup_component (m n : ℕ) (x : D.logBicomplex.totObj m)
    (y : (cechDeRhamBicomplex sM D.covM).totObj n)
    (p q : ℕ) (h : PLift (p + q = m + n)) :
    logTotCup D m n x y p q h =
      ∑ p₁ : Fin (p + 1),
        if hh : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          logCupComponent D (p₁ := p₁.1) (q₁ := m - p₁.1)
            (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1)) (by omega) (by omega)
            (x p₁.1 (m - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩)
        else 0 := by
  apply Subtype.ext
  funext α
  refine (cechCup_apply_eq sU D.covU m n _ _ p q h α).trans ?_
  refine Eq.trans ?_ (map_sum
    ((LinearMap.proj α).comp (Submodule.subtype (D.logSub p q))) _ Finset.univ).symm
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  split_ifs <;> rfl

omit [CharZero K] in
private theorem logCupComponent_congr_idx {m n p q p₁ r₁ r₂ t₁ t₂ : ℕ}
    (hr : r₁ = r₂) (ht : t₁ = t₂)
    (x : D.logBicomplex.totObj (m + 1)) (y : (cechDeRhamBicomplex sM D.covM).totObj n)
    (hx₁ : PLift (p₁ + 1 + r₁ = m + 1)) (hy₁ : PLift (t₁ + (q - r₁) = n))
    (hp₁ : p₁ + 1 + t₁ = p + 1) (hq₁ : r₁ + (q - r₁) = q)
    (hx₂ : PLift (p₁ + 1 + r₂ = m + 1)) (hy₂ : PLift (t₂ + (q - r₂) = n))
    (hp₂ : p₁ + 1 + t₂ = p + 1) (hq₂ : r₂ + (q - r₂) = q) :
    logCupComponent D hp₁ hq₁ (x (p₁ + 1) r₁ hx₁) (y t₁ (q - r₁) hy₁) =
      logCupComponent D hp₂ hq₂ (x (p₁ + 1) r₂ hx₂) (y t₂ (q - r₂) hy₂) := by
  subst hr; subst ht; cases hx₁; cases hx₂; cases hy₁; cases hy₂; rfl

/-- Residue commutes with the full total cup product by regular cochains. -/
theorem resObj_logTotCup (m n : ℕ) (x : D.logBicomplex.totObj (m + 1))
    (y : (cechDeRhamBicomplex sM D.covM).totObj n) :
    D.resObj (m + n) (cechTotCast D.logBicomplex (by omega)
      (logTotCup D (m + 1) n x y)) =
      cechCup sZ D.covZ m n (D.resObj m x)
        (fun p q h => regularCechToDivisor D p q (y p q h)) := by
  funext p q h
  have h1 : (p + 1) + q = (m + 1) + n := by rw [Nat.add_right_comm, h.down, Nat.add_right_comm]
  change logCechResidue D p q (logTotCup D (m + 1) n x y (p + 1) q ⟨h1⟩) = _
  rw [logTotCup_component, map_sum, Fin.sum_univ_succ]
  let S (k : Fin (p + 2)) : cechObj sZ D.covZ.open_ p q :=
    logCechResidue D p q
      (if hh : k.1 ≤ m + 1 ∧ m + 1 - k.1 ≤ q then
        logCupComponent D (p₁ := k.1) (q₁ := m + 1 - k.1)
          (p₂ := p + 1 - k.1) (q₂ := q - (m + 1 - k.1))
          (Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)) (Nat.add_sub_of_le hh.2)
          (x k.1 (m + 1 - k.1) ⟨Nat.add_sub_of_le hh.1⟩)
          (y (p + 1 - k.1) (q - (m + 1 - k.1)) ⟨nat_cup_deg h1 (Nat.le_of_lt_succ k.2) hh.1 hh.2⟩)
      else 0)
  change S 0 + ∑ k : Fin (p + 1), S k.succ = _
  have hzero : S 0 = 0 := by
    dsimp only [S]
    split_ifs with hh
    · exact logCechResidue_cupComponent_zero D _ _ _
    · exact map_zero _
  rw [hzero, zero_add]
  funext α
  refine (map_sum (LinearMap.proj α : cechObj sZ D.covZ.open_ p q →ₗ[K]
    deRhamSec sZ (D.covZ.inter α) p) (fun k : Fin (p + 1) => S k.succ) Finset.univ).trans ?_
  refine Eq.trans ?_ (cechCup_apply_eq sZ D.covZ m n _ _ p q h α).symm
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  have hiff : (p₁.succ.1 ≤ m + 1 ∧ m + 1 - p₁.succ.1 ≤ q) ↔ (p₁.1 ≤ m ∧ m - p₁.1 ≤ q) := by
    simp only [Fin.val_succ, Nat.add_le_add_iff_right, Nat.succ_sub_succ_eq_sub]
  by_cases hh : p₁.1 ≤ m ∧ m - p₁.1 ≤ q
  · have hh' := hiff.mpr hh
    dsimp only [S]
    rw [dite_eq_left hh', dite_eq_left hh]
    refine (congrArg (fun z : D.logBicomplex.obj (p + 1) q => logCechResidue D p q z α)
      (logCupComponent_congr_idx D (Nat.succ_sub_succ_eq_sub m p₁.1)
        (Nat.succ_sub_succ_eq_sub p p₁.1) x y _ _ _ _
        ⟨by rw [Nat.add_right_comm, Nat.add_sub_of_le hh.1]⟩
        ⟨nat_cup_deg h.down (Nat.le_of_lt_succ p₁.2) hh.1 hh.2⟩
        (by rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2)])
        (Nat.add_sub_of_le hh.2))).trans ?_
    exact congrFun (logCechResidue_cupComponent D
      (Nat.add_sub_of_le (Nat.le_of_lt_succ p₁.2)) (Nat.add_sub_of_le hh.2) _ _) α
  · have hh' : ¬(p₁.succ.1 ≤ m + 1 ∧ m + 1 - p₁.succ.1 ≤ q) := fun h' => hh (hiff.mp h')
    dsimp only [S]
    rw [dite_eq_right hh', dite_eq_right hh, map_zero]
    rfl

end LogarithmicCochains

end QcrGysinBTSealed

end

end
