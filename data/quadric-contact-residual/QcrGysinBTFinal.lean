import Proposal.QcrGysinBT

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

set_option autoImplicit false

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
