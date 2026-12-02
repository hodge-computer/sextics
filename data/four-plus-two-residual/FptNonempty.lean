import Proposal.FptGysinBinding
import Proposal.FptNonemptyFrac
import Proposal.FptNonemptyAffine
import Proposal.FptGriffithsSurj

/-!
# Nonemptiness of the Generic Frame Kernel

This module establishes the main nonemptiness theorem

  `FptNonempty.genericFrameKernel_ne_bot : FptSymbols.genericFrameKernel ≠ ⊥`.

Given the nonzero `(ζ₃, -1)`-bi-eigenvector `w ∈ H³_{dR}(CyclicThreefold K genericH / K)[ζ₃]`
vanishing on the off-graph affine open `A0_cyclic` (`FptGysinBinding.exists_nonzero_biEigen_res_A0_cyclic_eq_zero`):

1. By `FptGriffithsSurj.global_griffiths_surj_of_span_B6_B12` and the Jacobian spanning theorems
   `FptDerivedBridge.genericH_span_B6` / `genericH_span_B12`, there exists `v : Label → K`
   realizing `w` under `global_griffithsSymbolMap ∘ vectorRealize`. Since `w ≠ 0`, `v ≠ 0`.
2. Pulling back `w` to `A0_cyclic` vanishes (`FptGriffithsSurj.globalCyclicZetaEquivEuler_res_open`
   and `FptNonemptyAffine.exists_primitive_on_affine_subopen_of_pullback_openTH_eq_zero`), giving
   an explicit 2-form primitive on `A0_cyclic`.
3. Pushing forward to `CubicExt (ι_F H)` along `FptDerivedBridge.secA0CyclicToCubicFrac` and
   applying `FptNonemptyFrac.topCoeffF_kappaF_mem_twistedDivRange_of_cubicExt_exact` proves
   `global_H3_to_rationalQuot w = 0`, whence `rationalRealize (vectorRealize v) = 0`, i.e.,
   `v ∈ FptSymbols.genericFrameKernel`.
-/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptCech FptCyclicHomotopy FptGriffithsSurj
open FptNonemptyFrac FptNonemptyAffine FptSymbols

namespace FptNonempty

/-! ## Part 1: Vanishing in `RationalQuotient H` from Affine Subopen Vanishing -/

section PolymorphicDescent

variable {L : Type} [Field L] [CharZero L]

/-- Direct `L`-algebra map `CubicExt (toPolyLoc H H) →ₐ[L] CubicExt (ιFrac L H)` induced by
`locToFrac H hH_ne`, using `locToFrac_toPolyLoc` to land directly in `CubicExt (ιFrac L H)`. -/
private def cubicExtMapLocToFrac {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0) :
    CubicExt (toPolyLoc H H) →ₐ[L] CubicExt (ιFrac L H) where
  toFun x := ⟨locToFrac H hH_ne x.p0, locToFrac H hH_ne x.p1, locToFrac H hH_ne x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp
  map_mul' x y := by
    apply CubicExt.ext <;>
      simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, locToFrac_toPolyLoc]
  map_zero' := by apply CubicExt.ext <;> simp
  map_add' x y := by apply CubicExt.ext <;> simp
  commutes' a := by
    apply CubicExt.ext <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Compatibility of `kappaH` and `kappaF` under `locToFrac H hH_ne`. -/
private lemma deRhamAlgMap_locToFrac_kappaH {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (α : DeRhamAlg L (PolyLoc H)) :
    deRhamAlgMap (locToFrac H hH_ne) (kappaH H α) =
      kappaF H (deRhamAlgMap (locToFrac H hH_ne) α) := by
  change deRhamAlgMap (locToFrac H hH_ne)
      (((6 : L)⁻¹ • invH H •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D L (PolyLoc H) (toPolyLoc H H))) * α) =
    (6 : L)⁻¹ • ((ιFrac L H)⁻¹ •
      ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) *
      deRhamAlgMap (locToFrac H hH_ne) α
  rw [map_mul, ← algebraMap_smul (PolyLoc H) (6 : L)⁻¹, Algebra.smul_def, Algebra.smul_def,
    map_mul, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_algebraMap,
    deRhamAlgMap_ι, kaehlerMap_D, AlgHom.commutes, locToFrac_invH, locToFrac_toPolyLoc,
    ← Algebra.smul_def, ← Algebra.smul_def, algebraMap_smul]

/-- Compatibility of `topCoeffH` and `topCoeffF` under `locToFrac H hH_ne`. -/
private lemma topCoeffF_deRhamAlgMap_locToFrac {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (γ : DeRhamAlg L (PolyLoc H)) :
    topCoeffF L (deRhamAlgMap (locToFrac H hH_ne) γ) =
      locToFrac H hH_ne (topCoeffH H γ) := by
  refine topCoeffF_deRhamAlgMap L (locToFrac H hH_ne) (locBasis H) (fun i => ?_) γ
  rw [locBasis_apply, kaehlerMap_D, locToFrac_toPolyLoc, fracBasis_apply]

omit [CharZero L] in
/-- Polymorphic functoriality of `u • ofBase_* α` under an `L`-algebra map between cubic
extensions preserving `uElem` and commuting with `ofBase`. -/
private lemma deRhamMap_cubicExtMap_uElem_smul {A B : Type} [CommRing A] [CommRing B]
    [Algebra L A] [Algebra L B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[L] CubicExt hB) (f : A →ₐ[L] B)
    (hφ_u : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB))
    (hφ_base : φ.comp (CubicExt.ofBase (K := L) (h := hA)) =
      (CubicExt.ofBase (K := L) (h := hB)).comp f)
    (k : ℕ) (α : deRhamModule L A k) :
    deRhamMap φ k
        (CubicExt.uElem (h := hA) • deRhamMap (CubicExt.ofBase (K := L) (h := hA)) k α) =
      CubicExt.uElem (h := hB) •
        deRhamMap (CubicExt.ofBase (K := L) (h := hB)) k (deRhamMap f k α) := by
  apply Subtype.ext
  change deRhamAlgMap φ
      (algebraMap (CubicExt hA) (DeRhamAlg L (CubicExt hA)) (CubicExt.uElem (h := hA)) *
        deRhamAlgMap (CubicExt.ofBase (K := L) (h := hA)) α.1) =
    algebraMap (CubicExt hB) (DeRhamAlg L (CubicExt hB)) (CubicExt.uElem (h := hB)) *
      deRhamAlgMap (CubicExt.ofBase (K := L) (h := hB)) (deRhamAlgMap f α.1)
  rw [map_mul, deRhamAlgMap_algebraMap, hφ_u]
  congr 1
  change (deRhamAlgMap φ).comp (deRhamAlgMap (CubicExt.ofBase (K := L) (h := hA))) α.1 =
    (deRhamAlgMap (CubicExt.ofBase (K := L) (h := hB))).comp (deRhamAlgMap f) α.1
  rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp, hφ_base]

omit [CharZero L] in
/-- Polymorphic commutation of `deRhamMap` along equal compositions of `L`-algebra maps. -/
private lemma deRhamMap_comp_apply_eq {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra L A] [Algebra L B] [Algebra L C] [Algebra L D]
    (f1 : A →ₐ[L] B) (g1 : B →ₐ[L] D) (f2 : A →ₐ[L] C) (g2 : C →ₐ[L] D)
    (hcomp : g2.comp f2 = g1.comp f1) (k : ℕ) (x : deRhamModule L A k) :
    deRhamMap g1 k (deRhamMap f1 k x) = deRhamMap g2 k (deRhamMap f2 k x) := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp g1 f1 k, ← hcomp, deRhamMap_comp g2 f2 k,
    LinearMap.comp_apply]

/-- For any smooth sextic `H` over `L`, if a class `w ∈ H³_{dR}(CyclicThreefold L H / L)[ζ]`
pulls back to `0` on an affine subopen `U ≤ openTH` whose ring of sections maps compatibly
into `CubicExt (ι_F H)`, then `global_H3_to_rationalQuot hS ζ hζ w = 0`. -/
theorem global_H3_to_rationalQuot_eq_zero_of_pullback_subopen_eq_zero
    {H : MvPolynomial (Fin 4) L} (hS : SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (U : (CyclicThreefold L H hS.isHomog).Opens) (hle : U ≤ openTH hS.isHomog)
    [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (hU : Nonempty (FinAffineCover U.toScheme))
    (j₀ : U.toScheme ⟶ (openTH hS.isHomog).toScheme)
    (hj₀_ι : j₀ ≫ (openTH hS.isHomog).ι = U.ι)
    (hj₀ : j₀ ≫ sTH hS.isHomog = U.ι ≫ sT L H hS.isHomog)
    (ψ : Sec (sT L H hS.isHomog) U →ₐ[L] CubicExt (ιFrac L H))
    (hψ : ψ.comp (secRes (sT L H hS.isHomog) hle) =
      (cubicExtMapLocToFrac (smoothSextic_ne_zero hS)).comp (openTHToCubicLoc hS.isHomog))
    (w : H_dR_cyclic_zeta hS.isHomog ζ hζ 3)
    (hzero : FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
      (f := j₀ ≫ (openTH hS.isHomog).ι) (sX := U.ι ≫ sT L H hS.isHomog)
      (by rw [Category.assoc]; exact hj₀) hU (tkHasFinAffineCover L H hS.isHomog) 3 w.1 =
      FptDerivedBridge.zeroHC (c := @Field.toCommRing L _)) :
    global_H3_to_rationalQuot hS ζ hζ w = 0 := by
  let hH_ne : H ≠ 0 := smoothSextic_ne_zero hS
  -- Step 1: transfer vanishing to `openTH` via `globalCyclicZetaEquivEuler_res_open`.
  have hzero' : H_dR_pullback (f := j₀ ≫ (openTH hS.isHomog).ι)
      (sX := U.ι ≫ sT L H hS.isHomog) (by rw [Category.assoc]; exact hj₀)
      hU (tkHasFinAffineCover L H hS.isHomog) 3 w.1 = 0 := hzero
  have hres_open := globalCyclicZetaEquivEuler_res_open hS ζ hζ 3 w hU j₀ hj₀
  rw [hzero'] at hres_open
  let y := ((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv 3).symm
    (globalCyclicZetaEquivEuler hS ζ hζ 3 w)
  have hy_zero : H_dR_pullback hj₀ hU (openTHHasFinAffineCover hS.isHomog) 3
      (openTH_H_dR_equiv hS 3
        ((eigenIncl (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog)))
          (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH 3 y)) = 0 :=
    hres_open.symm
  -- Step 2: choose a cocycle representative `⟨ω, hω_eig⟩` of `y`.
  have hy_apply : globalCyclicZetaEquivEuler hS ζ hζ 3 w =
      (openZetaToEulerChain hS ζ hζ).mapH 3 y := by
    exact ((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv 3).apply_symm_apply _ |>.symm
  obtain ⟨⟨ω_eig, hω_eig_closed⟩, hy_eq⟩ := Submodule.Quotient.mk_surjective _ y
  let ω0 : deRhamModule L (Sec (sT L H hS.isHomog) (openTH hS.isHomog)) 3 := ω_eig.1
  have hω_closed : (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).d
      (Int.ofNat 3) ω0 = 0 := congrArg Subtype.val hω_eig_closed
  have hy_incl : (eigenIncl (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH 3 y =
      (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).mkH
        (Int.ofNat 3) ω0 hω_closed := by
    rw [← hy_eq]
    rfl
  rw [hy_incl] at hy_zero
  -- Step 3: extract an explicit 2-form primitive `η` on `U`.
  obtain ⟨η, hη⟩ := exists_primitive_on_affine_subopen_of_pullback_openTH_eq_zero
    hS U hle hU j₀ hj₀_ι hj₀ 2 ω0 hω_closed hy_zero
  -- Step 4: push forward to `CubicExt (ι_F H)` and relate to `αH = openZetaToEulerFun ω_eig`.
  let αH : eulerSub H hS.isHomog 3 := openZetaToEulerFun hS ζ hζ 3 ω_eig
  let αF : deRhamModule L (Frac4 L) 3 := deRhamMap (locToFrac H hH_ne) 3 αH.1.1
  have hαH_cub : CubicExt.uElem (h := toPolyLoc H H) •
      deRhamMap (CubicExt.ofBase (K := L) (h := toPolyLoc H H)) 3 αH.1.1 =
      deRhamMap (openTHToCubicLoc hS.isHomog) 3 ω0 := by
    have hmem_cub : (deRhamMap (openTHToCubicLoc hS.isHomog) 3 ω0 :
        (deRhamComplex L (CubicExt (toPolyLoc H H))).obj (Int.ofNat 3)) ∈
        eigenSubmodule (deRhamComplex L (CubicExt (toPolyLoc H H)))
          (deckDeRhamChain ζ hζ) ζ (Int.ofNat 3) := by
      refine (mem_eigenSubmodule_iff (deRhamComplex L (CubicExt (toPolyLoc H H)))
        (deckDeRhamChain ζ hζ) ζ (Int.ofNat 3)
        (deRhamMap (openTHToCubicLoc hS.isHomog) 3 ω0)).mpr ?_
      have h1 : deRhamMap (omegaOpenTHAlg hS ζ hζ) 3 ω0 = ζ • ω0 := by
        have h1' := (mem_eigenSubmodule_iff
          (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog)))
          (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat 3) ω0).mp ω_eig.2
        exact h1'
      change deRhamMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom 3
          (deRhamMap (openTHToCubicLoc hS.isHomog) 3 ω0) =
        ζ • deRhamMap (openTHToCubicLoc hS.isHomog) 3 ω0
      rw [deRhamMap_comp_apply_eq (openTHToCubicLoc hS.isHomog)
        (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
        (omegaOpenTHAlg hS ζ hζ) (openTHToCubicLoc hS.isHomog)
        (openTHToCubicLoc_omega hS ζ hζ) 3 ω0, h1, map_smul]
    have h1 := (etale_twisted_equiv (K := L) (isUnit_toPolyLoc_H H) ζ hζ 3).apply_symm_apply
      ⟨deRhamMap (openTHToCubicLoc hS.isHomog) 3 ω0, hmem_cub⟩
    exact congrArg Subtype.val h1
  have hαF_exact : CubicExt.uElem (h := ιFrac L H) •
      deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3 αF =
      deRhamDiff L (CubicExt (ιFrac L H)) 2 (deRhamMap ψ 2 η) := by
    have hpush := congrArg (deRhamMap (cubicExtMapLocToFrac hH_ne) 3) hαH_cub
    have hLHS : deRhamMap (cubicExtMapLocToFrac hH_ne) 3
        (CubicExt.uElem (h := toPolyLoc H H) •
          deRhamMap (CubicExt.ofBase (K := L) (h := toPolyLoc H H)) 3 αH.1.1) =
        CubicExt.uElem (h := ιFrac L H) •
          deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3 αF :=
      deRhamMap_cubicExtMap_uElem_smul (cubicExtMapLocToFrac hH_ne) (locToFrac H hH_ne)
        (by apply CubicExt.ext <;> simp [cubicExtMapLocToFrac, CubicExt.uElem])
        (by
          apply AlgHom.ext
          intro a
          apply CubicExt.ext <;> simp [cubicExtMapLocToFrac, CubicExt.ofBase])
        3 αH.1.1
    have hRHS : deRhamMap (cubicExtMapLocToFrac hH_ne) 3
        (deRhamMap (openTHToCubicLoc hS.isHomog) 3 ω0) =
        deRhamDiff L (CubicExt (ιFrac L H)) 2 (deRhamMap ψ 2 η) :=
      (deRhamMap_comp_apply_eq (openTHToCubicLoc hS.isHomog)
        (cubicExtMapLocToFrac hH_ne) (secRes (sT L H hS.isHomog) hle) ψ hψ 3 ω0).trans
        ((congrArg (deRhamMap ψ 3) hη).trans (deRhamMap_diff ψ 2 η))
    exact hLHS.symm.trans (hpush.trans hRHS)
  -- Step 5: apply `topCoeffF_kappaF_mem_twistedDivRange_of_cubicExt_exact`.
  have hmem := topCoeffF_kappaF_mem_twistedDivRange_of_cubicExt_exact hH_ne ζ hζ αF
    (deRhamMap ψ 2 η) hαF_exact
  have htop_eq : topCoeffF L (kappaF H αF.1) =
      locToFrac H hH_ne (topCoeffH H (kappaH H αH.1.1.1)) := by
    rw [show kappaF H αF.1 = deRhamAlgMap (locToFrac H hH_ne) (kappaH H αH.1.1.1) from
      (deRhamAlgMap_locToFrac_kappaH hH_ne αH.1.1.1).symm]
    exact topCoeffF_deRhamAlgMap_locToFrac hH_ne (kappaH H αH.1.1.1)
  rw [htop_eq] at hmem
  -- Step 6: evaluate `global_H3_to_rationalQuot hS ζ hζ w` on the representative `αH`.
  change eulerH3ToRationalQuot H hS.isHomog hH_ne (globalCyclicZetaEquivEuler hS ζ hζ 3 w) = 0
  rw [hy_apply, ← hy_eq]
  change (twistedDivRange H).mkQ
      ((ιFrac L H) ^ 2 * locToFrac H hH_ne (topCoeffH H (kappaH H αH.1.1.1))) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hmem

/-- Polymorphic compatibility lemma: an `L`-algebra map `ψ : Sec sT U →ₐ[L] CubicExt (ι_F H)`
agreeing with `x / H^n ↦ (ι_F H)⁻¹ ^ n * ι_F x` on homogeneous fractions commutes with
`openTHToCubicLoc`. -/
private lemma algHom_comp_res_openTH_eq_of_mk
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6) (hH_ne : H ≠ 0)
    (U : (CyclicThreefold L H hH).Opens) (hle : U ≤ openTH hH)
    (ψ : Sec (sT L H hH) U →ₐ[L] CubicExt (ιFrac L H))
    (hmk : ∀ (n : ℕ) (x : CubicExt H) (hx : x ∈ cyclicGrading L H (n • 6)),
      let _ : GradedRing (cyclicGrading L H) := cyclicGradedRing L H hH
      ψ (secRes (sT L H hH) hle
          (secEquivOfEq (sT L H hH) (openTH_eq_basicOpen hH).symm
            (projBasicOpenSecEquiv (tkZeroEquiv L H)
              ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH)) (by omega)
              (HomogeneousLocalization.Away.mk (cyclicGrading L H)
                ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH)) n x hx)))) =
        ⟨(ιFrac L H)⁻¹ ^ n * ιFrac L x.p0,
         (ιFrac L H)⁻¹ ^ n * ιFrac L x.p1,
         (ιFrac L H)⁻¹ ^ n * ιFrac L x.p2⟩) :
    ψ.comp (secRes (sT L H hH) hle) =
      (cubicExtMapLocToFrac hH_ne).comp (openTHToCubicLoc hH) := by
  let _ : GradedRing (cyclicGrading L H) := cyclicGradedRing L H hH
  apply AlgHom.ext
  intro s
  obtain ⟨z₀, rfl⟩ := (openTHAwayEquiv hH).surjective s
  obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective z₀
  obtain ⟨n, hn⟩ := z.den_mem
  have hfn_ne : (ofBaseGraded L H H) ^ n ≠ 0 := by
    intro h0
    have hpow : H ^ n = 0 := by
      have h1 : (ofBaseGraded L H (H ^ n)).p0 = 0 := by rw [map_pow, h0]; rfl
      exact h1
    exact hH_ne (eq_zero_of_pow_eq_zero hpow)
  have hdeg_eq : z.deg = n • 6 := by
    have hmem1 : z.den.1 ∈ cyclicGrading L H z.deg := z.den.2
    have hmem2 : z.den.1 ∈ cyclicGrading L H (n • 6) := by
      rw [← hn]
      exact SetLike.pow_mem_graded n
        ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH))
    have hden_ne : z.den.1 ≠ 0 := by rw [← hn]; exact hfn_ne
    exact DirectSum.degree_eq_of_mem_mem (cyclicGrading L H) hmem1 hmem2 hden_ne
  let a : ProjSecAway (tkZeroEquiv L H) (ofBaseGraded L H H) :=
    HomogeneousLocalization.Away.mk (cyclicGrading L H)
      ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH))
      n z.num.1 (hdeg_eq ▸ z.num.2)
  have hz_mk : HomogeneousLocalization.mk z = a := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
    congr 1
    exact Subtype.ext hn.symm
  rw [hz_mk]
  simp only [AlgHom.comp_apply]
  have hL := hmk n z.num.1 (hdeg_eq ▸ z.num.2)
  have hR : cubicExtMapLocToFrac hH_ne
      (openTHToCubicLoc hH (openTHAwayEquiv hH a)) =
      ⟨(ιFrac L H)⁻¹ ^ n * ιFrac L z.num.1.p0,
       (ιFrac L H)⁻¹ ^ n * ιFrac L z.num.1.p1,
       (ιFrac L H)⁻¹ ^ n * ιFrac L z.num.1.p2⟩ := by
    change cubicExtMapLocToFrac hH_ne
        (valToCubicLoc hH ((openTHAwayEquiv hH).symm (openTHAwayEquiv hH a))) = _
    rw [(openTHAwayEquiv hH).symm_apply_apply a]
    change cubicExtMapLocToFrac hH_ne
        (valToCubicLoc hH
          (HomogeneousLocalization.Away.mk (cyclicGrading L H)
            ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH))
            n z.num.1 (hdeg_eq ▸ z.num.2))) = _
    rw [valToCubicLoc_mk]
    apply CubicExt.ext <;>
      simp [cubicExtMapLocToFrac, locToFrac_invH, locToFrac_toPolyLoc]
  exact hL.trans hR.symm

/-- Polymorphic nonemptiness criterion: any nonzero `(ζ, -1)`-bi-eigenvector in `H³_{dR}(T/L)`
vanishing on an affine subopen `U ≤ openTH` with a compatible map to `CubicExt (ι_F H)`
forces `frameKernel H ≠ ⊥` under the `B6` / `B12` Jacobian spanning hypotheses. -/
theorem frameKernel_ne_bot_of_exists_biEigen
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6) (hH_ne : H ≠ 0)
    (hS : SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaP3Poly L H = H)
    (hB6 : ∀ P : Poly4 L, P.IsHomogeneous 6 → sigmaP3Poly L P = -P →
      P ∈ Submodule.span L (Set.range fun i : Fin 32 => FptMonomials.mon L (FptMonomials.B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars L)
    (hB12 : ∀ P : Poly4 L, P.IsHomogeneous 12 → sigmaP3Poly L P = -P →
      P ∈ Submodule.span L (Set.range fun j : Fin 16 => FptMonomials.mon L (FptMonomials.B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars L)
    (U : (CyclicThreefold L H hH).Opens) (hle : U ≤ openTH hH)
    [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (hU : Nonempty (FinAffineCover U.toScheme))
    (j₀ : U.toScheme ⟶ (openTH hH).toScheme)
    (hj₀_ι : j₀ ≫ (openTH hH).ι = U.ι)
    (hj₀ : j₀ ≫ sTH hH = U.ι ≫ sT L H hH)
    (ψ : Sec (sT L H hH) U →ₐ[L] CubicExt (ιFrac L H))
    (hmk : ∀ (n : ℕ) (x : CubicExt H) (hx : x ∈ cyclicGrading L H (n • 6)),
      let _ : GradedRing (cyclicGrading L H) := cyclicGradedRing L H hH
      ψ (secRes (sT L H hH) hle
          (secEquivOfEq (sT L H hH) (openTH_eq_basicOpen hH).symm
            (projBasicOpenSecEquiv (tkZeroEquiv L H)
              ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH)) (by omega)
              (HomogeneousLocalization.Away.mk (cyclicGrading L H)
                ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH)) n x hx)))) =
        ⟨(ιFrac L H)⁻¹ ^ n * ιFrac L x.p0,
         (ιFrac L H)⁻¹ ^ n * ιFrac L x.p1,
         (ιFrac L H)⁻¹ ^ n * ιFrac L x.p2⟩)
    (w : H_dR_cyclic_zeta hH ζ hζ 3)
    (hw_ne : w ≠ 0)
    (hw_σ : FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
      (sigmaTK_comp_sT L H hH hσH)
      (tkHasFinAffineCover L H hH) (tkHasFinAffineCover L H hH) 3 w.1 =
      FptDerivedBridge.negHC (c := @Field.toCommRing L _) w.1)
    (hw_U : FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
      (f := j₀ ≫ (openTH hH).ι) (sX := U.ι ≫ sT L H hH)
      (by rw [Category.assoc]; exact hj₀) hU (tkHasFinAffineCover L H hH) 3 w.1 =
      FptDerivedBridge.zeroHC (c := @Field.toCommRing L _)) :
    frameKernel H hH_ne ≠ ⊥ := by
  obtain rfl : hH = hS.isHomog := Subsingleton.elim _ _
  obtain rfl : hH_ne = smoothSextic_ne_zero hS := Subsingleton.elim _ _
  have hσH' : sigmaPoly L H = H := (sigmaPoly_eq_sigmaP3Poly H).trans hσH
  have hw_odd : w ∈ global_sigmaOddH3 hS ζ hζ hσH' := by
    refine (mem_global_sigmaOddH3_iff hS ζ hζ hσH' w).mpr ?_
    have h1 : ∀ (q : sigmaP3Poly L H = H),
        H_dR_pullback (sigmaTK_comp_sT L H hS.isHomog q)
          (tkHasFinAffineCover L H hS.isHomog) (tkHasFinAffineCover L H hS.isHomog) 3 w.1 = -w.1 := by
      intro q
      obtain rfl : q = hσH := Subsingleton.elim _ _
      exact hw_σ
    exact h1 _
  obtain ⟨v, hv⟩ := global_griffiths_surj_of_span_B6_B12 hS ζ hζ hσH'
    (fun P hP hσ => hB6 P hP ((sigmaPoly_eq_sigmaP3Poly P).symm.trans hσ))
    (fun P hP hσ => hB12 P hP ((sigmaPoly_eq_sigmaP3Poly P).symm.trans hσ))
    hw_odd
  have hv_ne : v ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hv
    exact hw_ne hv.symm
  have hψ := algHom_comp_res_openTH_eq_of_mk hS.isHomog (smoothSextic_ne_zero hS) U hle ψ hmk
  have hv_mem : v ∈ frameKernel H (smoothSextic_ne_zero hS) := by
    change rationalRealize H (smoothSextic_ne_zero hS) (vectorRealize H v) = 0
    rw [← global_H3_to_rationalQuot_comp_vectorRealize hS ζ hζ v, hv]
    exact global_H3_to_rationalQuot_eq_zero_of_pullback_subopen_eq_zero
      hS ζ hζ U hle hU j₀ hj₀_ι hj₀ ψ hψ w hw_U
  intro hbot
  rw [hbot] at hv_mem
  exact hv_ne ((Submodule.mem_bot L).mp hv_mem)

end PolymorphicDescent

/-! ## Part 2: Specialization to `FptSymbols.genericH` -/

section GenericSpecialization

/-- **Main Nonemptiness Theorem:**
The generic 48-dimensional rational realization kernel `FptSymbols.genericFrameKernel` is nonzero. -/
theorem genericFrameKernel_ne_bot : FptSymbols.genericFrameKernel ≠ ⊥ := by
  obtain ⟨w, hw_ne, hw_σ, hw_A0⟩ := FptGysinBinding.exists_nonzero_biEigen_res_A0_cyclic_eq_zero
  exact frameKernel_ne_bot_of_exists_biEigen
    FptNormContactMap.genericH_isHomogeneous
    FptSymbols.genericH_ne_zero
    FptDerivedBridge.genericH_smoothSextic
    FptNormContactMap.zeta3K FptNormContactMap.zeta3K_sq_add_add_one
    FptDerivedBridge.genericH_sigmaP3
    FptDerivedBridge.genericH_span_B6
    FptDerivedBridge.genericH_span_B12
    FptDerivedBridge.A0_cyclic
    FptDerivedBridge.A0_cyclic_le_openTH
    FptDerivedBridge.hA0_cyclic_cov
    FptDerivedBridge.jA0_cyclic_to_openTH
    FptDerivedBridge.jA0_cyclic_to_openTH_comp_ι
    FptDerivedBridge.jA0_cyclic_to_openTH_comp_sTH
    FptDerivedBridge.secA0CyclicToCubicFrac
    FptDerivedBridge.secA0CyclicToCubicFrac_comp_res_openTH_mk
    w hw_ne hw_σ hw_A0

end GenericSpecialization

end FptNonempty

end
