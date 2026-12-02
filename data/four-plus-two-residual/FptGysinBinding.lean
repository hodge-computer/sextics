import Proposal.FptGysinBindRes
import Proposal.FptGlobalOneForm

/-!
# Unconditional Gysin Binding and Existence of a Bi-Eigenvector Vanishing on `A₀`

This module combines the degree-37 Artinian transition matrix `FptGlobalOneForm.artMatR1` and
the nonvanishing pullback class `FptGlobalOneForm.curveU1_pullback_etaCurveC_ne_zero` on `U₁`
with the residue-bound trace theorem `FptGysinBindRes.kunnethProj13_gammaGlob_biEigen_ne_zero_of_artSys`
to prove unconditionally:

1. `kunnethProj13_gammaGlob_biEigen_ne_zero`: the `(1, 3)` Künneth component of the bi-eigen
   global Gysin class `gammaGlob_biEigen ∈ H⁴_{dR}(C × T_K / K)` is nonzero.
2. `exists_nonzero_biEigen_res_A0_cyclic_eq_zero`: there exists a nonzero `(ζ₃, -1)`-bi-eigenvector
   `w ∈ H³_{dR}(CyclicThreefold K genericH / K)[ζ₃]` whose pullback to the off-graph affine open
   `A0_cyclic` vanishes.
-/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptCech FptNormContactMap FptCechOmegaLift
open FptGysinClass FptPurityBadLocus FptGysinBindP3 FptGysinBindGlobal
open FptGysinBindRes FptGlobalOneForm

namespace FptGysinBinding

/-! ## Part 1: Degree-37 Artinian System on `R₁` -/

/-- The degree-37 Artinian transition system on `R₁` obtained from `FptGlobalOneForm.artMatR1`. -/
def artSysR1_37 : ArtSysR1 where
  f := gensArtR1
  d := degsArt4
  hf := gensArtR1_homog
  N := 37
  hN := by decide
  hdN := fun j => by fin_cases j <;> decide
  A := artMatR1
  hA_homog := fun i j => (artMatB0_hom i j).map b0ToR1
  hA := fun i => artMatR1_eq i
  hsum_ge := by decide

private lemma etaCoeffR1_eq_artSys_coeff :
    (testNumR1P3 * artSysR1_37.A.det).coeff (diagExpP3 artSysR1_37.N) = etaCoeffR1 := by
  change (testNumR1 * artMatR1.det).coeff (diagExpP3 37) =
    (testNumR1 * artMatR1.det).coeff (Finsupp.equivFunOnFinite.symm fun _ => 37 - 1)
  rfl

/-! ## Part 2: Identification of `r1SecEquiv` with `secEquivCurveU1Top.symm` -/

/-- `FptGlobalOneForm.secEquivCurveU1Top` is the inverse of `FptGysinClass.r1SecEquiv`. -/
theorem secEquivCurveU1Top_r1SecEquiv (r : R1) :
    secEquivCurveU1Top (r1SecEquiv r) = r := by
  have hImg : curveU1.ι ''ᵁ (⊤ : curveU1.toScheme.Opens) = curveU1 := by
    apply TopologicalSpace.Opens.ext; ext y; simp [Scheme.Opens.opensRange_ι]
  have hImg1 : curveU1Hom ''ᵁ (⊤ : (Spec (CommRingCat.of R1)).Opens) = curveU1 := by
    apply TopologicalSpace.Opens.ext; ext y; simp [curveU1, Scheme.Hom.opensRange]
  have hle1 : (⊤ : (Spec (CommRingCat.of R1)).Opens) ≤ curveU1Hom ⁻¹ᵁ curveU1 := by
    rw [← hImg1]; exact (curveU1Hom.preimage_image_eq ⊤).ge
  let φ : Sec sC curveU1 →+* R1 :=
    (curveU1Hom.appLE curveU1 ⊤ hle1 ≫ (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom
  -- Show `secEquivCurveU1Open y = φ y` for every `y : Sec sC curveU1`.
  have hOpen_eq : ∀ y : Sec sC curveU1, secEquivCurveU1Open y = φ y := fun y => by
    rw [show secEquivCurveU1Open y = _ from
      GlueTwoAffineData.secEquivOfOpenImmersion_apply sC curveU1Hom
        (by
          have h0 : curveGlueData.ι false ≫ sC =
              Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
            curveOpenCover.ι_glueMorphisms _ _ false
          rw [curveU1Hom, Category.assoc, h0, ← Spec.map_comp]
          congr 1)
        rfl hImg1 y]
    change (curveC.presheaf.map (eqToHom hImg1).op ≫
        curveU1Hom.appLE (curveU1Hom ''ᵁ ⊤) ⊤ (curveU1Hom.preimage_image_eq ⊤).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom y =
      (curveU1Hom.appLE curveU1 ⊤ hle1 ≫ (Scheme.ΓSpecIso (CommRingCat.of R1)).hom).hom y
    have hmap : curveC.presheaf.map (eqToHom hImg1).op ≫
        curveU1Hom.appLE (curveU1Hom ''ᵁ ⊤) ⊤ (curveU1Hom.preimage_image_eq ⊤).ge =
      curveU1Hom.appLE curveU1 ⊤ hle1 := by
      rw [Subsingleton.elim (eqToHom hImg1) (homOfLE hImg1.le)]
      exact Scheme.Hom.map_appLE curveU1Hom (curveU1Hom.preimage_image_eq ⊤).ge (homOfLE hImg1.le).op
    rw [← Category.assoc, hmap]
  -- Show `secEquivCurveU1Top (secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y)) = secEquivCurveU1Open y`.
  have hTop_eq : ∀ y : Sec sC curveU1,
      secEquivCurveU1Top
        (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y)) =
      secEquivCurveU1Open y := fun y => by
    change secEquivCurveU1Open
      (((curveU1.ι.appIso ⊤).inv ≫ curveC.presheaf.map (eqToHom hImg.symm).op).hom
        ((curveU1.ι.appLE (curveU1.ι ''ᵁ ⊤) ⊤ (curveU1.ι.preimage_image_eq ⊤).ge).hom
          ((curveC.presheaf.map (homOfLE hImg.le).op).hom y))) = secEquivCurveU1Open y
    congr 1
    have hcomp : curveC.presheaf.map (homOfLE hImg.le).op ≫
        curveU1.ι.appLE (curveU1.ι ''ᵁ ⊤) ⊤ (curveU1.ι.preimage_image_eq ⊤).ge ≫
        (curveU1.ι.appIso ⊤).inv ≫ curveC.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
      rw [Scheme.Hom.appLE_appIso_inv_assoc, ← Functor.map_comp, ← Functor.map_comp,
        ← op_comp, ← op_comp]
      have hid : (eqToHom hImg.symm ≫ homOfLE (le_refl (curveU1.ι ''ᵁ ⊤))) ≫ homOfLE hImg.le =
          𝟙 curveU1 :=
        Subsingleton.elim _ _
      rw [hid, op_id, CategoryTheory.Functor.map_id]
    exact congrArg (fun ψ => ψ.hom y) hcomp
  -- Apply `hTop_eq` and `hOpen_eq` to the preimage `y` of `r` under `e1`.
  have hphi_surj : Function.Surjective φ :=
    (Scheme.ΓSpecIso (CommRingCat.of R1)).commRingCatIsoToRingEquiv.surjective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq curveU1Hom hImg1 hle1).2
  obtain ⟨y, hy⟩ := hphi_surj r
  have hr1 : r1SecEquiv r =
      KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y) := by
    have heq_y : (r1SecEquiv.symm
        (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y))) = r := by
      rw [← hy]
      change φ ((secRes sC (le_of_eq hImg.symm))
        ((KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤).symm
          (KunnethPullbackAux.secOpenEquiv curveU1.ι sC ⊤ (secRes sC (le_of_eq hImg) y)))) = φ y
      rw [AlgEquiv.symm_apply_apply]
      congr 1
      exact (AlgHom.congr_fun (secRes_comp sC (le_of_eq hImg.symm) (le_of_eq hImg)) y).trans
        (AlgHom.congr_fun (secRes_id sC _) y)
    exact (r1SecEquiv.symm.injective (by rw [AlgEquiv.symm_apply_apply]; exact heq_y.symm))
  rw [hr1, hTop_eq y, hOpen_eq y, hy]

theorem secEquivCurveU1Top_symm_eq_r1SecEquiv :
    secEquivCurveU1Top.symm = r1SecEquiv := by
  ext r
  apply secEquivCurveU1Top.injective
  rw [AlgEquiv.apply_symm_apply, secEquivCurveU1Top_r1SecEquiv]

/-! ## Part 3: Nonvanishing of `r1OneFormClass etaCoeffR1` and Unconditional Binding -/

private lemma covCurveU1_eq_curveU1Cover1 : covCurveU1 = curveU1Cover1 := rfl

/-- `r1OneFormClass etaCoeffR1` equals the pullback of the global regular 1-form class
`etaCurveC_class ⟨curveCover2⟩` to `U₁`, hence is nonzero. -/
theorem r1OneFormClass_etaCoeffR1_ne_zero :
    r1OneFormClass etaCoeffR1 ≠ 0 := by
  have hne := curveU1_pullback_etaCurveC_ne_zero ⟨curveCover2⟩ ⟨curveU1Cover1⟩
  obtain ⟨hcU1, heq⟩ := curveU1_pullback_etaCurveC_eq_etaR1 ⟨curveCover2⟩ ⟨curveU1Cover1⟩
  have hcov : covCurveU1 = curveU1Cover1 := covCurveU1_eq_curveU1Cover1
  -- Compare the two cocycles via `subst` on `sep1 = sep2`, `hcov1 = hcov2`, and `covCurveU1 = curveU1Cover1`.
  have haux : ∀ (sep1 sep2 : curveU1.toScheme.IsSeparated)
      (hcov1 hcov2 : Nonempty (FinAffineCover curveU1.toScheme))
      (W1 W2 : FinAffineCover curveU1.toScheme) (hW : W1 = W2)
      (c1 : (cechDeRhamComplex (curveU1.ι ≫ sC) W1).obj 1)
      (hc1 : (cechDeRhamComplex (curveU1.ι ≫ sC) W1).d 1 c1 = 0)
      (c2 : (cechDeRhamComplex (curveU1.ι ≫ sC) W2).obj 1)
      (hc2 : (cechDeRhamComplex (curveU1.ι ≫ sC) W2).d 1 c2 = 0),
      (hW ▸ c1) = c2 →
      @H_dR_equiv K _ curveU1.toScheme sep1 (curveU1.ι ≫ sC) hcov1 W1 1
        ((cechDeRhamComplex (curveU1.ι ≫ sC) W1).mkH 1 c1 hc1) =
      @H_dR_equiv K _ curveU1.toScheme sep2 (curveU1.ι ≫ sC) hcov2 W2 1
        ((cechDeRhamComplex (curveU1.ι ≫ sC) W2).mkH 1 c2 hc2) := by
    intro sep1 sep2 hcov1 hcov2 W1 W2 hW c1 hc1 c2 hc2 hce
    subst hW
    have hsep : sep1 = sep2 := Subsingleton.elim _ _
    subst hsep
    have hcov_eq : hcov1 = hcov2 := Subsingleton.elim _ _
    subst hcov_eq
    subst hce
    rfl
  have hclass_eq :
      @H_dR_equiv K _ curveU1.toScheme
          ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
          (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covCurveU1 1
          ((cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 _ hcU1) =
        r1OneFormClass etaCoeffR1 := by
    unfold r1OneFormClass
    apply haux _ _ _ _ covCurveU1 curveU1Cover1 hcov _ hcU1 (r1OneFormCocycle etaCoeffR1)
      (r1OneFormCocycle_closed etaCoeffR1)
    -- Show the two cocycles coincide (using `covCurveU1 = curveU1Cover1` = `rfl`).
    dsimp only [hcov]
    funext p q hpq
    cases p with
    | zero =>
      change (0 : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ 0 q) = _
      exact (r1OneFormCocycle_eq_zero_of_ne etaCoeffR1 hpq (by omega)).symm
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero =>
          funext α
          have hα : α = ![(0 : Fin 1)] := by
            funext m; fin_cases m
            exact Fin.ext (by have := (α 0).isLt; change (α 0).val = 0; dsimp [covCurveU1] at this; omega)
          subst hα
          unfold r1OneFormCocycle
          simp only [and_self, ↓reduceDIte]
          have h_eq : ∀ (U : curveU1.toScheme.Opens) (hU : U = ⊤) (hle : U ≤ ⊤),
              deRhamMap (((hU ▸ AlgEquiv.refl : Sec (curveU1.ι ≫ sC) U ≃ₐ[K]
                Sec (curveU1.ι ≫ sC) ⊤).trans secEquivCurveU1Top).symm.toAlgHom) 1
                (deRham1OfKaehler etaR1) =
              deRhamSecRes (curveU1.ι ≫ sC) hle 1 (r1OneFormSec etaCoeffR1) := by
            intro U hU hle
            subst hU
            rw [deRhamSecRes, secRes_id, deRhamMap_id, LinearMap.id_apply]
            apply Subtype.ext
            change deRhamAlgMap secEquivCurveU1Top.symm.toAlgHom
                (ExteriorAlgebra.ι R1 (etaCoeffR1 • KaehlerDifferential.D K R1 tParamR1)) =
              r1SecEquiv etaCoeffR1 •
                ExteriorAlgebra.ι (Sec (curveU1.ι ≫ sC) ⊤)
                  (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1))
            rw [secEquivCurveU1Top_symm_eq_r1SecEquiv, deRhamAlgMap_ι, kaehlerMap_smul,
              kaehlerMap_D, LinearMap.map_smul]
            rfl
          exact h_eq _ _ (opensInter_le curveU1Cover1.open_ (![(0 : Fin 1)]) 0)
        | succ q' =>
          change (0 : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ 1 (q' + 1)) = _
          exact (r1OneFormCocycle_eq_zero_of_ne etaCoeffR1 hpq (by omega)).symm
      | succ p'' =>
        change (0 : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ (p'' + 2) q) = _
        exact (r1OneFormCocycle_eq_zero_of_ne etaCoeffR1 hpq (by omega)).symm
  intro h0
  exact hne (heq.trans (hclass_eq.trans h0))

/-- **Unconditional Nonvanishing of the `(1, 3)` Künneth Component of `gammaGlob_biEigen`:** -/
theorem kunnethProj13_gammaGlob_biEigen_ne_zero :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ FptPurityGlobal.hCxTK_cov gammaGlob_biEigen ≠ 0 :=
  kunnethProj13_gammaGlob_biEigen_ne_zero_of_artSys artSysR1_37 rfl rfl
    (by rw [etaCoeffR1_eq_artSys_coeff]; exact r1OneFormClass_etaCoeffR1_ne_zero)

/-- **Unconditional Existence of a Nonzero `(ζ₃, -1)`-Bi-Eigenvector Vanishing on `A0_cyclic`:** -/
theorem exists_nonzero_biEigen_res_A0_cyclic_eq_zero :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one 3,
      w ≠ 0 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
          FptDerivedBridge.genericH_sigmaP3)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.negHC (c := @Field.toCommRing K _) w.1 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (f := FptDerivedBridge.jA0_cyclic_to_openTH ≫
          (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι)
        (sX := FptDerivedBridge.A0_cyclic.ι ≫
          FptCyclicHomotopy.sT K FptSymbols.genericH genericH_isHomogeneous)
        (by rw [Category.assoc]; exact FptDerivedBridge.jA0_cyclic_to_openTH_comp_sTH)
        FptDerivedBridge.hA0_cyclic_cov
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.zeroHC (c := @Field.toCommRing K _) :=
  exists_nonzero_biEigen_res_A0_cyclic_eq_zero_of_artSys artSysR1_37 rfl rfl
    (by rw [etaCoeffR1_eq_artSys_coeff]; exact r1OneFormClass_etaCoeffR1_ne_zero)

end FptGysinBinding

end
