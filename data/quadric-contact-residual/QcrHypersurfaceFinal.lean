import Proposal.QcrHypersurfaceBridge
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.RingTheory.Flat.Equalizer
import HodgeComputer.Constructions.CechDeRham.CartierTrace

/-!
# Symmetry and comparison for the generic hypersurface residue construction

This module builds on the frozen geometric residue construction. It proves symmetry
naturality, trace invariance, and descent of basic differential forms through local Laurent
presentations. The resulting Euler comparisons bind the geometric residue sequence to the
Griffiths frame and extract a nontrivial frame kernel from a supported character class.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham QcrSymbols QcrGriffithsBridge QcrHypersurfaceResidue
open QcrHypersurfaceBridge
open scoped BigOperators

namespace QcrHypersurfaceFinal

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] SmoothDivisorData.residue SmoothDivisorData.gysinPushforward

private lemma genericField_commRing_eq :
    @Eq (CommRing GenericField)
      (@OreLocalization.instCommRing ParamPoly _ _ _)
      (@Field.toCommRing GenericField (FractionRing.field ParamPoly)) := rfl

private lemma h_dR_pullback_commRing_heq
    {K : Type} {c₁ c₂ : CommRing K} (hc : c₁ = c₂)
    {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {sX₁ : X ⟶ Spec (@CommRingCat.of K c₁)} {sY₁ : Y ⟶ Spec (@CommRingCat.of K c₁)}
    {sX₂ : X ⟶ Spec (@CommRingCat.of K c₂)} {sY₂ : Y ⟶ Spec (@CommRingCat.of K c₂)}
    (hsX : HEq sX₁ sX₂) (hsY : HEq sY₁ sY₂)
    {f : X ⟶ Y} (hf₁ : f ≫ sY₁ = sX₁) (hf₂ : f ≫ sY₂ = sX₂)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ)
    (z₁ : @H_dR K c₁ Y sY₁ hY n) (z₂ : @H_dR K c₂ Y sY₂ hY n) (hz : HEq z₁ z₂) :
    HEq
      (@DFunLike.coe _ _ _
        (@LinearMap.instFunLike K K _ _
          (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K c₁))
          (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K c₁))
          (@AddCommGroup.toAddCommMonoid _ (@H_dR.addCommGroup K c₁ Y sY₁ hY n))
          (@AddCommGroup.toAddCommMonoid _ (@H_dR.addCommGroup K c₁ X sX₁ hX n))
          (@H_dR.module K c₁ Y sY₁ hY n) (@H_dR.module K c₁ X sX₁ hX n)
          (@RingHom.id K (@Semiring.toNonAssocSemiring K
            (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K c₁)))))
        (@H_dR_pullback K c₁ X Y _ _ sX₁ sY₁ f hf₁ hX hY n) z₁)
      (@DFunLike.coe _ _ _
        (@LinearMap.instFunLike K K _ _
          (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K c₂))
          (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K c₂))
          (@AddCommGroup.toAddCommMonoid _ (@H_dR.addCommGroup K c₂ Y sY₂ hY n))
          (@AddCommGroup.toAddCommMonoid _ (@H_dR.addCommGroup K c₂ X sX₂ hX n))
          (@H_dR.module K c₂ Y sY₂ hY n) (@H_dR.module K c₂ X sX₂ hX n)
          (@RingHom.id K (@Semiring.toNonAssocSemiring K
            (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K c₂)))))
        (@H_dR_pullback K c₂ X Y _ _ sX₂ sY₂ f hf₂ hX hY n) z₂) := by
  subst hc; cases hsX; cases hsY; cases hz; rfl

private lemma hUnit_abstract
    {K : Type} {c₁ c₂ : CommRing K} (hc : c₁ = c₂)
    {M : Scheme} [M.IsSeparated]
    {sM₁ : M ⟶ Spec (@CommRingCat.of K c₁)} {sM₂ : M ⟶ Spec (@CommRingCat.of K c₂)}
    (hsM : HEq sM₁ sM₂)
    (cov : FinAffineCover M) (I : M.IdealSheafData)
    (fM : M ⟶ M) [IsOpenImmersion fM]
    (hfM₁ : fM ≫ sM₁ = sM₁) (hfM₂ : fM ≫ sM₂ = sM₂)
    (hI : I.comap fM = I)
    (ρ : Fin cov.m → Fin cov.m)
    (hρ : ∀ k, cov.open_ k ≤ fM ⁻¹ᵁ cov.open_ (ρ k))
    {q : ℕ} (α : Fin (q + 1) → Fin cov.m)
    (tT₁ : @Sec K c₁ M sM₁ (cov.inter (ρ ∘ α)))
    (tT₂ : @Sec K c₂ M sM₂ (cov.inter (ρ ∘ α))) (htT : HEq tT₁ tT₂)
    (tS₁ : @Sec K c₁ M sM₁ (cov.inter α))
    (tS₂ : @Sec K c₂ M sM₂ (cov.inter α)) (htS : HEq tS₁ tS₂)
    (hT : I.ideal ⟨cov.inter (ρ ∘ α), cov.inter_isAffine (ρ ∘ α)⟩ = Ideal.span {tT₁})
    (hS : I.ideal ⟨cov.inter α, cov.inter_isAffine α⟩ = Ideal.span {tS₁})
    (hreg : IsSMulRegular (@Sec K c₁ M sM₁ (cov.inter α)) tS₁) :
    ∃ u : (@Sec K c₂ M sM₂ (cov.inter α))ˣ,
      @secPullback K c₂ M M sM₂ sM₂ fM hfM₂ (cov.inter (ρ ∘ α)) (cov.inter α)
        (fun x hx ↦ (mem_opensInter cov.open_ (ρ ∘ α) (fM x)).mpr
          (fun k ↦ hρ (α k) ((mem_opensInter cov.open_ α x).mp hx k)))
        tT₂ = (u : @Sec K c₂ M sM₂ (cov.inter α)) * tS₂ := by
  subst hc; cases hsM; cases htT; cases htS
  let hα : cov.inter α ≤ fM ⁻¹ᵁ cov.inter (ρ ∘ α) := fun x hx ↦
    (mem_opensInter cov.open_ (ρ ∘ α) (fM x)).mpr
      (fun k ↦ hρ (α k) ((mem_opensInter cov.open_ α x).mp hx k))
  let F := @secPullback K c₁ M M sM₁ sM₁ fM hfM₁ _ _ hα
  have hm := ideal_comap_appLE fM I (cov.inter_isAffine (ρ ∘ α)) (cov.inter_isAffine α) hα
  have he := congrArg (fun J : M.IdealSheafData ↦ J.ideal ⟨cov.inter α, cov.inter_isAffine α⟩) hI
  have hs : (Ideal.span ({tT₁} : Set (@Sec K c₁ M sM₁ (cov.inter (ρ ∘ α))))).map F.toRingHom =
      Ideal.span {F tT₁} :=
    (Ideal.map_span F.toRingHom {tT₁}).trans (congrArg Ideal.span (Set.image_singleton))
  exact unit_mul_of_span_singleton_eq hreg
    (hs.symm.trans ((congrArg (fun J ↦ J.map F.toRingHom) hT).symm.trans (hm.trans (he.trans hS))))

instance H_projAction_isIso (g : Symmetry.H) : IsIso (H_projAction g) := by
  refine ⟨⟨H_projAction g⁻¹, ?_, ?_⟩⟩
  · rw [← H_projAction_mul, mul_inv_cancel, H_projAction_one]
  · rw [← H_projAction_mul, inv_mul_cancel, H_projAction_one]

instance H_X_Action_isIso (g : Symmetry.H) : IsIso (H_X_Action g) := by
  refine ⟨⟨H_X_Action g⁻¹, ?_, ?_⟩⟩
  · rw [← H_X_Action_mul, mul_inv_cancel, H_X_Action_one]
  · rw [← H_X_Action_mul, inv_mul_cancel, H_X_Action_one]

/-- The ambient symmetry restricted to the hypersurface complement. -/
def H_U_Action (g : Symmetry.H) : U_X ⟶ U_X :=
  openRestrictHom (H_projAction g) complementOpen complementOpen
    (H_projAction_preimage_complement g).ge

@[reassoc]
lemma H_U_Action_jU (g : Symmetry.H) : H_U_Action g ≫ jU = jU ≫ H_projAction g :=
  openRestrictHom_ι _ _ _ _

lemma H_U_Action_one : H_U_Action 1 = 𝟙 U_X := by
  apply (cancel_mono jU).mp
  rw [H_U_Action_jU, H_projAction_one, Category.comp_id, Category.id_comp]

lemma H_U_Action_mul (g h : Symmetry.H) :
    H_U_Action (g * h) = H_U_Action g ≫ H_U_Action h := by
  apply (cancel_mono jU).mp
  rw [H_U_Action_jU, H_projAction_mul, Category.assoc, H_U_Action_jU, H_U_Action_jU_assoc]

lemma H_U_Action_comp_sU (g : Symmetry.H) : H_U_Action g ≫ sU = sU := by
  change H_U_Action g ≫ (jU ≫ sP5) = _
  rw [← Category.assoc, H_U_Action_jU, Category.assoc, H_projAction_comp_sP5]
  rfl

/-- Cohomological symmetry representation on the actual affine complement. -/
def H_U_Rep (n : ℤ) : Symmetry.H →* Module.End GenericField (H_dR sU hU n) :=
  cohomologyRepresentation sU hU H_U_Action H_U_Action_one H_U_Action_mul H_U_Action_comp_sU n

lemma H_projAction_image_closed (g : Symmetry.H) :
    H_projAction g '' (hypersurfaceClosed : Set P5_K) = hypersurfaceClosed := by
  apply Set.Subset.antisymm (H_projAction_preserves_hypersurface g)
  intro x hx
  refine ⟨H_projAction g⁻¹ x,
    H_projAction_preserves_hypersurface g⁻¹ ⟨x, hx, rfl⟩, ?_⟩
  change (H_projAction g⁻¹ ≫ H_projAction g) x = x
  have h : H_projAction g⁻¹ ≫ H_projAction g = 𝟙 P5_K := by
    rw [← H_projAction_mul, inv_mul_cancel, H_projAction_one]
  exact congrArg (fun f : P5_K ⟶ P5_K ↦ f x) h

lemma hypersurfaceIdeal_map_action (g : Symmetry.H) :
    hypersurfaceIdeal.map (H_projAction g) = hypersurfaceIdeal := by
  have hcl : Closeds.closure (H_projAction g '' (hypersurfaceClosed : Set P5_K)) =
      hypersurfaceClosed := by
    refine le_antisymm (Closeds.closure_le.mpr (H_projAction_preserves_hypersurface g)) ?_
    change (hypersurfaceClosed : Set P5_K) ⊆
      closure (H_projAction g '' (hypersurfaceClosed : Set P5_K))
    exact (H_projAction_image_closed g).ge.trans subset_closure
  exact (Scheme.IdealSheafData.map_vanishingIdeal (H_projAction g) hypersurfaceClosed).trans
    (congrArg Scheme.IdealSheafData.vanishingIdeal hcl)

lemma hypersurfaceIdeal_comap_action (g : Symmetry.H) :
    hypersurfaceIdeal.comap (H_projAction g) = hypersurfaceIdeal := by
  have hle (h : Symmetry.H) : hypersurfaceIdeal.comap (H_projAction h) ≤ hypersurfaceIdeal :=
    (congrArg (fun I : P5_K.IdealSheafData ↦ I.comap (H_projAction h))
      (hypersurfaceIdeal_map_action h)).ge.trans
        (hypersurfaceIdeal.comap_map_le (H_projAction h))
  apply le_antisymm (hle g)
  have h := Scheme.IdealSheafData.comap_mono (H_projAction g) (hle g⁻¹)
  have he : (hypersurfaceIdeal.comap (H_projAction g⁻¹)).comap (H_projAction g) =
      hypersurfaceIdeal := by
    rw [← Scheme.IdealSheafData.comap_comp, ← H_projAction_mul,
      mul_inv_cancel, H_projAction_one, Scheme.IdealSheafData.comap_id]
  exact he.ge.trans h

/-- An invariant ideal and a cover refinement determine the required local unit factors. -/
def hypersurfaceHomOfRefinement
    (fM : P5_K ⟶ P5_K) [IsOpenImmersion fM] (fU : U_X ⟶ U_X) (fZ : genericX ⟶ genericX)
    (hfM : fM ≫ sP5 = sP5) (hfU : fU ≫ sU = sU) (hfZ : fZ ≫ sX = sX)
    (hsqU : fU ≫ jU = jU ≫ fM) (hsqZ : fZ ≫ iX = iX ≫ fM)
    (hI : hypersurfaceIdeal.comap fM = hypersurfaceIdeal)
    (ρ : Fin jacobianAmbientCover.m → Fin jacobianAmbientCover.m)
    (hρ : ∀ k, jacobianAmbientCover.open_ k ≤ fM ⁻¹ᵁ jacobianAmbientCover.open_ (ρ k)) :
    SmoothDivisorHom hypersurfaceDivisorData hypersurfaceDivisorData hfM hfU hfZ where
  hsqU := hsqU
  hsqZ := hsqZ
  ρ := ρ
  hρM := hρ
  hρU k := by
    change jU ⁻¹ᵁ jacobianAmbientCover.open_ k ≤
      fU ⁻¹ᵁ (jU ⁻¹ᵁ jacobianAmbientCover.open_ (ρ k))
    exact (jU.preimage_mono (hρ k)).trans
      (congrArg (fun f ↦ f ⁻¹ᵁ jacobianAmbientCover.open_ (ρ k)) hsqU.symm).le
  hρZ k := by
    change iX ⁻¹ᵁ jacobianAmbientCover.open_ k ≤
      fZ ⁻¹ᵁ (iX ⁻¹ᵁ jacobianAmbientCover.open_ (ρ k))
    exact (iX.preimage_mono (hρ k)).trans
      (congrArg (fun f ↦ f ⁻¹ᵁ jacobianAmbientCover.open_ (ρ k)) hsqZ.symm).le
  hUnit {q} α :=
    hUnit_abstract (K := GenericField) genericField_commRing_eq
      (sM₁ := sProjSpace GenericField 5) (sM₂ := sProjSpace GenericField 5) HEq.rfl
      jacobianAmbientCover hypersurfaceIdeal fM hfM hfM hI ρ hρ α
      (intersectionEquation (sProjSpace GenericField 5) jacobianAmbientCover ambientChartSection (ρ ∘ α))
      (intersectionEquation (sProjSpace GenericField 5) jacobianAmbientCover ambientChartSection (ρ ∘ α))
      HEq.rfl
      (intersectionEquation (sProjSpace GenericField 5) jacobianAmbientCover ambientChartSection α)
      (intersectionEquation (sProjSpace GenericField 5) jacobianAmbientCover ambientChartSection α)
      HEq.rfl
      (intersectionEquation_ideal (sProjSpace GenericField 5) jacobianAmbientCover
        ambientChartSection hypersurfaceIdeal ambientChartSection_ideal (ρ ∘ α))
      (intersectionEquation_ideal (sProjSpace GenericField 5) jacobianAmbientCover
        ambientChartSection hypersurfaceIdeal ambientChartSection_ideal α)
      (isSmoothPrincipal_regular (intersectionEquation_smooth (sProjSpace GenericField 5)
        jacobianAmbientCover ambientChartSection ambientChartSection_smooth α))

lemma pderiv_polynomialAction (g : Symmetry.H) (i : Fin 6) (P : GenericSpatialPoly) :
    MvPolynomial.pderiv (Symmetry.coordinateIndex g i) (Symmetry.polynomialAction g P) =
      MvPolynomial.C (Symmetry.signUnit (Symmetry.coordinateSign g i) : GenericField) *
        Symmetry.polynomialAction g (MvPolynomial.pderiv i P) := by
  have hx (j : Fin 6) :
      MvPolynomial.pderiv (Symmetry.coordinateIndex g i)
          (Symmetry.polynomialAction g (MvPolynomial.X j)) =
        MvPolynomial.C (Symmetry.signUnit (Symmetry.coordinateSign g i) : GenericField) *
          Symmetry.polynomialAction g (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
    by_cases h : i = j
    · subst j
      simp [Symmetry.polynomialAction_X]
    · have hσ : Symmetry.coordinateIndex g i ≠ Symmetry.coordinateIndex g j :=
        fun e ↦ h ((H_coordPerm g).injective e)
      simp [Symmetry.polynomialAction_X, h, hσ]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add]
  | mul_X P j hP =>
    simp only [map_mul, map_add, MvPolynomial.pderiv_mul, hP, hx]
    rw [mul_assoc, mul_left_comm (Symmetry.polynomialAction g P), ← mul_add]

lemma polynomialAction_pderiv (g : Symmetry.H) (i : Fin 6) (P : GenericSpatialPoly) :
    Symmetry.polynomialAction g (MvPolynomial.pderiv i P) =
      MvPolynomial.C (((H_coordSign g i)⁻¹ : GenericFieldˣ) : GenericField) *
        MvPolynomial.pderiv (H_coordPerm g i) (Symmetry.polynomialAction g P) := by
  change Symmetry.polynomialAction g (MvPolynomial.pderiv i P) =
    MvPolynomial.C (((Symmetry.signUnit (Symmetry.coordinateSign g i))⁻¹ :
      GenericFieldˣ) : GenericField) *
        MvPolynomial.pderiv (Symmetry.coordinateIndex g i) (Symmetry.polynomialAction g P)
  rw [pderiv_polynomialAction, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

def H_chartMap (g : Symmetry.H) (ia : QcrEtaleCharts.ChartIdx) : QcrEtaleCharts.ChartIdx :=
  ⟨(H_coordPerm g ia.val.1, H_coordPerm g ia.val.2),
    fun h ↦ ia.property ((H_coordPerm g).injective h)⟩

lemma H_chartMap_inv (g : Symmetry.H) (ia : QcrEtaleCharts.ChartIdx) :
    H_chartMap g (H_chartMap g⁻¹ ia) = ia := by
  apply Subtype.ext
  apply Prod.ext
  · exact (H_coordPerm g).apply_symm_apply ia.val.1
  · exact (H_coordPerm g).apply_symm_apply ia.val.2

lemma H_projAction_preimage_jacobian (g : Symmetry.H) (ia : QcrEtaleCharts.ChartIdx) :
    H_projAction g ⁻¹ᵁ jacobianOpen ia = jacobianOpen (H_chartMap g ia) := by
  have hp : Symmetry.polynomialAction g
      (MvPolynomial.X ia.val.2 * MvPolynomial.pderiv ia.val.1 genericF) =
        MvPolynomial.C ((H_coordSign g ia.val.2 * (H_coordSign g ia.val.1)⁻¹ :
          GenericFieldˣ) : GenericField) *
            (MvPolynomial.X (H_coordPerm g ia.val.2) *
              MvPolynomial.pderiv (H_coordPerm g ia.val.1) genericF) := by
    rw [map_mul, Symmetry.polynomialAction_X, polynomialAction_pderiv,
      Symmetry.polynomialAction_genericF]
    change MvPolynomial.C (H_coordSign g ia.val.2 : GenericField) *
        MvPolynomial.X (H_coordPerm g ia.val.2) *
          (MvPolynomial.C (((H_coordSign g ia.val.1)⁻¹ : GenericFieldˣ) : GenericField) *
            MvPolynomial.pderiv (H_coordPerm g ia.val.1) genericF) = _
    rw [Units.val_mul, map_mul]
    ring
  exact (H_projAction_preimage_basicOpen g _).trans
    ((congrArg (projOpenH GenericField 5) hp).trans
      (projOpenH_C_mul_unit GenericField 5 _ _))

/-- Refinement of the Jacobian cover induced by an ambient symmetry. -/
def symmetryRefinement (g : Symmetry.H) :
    Fin jacobianAmbientCover.m → Fin jacobianAmbientCover.m :=
  Fin.cases (0 : Fin (Fintype.card QcrEtaleCharts.ChartIdx + 1)) (fun k ↦
    ((Fintype.equivFin QcrEtaleCharts.ChartIdx)
      (H_chartMap g⁻¹ ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k))).succ)

lemma symmetryRefinement_le (g : Symmetry.H) (k : Fin jacobianAmbientCover.m) :
    jacobianAmbientCover.open_ k ≤
      H_projAction g ⁻¹ᵁ jacobianAmbientCover.open_ (symmetryRefinement g k) := by
  induction k using Fin.cases with
  | zero => exact (H_projAction_preimage_complement g).ge
  | succ k =>
    change jacobianOpen ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) ≤ _
    simpa only [symmetryRefinement, Fin.cases_succ, jacobianAmbientCover,
      jacobianAmbientOpens, Equiv.symm_apply_apply, H_projAction_preimage_jacobian,
      H_chartMap_inv] using
      (le_refl (jacobianOpen ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)))

/-- Naturality data for the symmetry of the actual smooth hypersurface divisor. -/
def hypersurfaceSymmetryHom (g : Symmetry.H) :
    SmoothDivisorHom hypersurfaceDivisorData hypersurfaceDivisorData
      (H_projAction_comp_sP5 g) (H_U_Action_comp_sU g) (H_X_Action_comp_sX g) :=
  hypersurfaceHomOfRefinement (H_projAction g) (H_U_Action g) (H_X_Action g)
    (H_projAction_comp_sP5 g) (H_U_Action_comp_sU g) (H_X_Action_comp_sX g)
    (H_U_Action_jU g) (H_X_Action_iX g) (hypersurfaceIdeal_comap_action g)
    (symmetryRefinement g) (symmetryRefinement_le g)

lemma H_X_Rep_eq_pullback (n : ℤ) (g : Symmetry.H) :
    H_X_Rep n g = H_dR_pullback (H_X_Action_comp_sX g) hX hX n := rfl

lemma H_U_Rep_eq_pullback (n : ℤ) (g : Symmetry.H) :
    H_U_Rep n g = H_dR_pullback (H_U_Action_comp_sU g) hU hU n := rfl

lemma H_P5_Rep_eq_pullback (n : ℤ) (g : Symmetry.H) :
    H_P5_Rep n g = H_dR_pullback
      (sX := sProjSpace GenericField 5) (sY := sProjSpace GenericField 5)
      (H_projAction_comp_sP5 g) hP5 hP5 n := rfl

attribute [local irreducible] H_X_Rep H_U_Rep H_P5_Rep
attribute [local irreducible] hypersurfaceDivisorData hypersurfaceOpenDivisorData
attribute [local irreducible] hypersurfaceSymmetryHom

/-- Residue commutes with the geometric symmetry, in every nonnegative degree. -/
lemma residue_H_equivariant (n : ℕ) (g : Symmetry.H)
    (z : H_dR sU hU (Int.ofNat (n + 1))) :
    H_dR_pullback (H_X_Action_comp_sX g) hX hX (Int.ofNat n)
        (hypersurfaceDivisorData.residue hP5 hU hX n z) =
      hypersurfaceDivisorData.residue hP5 hU hX n
        (H_dR_pullback (H_U_Action_comp_sU g) hU hU (Int.ofNat (n + 1)) z) := by
  have h1 := h_dR_pullback_commRing_heq (K := GenericField) genericField_commRing_eq
    (sX₁ := sX) (sY₁ := sX) (sX₂ := sX) (sY₂ := sX) HEq.rfl HEq.rfl
    (H_X_Action_comp_sX g) (H_X_Action_comp_sX g) hX hX (Int.ofNat n)
    (hypersurfaceDivisorData.residue hP5 hU hX n z)
    (hypersurfaceDivisorData.residue hP5 hU hX n z) HEq.rfl
  have h2 := h_dR_pullback_commRing_heq (K := GenericField) genericField_commRing_eq
    (sX₁ := sU) (sY₁ := sU) (sX₂ := sU) (sY₂ := sU) HEq.rfl HEq.rfl
    (H_U_Action_comp_sU g) (H_U_Action_comp_sU g) hU hU (Int.ofNat (n + 1))
    z z HEq.rfl
  have h3 := congrArg (hypersurfaceDivisorData.residue hP5 hU hX n) (eq_of_heq h2)
  have hnat := (hypersurfaceSymmetryHom g).residue_natural hP5 hU hX hP5 hU hX n z
  exact (eq_of_heq h1).trans (hnat.trans h3.symm)

/-- Gysin pushforward commutes with the geometric symmetry. -/
lemma gysinPushforward_H_equivariant (n : ℕ) (g : Symmetry.H)
    (z : H_dR sX hX (Int.ofNat n)) :
    H_dR_pullback (sX := sProjSpace GenericField 5) (sY := sProjSpace GenericField 5)
        (H_projAction_comp_sP5 g) hP5 hP5 (Int.ofNat (n + 2))
        (hypersurfaceDivisorData.gysinPushforward hP5 hU hX n z) =
      hypersurfaceDivisorData.gysinPushforward hP5 hU hX n
        (H_dR_pullback (H_X_Action_comp_sX g) hX hX (Int.ofNat n) z) := by
  have h2 := h_dR_pullback_commRing_heq (K := GenericField) genericField_commRing_eq
    (sX₁ := sX) (sY₁ := sX) (sX₂ := sX) (sY₂ := sX) HEq.rfl HEq.rfl
    (H_X_Action_comp_sX g) (H_X_Action_comp_sX g) hX hX (Int.ofNat n)
    z z HEq.rfl
  have h3 := congrArg (hypersurfaceDivisorData.gysinPushforward hP5 hU hX n) (eq_of_heq h2)
  have hnat := SmoothDivisorHom.gysinPushforward_natural
    (sM₁ := sProjSpace GenericField 5) (sM₂ := sProjSpace GenericField 5)
    (hypersurfaceSymmetryHom g) hP5 hU hX hP5 hU hX n z
  exact hnat.trans h3.symm

lemma residueX_H_equivariant (g : Symmetry.H) (z : H_dR sU hU 5) :
    H_X_Rep 4 g (residueX z) = residueX (H_U_Rep 5 g z) := by
  have hr : residueX = hypersurfaceDivisorData.residue hP5 hU hX 4 := by
    unfold residueX
    rfl
  rw [hr, H_X_Rep_eq_pullback, H_U_Rep_eq_pullback]
  exact residue_H_equivariant 4 g z

lemma gysinX_H_equivariant (g : Symmetry.H) (z : H_dR sX hX 8) :
    gysinX (H_X_Rep 8 g z) = H_P5_Rep 10 g (gysinX z) := by
  have hg : gysinX = hypersurfaceDivisorData.gysinPushforward hP5 hU hX 8 := by
    unfold gysinX
    rfl
  rw [hg, H_P5_Rep_eq_pullback, H_X_Rep_eq_pullback]
  exact (gysinPushforward_H_equivariant 8 g z).symm

/-- The hypersurface trace is invariant under every paired-coordinate symmetry. -/
theorem traceX_H_invariant (g : Symmetry.H) (z : H_dR sX hX 8) :
    traceX (H_X_Rep 8 g z) = traceX z := by
  have ht : traceX = traceP5.toLinearMap.comp gysinX := by
    unfold traceX
    rfl
  rw [ht, LinearMap.comp_apply, LinearMap.comp_apply, gysinX_H_equivariant]
  exact traceP5_H_invariant g (gysinX z)

/-- Vanishing of ambient fifth cohomology makes the geometric residue injective. -/
lemma residueX_eq_zero_iff (z : H_dR sU hU 5) : residueX z = 0 ↔ z = 0 := by
  have hr : residueX = hypersurfaceDivisorData.residue hP5 hU hX 4 := by
    unfold residueX
    rfl
  rw [hr, hypersurfaceDivisorData.residue_eq_zero_iff hP5 hU hX 4 z]
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y = 0 := @Subsingleton.elim _ H5_P5_subsingleton y 0
    exact hy.symm.trans (hy0 ▸ map_zero _)
  · intro hz
    exact ⟨0, (map_zero _).trans hz.symm⟩

lemma residueX_injective : Function.Injective residueX := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply (residueX_eq_zero_iff (x - y)).mp
  rw [map_sub, hxy, sub_self]

/-- The middle-degree Gysin map, used to characterize the image of residue. -/
def gysinH4 : H_dR sX hX 4 →ₗ[GenericField] H_dR sP5 hP5 6 :=
  hypersurfaceDivisorData.gysinPushforward hP5 hU hX 4

attribute [local irreducible] gysinH4

lemma gysinH4_eq : gysinH4 = hypersurfaceDivisorData.gysinPushforward hP5 hU hX 4 := by
  unfold gysinH4
  rfl

lemma gysinH4_H_equivariant (g : Symmetry.H) (z : H_dR sX hX 4) :
    gysinH4 (H_X_Rep 4 g z) = H_P5_Rep 6 g (gysinH4 z) := by
  rw [gysinH4_eq, H_P5_Rep_eq_pullback, H_X_Rep_eq_pullback]
  exact (gysinPushforward_H_equivariant 4 g z).symm

lemma gysinH4_eq_zero_of_mem_chi (β : H_dR sX hX 4) (hβ : β ∈ H4XChi) :
    gysinH4 β = 0 := by
  have hc := characterAverage_natural (H_X_Rep 4) (H_P5_Rep 6) gysinH4
    gysinH4_H_equivariant β
  have hfix := characterAverage_eq_self_of_character (H_X_Rep 4) β
    ((mem_H4XChi_iff β).mp hβ)
  rw [hfix, H6_P5_chi_eq_zero] at hc
  exact hc

/-- Every hypersurface character class has a geometric residue preimage. -/
lemma residueX_surj_chi (β : H_dR sX hX 4) (hβ : β ∈ H4XChi) :
    ∃ z : H_dR sU hU 5, residueX z = β := by
  have hz := gysinH4_eq_zero_of_mem_chi β hβ
  rw [gysinH4_eq] at hz
  obtain ⟨z, hz⟩ :=
    (hypersurfaceDivisorData.gysinPushforward_eq_zero_iff hP5 hU hX 4 β).mp hz
  refine ⟨z, ?_⟩
  have hr : residueX = hypersurfaceDivisorData.residue hP5 hU hX 4 := by
    unfold residueX
    rfl
  exact (LinearMap.congr_fun hr z).trans hz

/-- Character sector of the actual complement cohomology. -/
def H5UChi : Submodule GenericField (H_dR sU hU 5) :=
  LinearMap.range (Symmetry.characterAverage (H_U_Rep 5))

lemma residueX_mem_chi (z : H_dR sU hU 5) (hz : z ∈ H5UChi) :
    residueX z ∈ H4XChi := by
  have hzchar := (mem_characterAverage_range_iff (H_U_Rep 5) z).mp hz
  apply (mem_H4XChi_iff _).mpr
  intro g
  rw [residueX_H_equivariant, hzchar, map_smul]

lemma residueX_preimage_mem_chi (z : H_dR sU hU 5) (hz : residueX z ∈ H4XChi) :
    z ∈ H5UChi := by
  apply (mem_characterAverage_range_iff (H_U_Rep 5) z).mpr
  intro g
  apply residueX_injective
  rw [map_smul, ← residueX_H_equivariant]
  exact (mem_H4XChi_iff _).mp hz g

/-- The character-sector residue map between the actual geometric cohomology groups. -/
def geometricResidueChiMap : H5UChi →ₗ[GenericField] H4XChi where
  toFun z := ⟨residueX z.val, residueX_mem_chi z.val z.property⟩
  map_add' x y := Subtype.ext (map_add residueX x.val y.val)
  map_smul' c z := Subtype.ext (map_smul residueX c z.val)

lemma geometricResidueChiMap_bijective : Function.Bijective geometricResidueChiMap := by
  constructor
  · intro x y hxy
    exact Subtype.ext (residueX_injective (congrArg Subtype.val hxy))
  · intro β
    obtain ⟨z, hz⟩ := residueX_surj_chi β.val β.property
    have hzchi : residueX z ∈ H4XChi := hz.symm ▸ β.property
    exact ⟨⟨z, residueX_preimage_mem_chi z hzchi⟩, Subtype.ext hz⟩

/-- Geometric residue identifies the two geometric character sectors. -/
def geometricResidueChiEquiv : H5UChi ≃ₗ[GenericField] H4XChi :=
  LinearEquiv.ofBijective geometricResidueChiMap geometricResidueChiMap_bijective

/-- A supported nonzero hypersurface character class lifts to a nonzero complement
character class whose restriction comes from the ambient support-divisor complement. -/
theorem supported_class_geometric_lift (β : H_dR sX hX 4) (hβ : β ≠ 0)
    (hchi : β ∈ H4XChi)
    (hsupp : H_dR_pullback jXOpen_comp_sX hXOpen hX 4 β = 0) :
    ∃ z : H_dR sU hU 5, z ∈ H5UChi ∧ z ≠ 0 ∧ residueX z = β ∧
      ∃ y : H_dR sP5Open hP5Open (Int.ofNat (4 + 1)),
        H_dR_pullback jUOpenAmbient_comp_sP5Open hUOpen hP5Open
            (Int.ofNat (4 + 1)) y =
          H_dR_pullback jUOpen_comp_sU hUOpen hU (Int.ofNat (4 + 1)) z := by
  obtain ⟨z, hz⟩ := residueX_surj_chi β hchi
  refine ⟨z, residueX_preimage_mem_chi z (hz.symm ▸ hchi), ?_, hz, ?_⟩
  · intro hzero
    exact hβ (hz.symm.trans (hzero ▸ map_zero residueX))
  · have hr : residueX = hypersurfaceDivisorData.residue hP5 hU hX 4 := by
      unfold residueX
      rfl
    have hres : hypersurfaceDivisorData.residue hP5 hU hX 4 z = β :=
      (LinearMap.congr_fun hr z).symm.trans hz
    have hs := (congrArg (H_dR_pullback jXOpen_comp_sX hXOpen hX 4) hres).trans hsupp
    exact (residueOpen_exact_at_complement 4 _).mp
      ((QcrHypersurfaceBridge.residueX_restrict z).symm.trans hs)

lemma awayValAlg_injective (H : GenericSpatialPoly) : Function.Injective (awayValAlg H) := by
  intro x y h
  exact HomogeneousLocalization.val_injective (Submonoid.powers H) h

lemma homogeneous_aeval_scale {A : Type} [CommRing A] [Algebra GenericField A]
    {P : GenericSpatialPoly} {n : ℕ} (hP : P.IsHomogeneous n)
    (x : Fin 6 → A) (c : A) :
    MvPolynomial.aeval (fun j ↦ c * x j) P = c ^ n * MvPolynomial.aeval x P := by
  change MvPolynomial.eval₂ (algebraMap GenericField A) (fun j ↦ c * x j) P =
    c ^ n * MvPolynomial.eval₂ (algebraMap GenericField A) x P
  rw [MvPolynomial.eval₂_eq_eval_map, MvPolynomial.eval₂_eq_eval_map]
  exact (hP.map (algebraMap GenericField A)).eval_smul c x

lemma laurentAlgHom_ext {B C : Type} [CommRing B] [CommRing C]
    [Algebra GenericField B] [Algebra GenericField C]
    {f g : LaurentPolynomial B →ₐ[GenericField] C}
    (hC : ∀ a : B, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial B))
  apply Polynomial.ringHom_ext
  · intro a
    change f (algebraMap (Polynomial B) (LaurentPolynomial B) (Polynomial.C a)) =
      g (algebraMap (Polynomial B) (LaurentPolynomial B) (Polynomial.C a))
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    exact hC a
  · change f (algebraMap (Polynomial B) (LaurentPolynomial B) Polynomial.X) =
      g (algebraMap (Polynomial B) (LaurentPolynomial B) Polynomial.X)
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    exact hT

private def laurentEvalAlgHom {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (u : Cˣ) : LaurentPolynomial B →ₐ[K] C where
  toRingHom := LaurentPolynomial.eval₂ f.toRingHom u
  commutes' c := by
    rw [LaurentPolynomial.algebraMap_apply]
    change LaurentPolynomial.eval₂ f.toRingHom u (LaurentPolynomial.C (algebraMap K B c)) = _
    rw [LaurentPolynomial.eval₂_C]
    exact f.commutes c

section LaurentForms

variable (B : Type) [CommRing B] [Algebra GenericField B]

/-- Evaluation at the unit Laurent coordinate. -/
def laurentEvalOne : LaurentPolynomial B →ₐ[GenericField] B :=
  laurentEvalAlgHom (AlgHom.id GenericField B) 1

lemma laurentEvalOne_C (a : B) : laurentEvalOne B (LaurentPolynomial.C a) = a :=
  LaurentPolynomial.eval₂_C _ _ _

lemma laurentEvalOne_coeff : (laurentEvalOne B).comp
    (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) = AlgHom.id GenericField B := by
  apply AlgHom.ext
  intro a
  exact laurentEvalOne_C B a

private lemma deRhamMap_injective_of_comp {K A B C : Type} [CommRing K]
    [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (h : A →ₐ[K] C) (he : g.comp f = h) (p : ℕ)
    (hinj : Function.Injective (deRhamMap h p)) :
    Function.Injective (deRhamMap f p) :=
  Function.Injective.of_comp (f := deRhamMap g p) <| by
    intro ω η hω
    exact hinj ((congrArg (fun φ ↦ deRhamMap φ p ω) he).symm.trans
      ((deRhamMap_comp_apply g f p ω).trans
        (hω.trans ((deRhamMap_comp_apply g f p η).symm.trans
          (congrArg (fun φ ↦ deRhamMap φ p η) he)))))

private lemma deRhamMap_comp_square_apply {K A B C D : Type} [CommRing K]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f : A →ₐ[K] B) (g : B →ₐ[K] D) (u : A →ₐ[K] C) (v : C →ₐ[K] D)
    (h : g.comp f = v.comp u) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap g p (deRhamMap f p ω) = deRhamMap v p (deRhamMap u p ω) :=
  (deRhamMap_comp_apply g f p ω).symm.trans
    ((congrArg (fun φ ↦ deRhamMap φ p ω) h).trans (deRhamMap_comp_apply v u p ω))

private lemma module_injective_of_local_injective {R ι : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [Module R M]
    (t : ι → R) (hspan : Ideal.span (Set.range t) = ⊤)
    (Mloc : Set.range t → Type) [∀ r, AddCommGroup (Mloc r)] [∀ r, Module R (Mloc r)]
    (floc : ∀ r : Set.range t, M →ₗ[R] Mloc r)
    [∀ r : Set.range t, IsLocalizedModule.Away r.val (floc r)]
    (φ : M → N)
    (Nloc : ι → Type) (g : ∀ i, Mloc ⟨t i, ⟨i, rfl⟩⟩ → Nloc i) (hc : ∀ i, N → Nloc i)
    (hsq : ∀ i x, g i (floc ⟨t i, ⟨i, rfl⟩⟩ x) = hc i (φ x))
    (hloc : ∀ i, Function.Injective (g i)) :
    Function.Injective φ := by
  intro ω η h
  apply Module.eq_of_isLocalized_span (Set.range t) hspan Mloc floc ω η
  rintro ⟨r, i, rfl⟩
  exact hloc i ((hsq i ω).trans ((congrArg (hc i) h).trans (hsq i η).symm))

/-- Constant-coefficient differential forms inject into Laurent differential forms. -/
lemma laurentDeRhamMap_injective (p : ℕ) :
    Function.Injective (deRhamMap
      (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) p) :=
  deRhamMap_injective_of_comp _ (laurentEvalOne B) (AlgHom.id GenericField B)
    (laurentEvalOne_coeff B) p
    (by rw [deRhamMap_id]; exact Function.injective_id)

end LaurentForms

section HomogeneousPartition

variable (H : GenericSpatialPoly) {d : ℕ} (hH : H.IsHomogeneous (d + 1))

lemma homogeneousFraction_spec (n : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (n • (d + 1))) :
    awayValAlg H (ProjSecAway.mk (projZeroEquiv GenericField 5) hH n P hP) *
        algebraMap GenericSpatialPoly (Localization.Away H) (H ^ n) =
      algebraMap GenericSpatialPoly (Localization.Away H) P := by
  change Localization.mk P ⟨H ^ n, _⟩ * _ = _
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

include hH in
/-- Homogeneous numerator for a normalized coordinate in an Euler chart. -/
lemma eulerChartNumerator_homogeneous (i j : Fin 6) :
    (MvPolynomial.X j * MvPolynomial.pderiv i H).IsHomogeneous (d + 1) := by
  have hp := (MvPolynomial.isHomogeneous_X GenericField j).mul (hH.pderiv (i := i))
  simpa only [Nat.add_sub_cancel, Nat.add_comm 1 d] using hp

/-- Degree-zero matrix whose diagonal gives the Euler partition of unity. -/
def eulerChartEntry (i j : Fin 6) :
    ProjSecAway (projZeroEquiv GenericField 5) H :=
  algebraMap GenericField _ ((d + 1 : GenericField)⁻¹) *
    ProjSecAway.mk (projZeroEquiv GenericField 5) hH 1
      (MvPolynomial.X j * MvPolynomial.pderiv i H)
      (by
        change (MvPolynomial.X j * MvPolynomial.pderiv i H).IsHomogeneous (1 • (d + 1))
        simpa only [one_smul] using eulerChartNumerator_homogeneous H hH i j)

lemma eulerChartEntry_spec (i j : Fin 6) :
    awayValAlg H (eulerChartEntry H hH i j) *
        algebraMap GenericSpatialPoly (Localization.Away H) H =
      algebraMap GenericField (Localization.Away H) ((d + 1 : GenericField)⁻¹) *
        algebraMap GenericSpatialPoly (Localization.Away H)
          (MvPolynomial.X j * MvPolynomial.pderiv i H) := by
  rw [eulerChartEntry, map_mul, AlgHom.commutes, mul_assoc]
  congr 1
  change Localization.mk (MvPolynomial.X j * MvPolynomial.pderiv i H)
      ⟨H ^ 1, _⟩ * algebraMap GenericSpatialPoly (Localization.Away H) H = _
  rw [Localization.mk_eq_mk']
  simpa only [pow_one] using IsLocalization.mk'_spec (Localization.Away H)
    (MvPolynomial.X j * MvPolynomial.pderiv i H)
    (⟨H ^ 1, Submonoid.pow_mem _ (Submonoid.mem_powers H) 1⟩ : Submonoid.powers H)

lemma eulerChartEntry_sum : ∑ i : Fin 6, eulerChartEntry H hH i i = 1 := by
  apply awayValAlg_injective H
  apply (IsLocalization.Away.algebraMap_isUnit H).mul_left_inj.mp
  rw [map_sum, Finset.sum_mul]
  simp_rw [eulerChartEntry_spec]
  rw [← Finset.mul_sum, ← map_sum, Euler.polynomial_euler hH, map_nsmul,
    nsmul_eq_mul, ← mul_assoc]
  have hd : (d + 1 : GenericField) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hi := congrArg (algebraMap GenericField (Localization.Away H)) (inv_mul_cancel₀ hd)
  simp only [map_mul, map_add, map_natCast, map_one] at hi
  simpa only [map_one, one_mul, Nat.cast_add, Nat.cast_one] using
    congrArg (fun z : Localization.Away H ↦
      z * algebraMap GenericSpatialPoly (Localization.Away H) H) hi

lemma eulerChartEntry_span :
    Ideal.span (Set.range (fun i : Fin 6 ↦ eulerChartEntry H hH i i)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← eulerChartEntry_sum H hH]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.subset_span ⟨i, rfl⟩

lemma eulerChartEntry_val (i j : Fin 6) :
    awayValAlg H (eulerChartEntry H hH i j) =
      algebraMap GenericField (Localization.Away H) ((d + 1 : GenericField)⁻¹) *
        algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.X j) *
        algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.pderiv i H) *
        IsLocalization.Away.invSelf (S := Localization.Away H) H := by
  apply (IsLocalization.Away.algebraMap_isUnit H).mul_left_inj.mp
  rw [eulerChartEntry_spec]
  have hi : IsLocalization.Away.invSelf (S := Localization.Away H) H *
      algebraMap GenericSpatialPoly (Localization.Away H) H = 1 := by
    rw [mul_comm, IsLocalization.Away.mul_invSelf]
  simp only [map_mul, mul_assoc, hi, mul_one]

private lemma ring_mul4_swap {R : Type} [CommRing R] (a b c d e : R) :
    (a * b * c * d) * e = (a * e * c * d) * b := by
  rw [mul_right_comm _ d e, mul_right_comm _ c e, mul_right_comm a b e,
    mul_right_comm _ b c, mul_right_comm _ b d]

private lemma ring_mul4_factor {R : Type} [CommRing R] (a b c d : R) :
    a * b * c * d = b * (a * c * d) := by
  rw [mul_comm a b, mul_assoc b, mul_assoc b]

private lemma ring_laurent_pow_cancel {R : Type} [CommRing R] (p hinv h t : R) (n : ℕ)
    (hh : hinv * h = 1) :
    (p * hinv ^ n) * (h * t) ^ n = p * t ^ n := by
  rw [mul_pow, ← mul_assoc, mul_assoc p, ← mul_pow, hh, one_pow, mul_one]

private lemma ring_ratio_alg {K R A S B : Type} [CommRing K]
    [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra K R] [Algebra K A] [Algebra K S] [Algebra K B]
    [Algebra R S] [Algebra A B]
    (v : R →ₐ[K] A) (g : S →ₐ[K] B)
    (hcomm : ∀ r, g (algebraMap R S r) = algebraMap A B (v r))
    (ej ei : R) (inv : S) (xi xj : B)
    (hcross : algebraMap A B (v ej) * xi = algebraMap A B (v ei) * xj)
    (hmul : algebraMap R S ei * inv = 1) :
    g (algebraMap R S ej * inv) * xi = xj := by
  have hi : g inv * algebraMap A B (v ei) = 1 := by
    rw [← hcomm ei, ← map_mul, mul_comm, hmul, map_one]
  rw [map_mul, hcomm ej, mul_right_comm, hcross, mul_right_comm, mul_comm _ (g inv), hi, one_mul]

private lemma ring_inv_of_eval_alg {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (hf : Function.Injective f) (a b : R) (h x : S) (m : ℕ)
    (hx : IsUnit x) (hb : f b * x ^ m = h) (ha : f a * h = x ^ m) : a * b = 1 := by
  apply hf
  rw [map_mul, map_one]
  apply (hx.pow m).mul_left_inj.mp
  rw [mul_assoc, hb, ha, one_mul]

private lemma ring_norm_frac_alg {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (hf : Function.Injective f) (p hi q : R) (h x : S) (n d1 : ℕ)
    (hu : IsUnit h) (hspec : f hi * h = x ^ d1) (hfrac : f q * h ^ n = f p * x ^ (d1 * n)) :
    p * hi ^ n = q := by
  apply hf
  apply (hu.pow n).mul_left_inj.mp
  rw [hfrac, map_mul, map_pow, mul_assoc, ← mul_pow, hspec, ← pow_mul]

lemma eulerChartEntry_cross (i j : Fin 6) :
    awayValAlg H (eulerChartEntry H hH i j) *
        algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.X i) =
      awayValAlg H (eulerChartEntry H hH i i) *
        algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.X j) := by
  rw [eulerChartEntry_val, eulerChartEntry_val]
  exact ring_mul4_swap _ _ _ _ _

/-- The cone localized at an Euler partition entry. -/
abbrev EulerChartCone (i : Fin 6) :=
  Localization.Away (awayValAlg H (eulerChartEntry H hH i i))

/-- The corresponding principal open in the homogeneous degree-zero ring. -/
abbrev EulerChartBase (i : Fin 6) := Localization.Away (eulerChartEntry H hH i i)

/-- Inclusion of a localized degree-zero ring into its cone chart. -/
def eulerChartBaseToCone (i : Fin 6) :
    EulerChartBase H hH i →ₐ[GenericField] EulerChartCone H hH i :=
  IsLocalization.Away.mapₐ (EulerChartBase H hH i) (EulerChartCone H hH i)
    (awayValAlg H) (eulerChartEntry H hH i i)

lemma eulerChartBaseToCone_injective (i : Fin 6) :
    Function.Injective (eulerChartBaseToCone H hH i) :=
  IsLocalization.Away.mapₐ_injective_of_injective _ (awayValAlg_injective H)

lemma eulerChartBaseToCone_algebraMap (i : Fin 6)
    (a : ProjSecAway (projZeroEquiv GenericField 5) H) :
    eulerChartBaseToCone H hH i (algebraMap _ (EulerChartBase H hH i) a) =
      algebraMap (Localization.Away H) (EulerChartCone H hH i) (awayValAlg H a) := by
  simp only [eulerChartBaseToCone, IsLocalization.Away.mapₐ_apply,
    IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

/-- A cone coordinate on a partition chart. -/
def eulerChartCoordinate (i j : Fin 6) : EulerChartCone H hH i :=
  algebraMap (Localization.Away H) _
    (algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.X j))

lemma eulerChartCoordinate_isUnit (i : Fin 6) :
    IsUnit (eulerChartCoordinate H hH i i) := by
  have hd : algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.X i) ∣
      awayValAlg H (eulerChartEntry H hH i i) := by
    refine ⟨algebraMap GenericField (Localization.Away H) ((d + 1 : GenericField)⁻¹) *
      algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.pderiv i H) *
      IsLocalization.Away.invSelf (S := Localization.Away H) H, ?_⟩
    rw [eulerChartEntry_val]
    exact ring_mul4_factor _ _ _ _
  exact isUnit_of_dvd_unit
    (map_dvd (algebraMap (Localization.Away H) (EulerChartCone H hH i)) hd)
    (IsLocalization.Away.algebraMap_isUnit _)

/-- The ratio of two cone coordinates belongs to the localized degree-zero ring. -/
def eulerChartRatio (i j : Fin 6) : EulerChartBase H hH i :=
  algebraMap _ (EulerChartBase H hH i) (eulerChartEntry H hH i j) *
    IsLocalization.Away.invSelf (S := EulerChartBase H hH i) (eulerChartEntry H hH i i)

lemma eulerChartRatio_self (i : Fin 6) : eulerChartRatio H hH i i = 1 :=
  IsLocalization.Away.mul_invSelf _

lemma eulerChartRatio_coordinate (i j : Fin 6) :
    eulerChartBaseToCone H hH i (eulerChartRatio H hH i j) *
        eulerChartCoordinate H hH i i = eulerChartCoordinate H hH i j := by
  have hc := congrArg (algebraMap (Localization.Away H) (EulerChartCone H hH i))
    (eulerChartEntry_cross H hH i j)
  rw [map_mul, map_mul] at hc
  exact ring_ratio_alg (awayValAlg H) (eulerChartBaseToCone H hH i)
    (eulerChartBaseToCone_algebraMap H hH i)
    (eulerChartEntry H hH i j) (eulerChartEntry H hH i i)
    (IsLocalization.Away.invSelf (S := EulerChartBase H hH i) (eulerChartEntry H hH i i))
    (eulerChartCoordinate H hH i i) (eulerChartCoordinate H hH i j)
    hc (IsLocalization.Away.mul_invSelf _)

lemma eulerChartCoordinate_aeval (i : Fin 6) (P : GenericSpatialPoly) :
    MvPolynomial.aeval (eulerChartCoordinate H hH i) P =
      algebraMap (Localization.Away H) (EulerChartCone H hH i)
        (algebraMap GenericSpatialPoly (Localization.Away H) P) := by
  have he : MvPolynomial.aeval (eulerChartCoordinate H hH i) =
      (IsScalarTower.toAlgHom GenericField (Localization.Away H)
        (EulerChartCone H hH i)).comp
          (IsScalarTower.toAlgHom GenericField GenericSpatialPoly (Localization.Away H)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    rfl
  exact AlgHom.congr_fun he P

lemma eulerChartNormalized_eval (i : Fin 6) {P : GenericSpatialPoly} {n : ℕ}
    (hP : P.IsHomogeneous n) :
    eulerChartBaseToCone H hH i (MvPolynomial.aeval (eulerChartRatio H hH i) P) *
        eulerChartCoordinate H hH i i ^ n =
      algebraMap (Localization.Away H) (EulerChartCone H hH i)
        (algebraMap GenericSpatialPoly (Localization.Away H) P) := by
  have hx : (fun j ↦ eulerChartCoordinate H hH i i *
      eulerChartBaseToCone H hH i (eulerChartRatio H hH i j)) =
        eulerChartCoordinate H hH i := by
    funext j
    exact (mul_comm _ _).trans (eulerChartRatio_coordinate H hH i j)
  rw [MvPolynomial.comp_aeval_apply, mul_comm, ← homogeneous_aeval_scale hP,
    hx, eulerChartCoordinate_aeval]

/-- The normalized inverse equation on the degree-zero chart. -/
def eulerChartHInverse (i : Fin 6) : EulerChartBase H hH i :=
  algebraMap _ (EulerChartBase H hH i)
    (ProjSecAway.mk (projZeroEquiv GenericField 5) hH 1
      (MvPolynomial.X i ^ (d + 1)) (by
        change (MvPolynomial.X i ^ (d + 1)).IsHomogeneous (1 • (d + 1))
        simpa only [one_smul, one_mul] using
          (MvPolynomial.isHomogeneous_X GenericField i).pow (d + 1)))

lemma eulerChartHInverse_spec (i : Fin 6) :
    eulerChartBaseToCone H hH i (eulerChartHInverse H hH i) *
        algebraMap (Localization.Away H) (EulerChartCone H hH i)
          (algebraMap GenericSpatialPoly (Localization.Away H) H) =
      eulerChartCoordinate H hH i i ^ (d + 1) := by
  rw [eulerChartHInverse, eulerChartBaseToCone_algebraMap, ← map_mul]
  have hs := homogeneousFraction_spec H hH 1 (MvPolynomial.X i ^ (d + 1))
    (show (MvPolynomial.X i ^ (d + 1)).IsHomogeneous (1 • (d + 1)) by
      simpa only [one_smul, one_mul] using
        (MvPolynomial.isHomogeneous_X GenericField i).pow (d + 1))
  rw [pow_one] at hs
  rw [hs, map_pow, map_pow]
  rfl

lemma eulerChartHInverse_normalized (i : Fin 6) :
    eulerChartHInverse H hH i * MvPolynomial.aeval (eulerChartRatio H hH i) H = 1 :=
  ring_inv_of_eval_alg (eulerChartBaseToCone H hH i)
    (eulerChartBaseToCone_injective H hH i)
    (eulerChartHInverse H hH i) (MvPolynomial.aeval (eulerChartRatio H hH i) H)
    (algebraMap (Localization.Away H) (EulerChartCone H hH i)
      (algebraMap GenericSpatialPoly (Localization.Away H) H))
    (eulerChartCoordinate H hH i i) (d + 1)
    (eulerChartCoordinate_isUnit H hH i)
    (eulerChartNormalized_eval H hH i hH)
    (eulerChartHInverse_spec H hH i)

lemma eulerChartNormalized_isUnit (i : Fin 6) :
    IsUnit (MvPolynomial.aeval (eulerChartRatio H hH i) H) :=
  isUnit_iff_exists_inv'.mpr ⟨_, eulerChartHInverse_normalized H hH i⟩

lemma eulerChartNormalized_fraction (i : Fin 6) (n : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (n • (d + 1))) :
    MvPolynomial.aeval (eulerChartRatio H hH i) P * eulerChartHInverse H hH i ^ n =
      algebraMap _ (EulerChartBase H hH i)
        (ProjSecAway.mk (projZeroEquiv GenericField 5) hH n P hP) := by
  have hs := congrArg (algebraMap (Localization.Away H) (EulerChartCone H hH i))
    (homogeneousFraction_spec H hH n P hP)
  rw [map_mul, map_pow, map_pow] at hs
  have hp : P.IsHomogeneous ((d + 1) * n) := by
    simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using hP
  exact ring_norm_frac_alg (eulerChartBaseToCone H hH i)
    (eulerChartBaseToCone_injective H hH i)
    (MvPolynomial.aeval (eulerChartRatio H hH i) P) (eulerChartHInverse H hH i) _
    (algebraMap (Localization.Away H) (EulerChartCone H hH i)
      (algebraMap GenericSpatialPoly (Localization.Away H) H))
    (eulerChartCoordinate H hH i i) n (d + 1)
    ((IsLocalization.Away.algebraMap_isUnit H).map _)
    (eulerChartHInverse_spec H hH i)
    ((congrArg (· * _) (eulerChartBaseToCone_algebraMap H hH i _)).trans
      (hs.trans (eulerChartNormalized_eval H hH i hp).symm))

/-- The Laurent polynomial evaluation associated with the invertible chart coordinate. -/
def eulerChartLaurentToCone (i : Fin 6) :
    LaurentPolynomial (EulerChartBase H hH i) →ₐ[GenericField] EulerChartCone H hH i :=
  laurentEvalAlgHom (eulerChartBaseToCone H hH i) (eulerChartCoordinate_isUnit H hH i).unit

lemma eulerChartLaurentToCone_C (i : Fin 6) (a : EulerChartBase H hH i) :
    eulerChartLaurentToCone H hH i (LaurentPolynomial.C a) =
      eulerChartBaseToCone H hH i a := LaurentPolynomial.eval₂_C _ _ _

lemma eulerChartLaurentToCone_T (i : Fin 6) :
    eulerChartLaurentToCone H hH i (LaurentPolynomial.T 1) =
      eulerChartCoordinate H hH i i := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]

/-- Homogeneous rescaling of the polynomial coordinates on a Laurent chart. -/
def eulerChartPolynomialToLaurent (i : Fin 6) :
    GenericSpatialPoly →ₐ[GenericField] LaurentPolynomial (EulerChartBase H hH i) :=
  MvPolynomial.aeval (fun j ↦ LaurentPolynomial.T 1 *
    algebraMap (EulerChartBase H hH i) (LaurentPolynomial (EulerChartBase H hH i))
      (eulerChartRatio H hH i j))

lemma eulerChartPolynomialToLaurent_homogeneous (i : Fin 6)
    {P : GenericSpatialPoly} {n : ℕ} (hP : P.IsHomogeneous n) :
    eulerChartPolynomialToLaurent H hH i P =
      LaurentPolynomial.C (MvPolynomial.aeval (eulerChartRatio H hH i) P) *
        LaurentPolynomial.T (n : ℤ) := by
  rw [eulerChartPolynomialToLaurent, homogeneous_aeval_scale hP]
  have hn := MvPolynomial.comp_aeval_apply (eulerChartRatio H hH i)
    (IsScalarTower.toAlgHom GenericField (EulerChartBase H hH i)
      (LaurentPolynomial (EulerChartBase H hH i))) P
  change algebraMap (EulerChartBase H hH i) (LaurentPolynomial (EulerChartBase H hH i))
      (MvPolynomial.aeval (eulerChartRatio H hH i) P) =
    MvPolynomial.aeval (fun j ↦ algebraMap (EulerChartBase H hH i)
      (LaurentPolynomial (EulerChartBase H hH i)) (eulerChartRatio H hH i j)) P at hn
  rw [← hn]
  change LaurentPolynomial.T 1 ^ n * LaurentPolynomial.C _ = _
  rw [LaurentPolynomial.T_pow, mul_one, mul_comm]

lemma eulerChartPolynomialToLaurent_equation_isUnit (i : Fin 6) :
    IsUnit (eulerChartPolynomialToLaurent H hH i H) := by
  rw [eulerChartPolynomialToLaurent_homogeneous H hH i hH]
  exact ((eulerChartNormalized_isUnit H hH i).map LaurentPolynomial.C).mul
    (LaurentPolynomial.isUnit_T _)

/-- The cone localization maps to its Laurent presentation. -/
def eulerChartConeBaseToLaurent (i : Fin 6) :
    Localization.Away H →ₐ[GenericField] LaurentPolynomial (EulerChartBase H hH i) :=
  IsLocalization.Away.liftAlgHom H (f := eulerChartPolynomialToLaurent H hH i)
    (eulerChartPolynomialToLaurent_equation_isUnit H hH i)

lemma eulerChartConeBaseToLaurent_polynomial (i : Fin 6) (P : GenericSpatialPoly) :
    eulerChartConeBaseToLaurent H hH i
        (algebraMap GenericSpatialPoly (Localization.Away H) P) =
      eulerChartPolynomialToLaurent H hH i P :=
  IsLocalization.Away.lift_eq H (eulerChartPolynomialToLaurent_equation_isUnit H hH i) P

lemma eulerChartPolynomialToLaurent_fraction (i : Fin 6) (n : ℕ)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous (n • (d + 1))) :
    LaurentPolynomial.C (algebraMap _ (EulerChartBase H hH i)
        (ProjSecAway.mk (projZeroEquiv GenericField 5) hH n P hP)) *
      eulerChartPolynomialToLaurent H hH i H ^ n =
        eulerChartPolynomialToLaurent H hH i P := by
  rw [← eulerChartNormalized_fraction H hH i n P hP,
    eulerChartPolynomialToLaurent_homogeneous H hH i hH,
    eulerChartPolynomialToLaurent_homogeneous H hH i hP, map_mul, map_pow]
  have hh : LaurentPolynomial.C (eulerChartHInverse H hH i) *
      LaurentPolynomial.C (MvPolynomial.aeval (eulerChartRatio H hH i) H) = 1 := by
    rw [← map_mul, eulerChartHInverse_normalized, map_one]
  rw [ring_laurent_pow_cancel _ _ _ _ n hh, LaurentPolynomial.T_pow]
  congr 1

lemma eulerChartConeBaseToLaurent_fraction (i : Fin 6) (n : ℕ)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous (n • (d + 1))) :
    eulerChartConeBaseToLaurent H hH i
        (awayValAlg H (ProjSecAway.mk (projZeroEquiv GenericField 5) hH n P hP)) =
      LaurentPolynomial.C (algebraMap _ (EulerChartBase H hH i)
        (ProjSecAway.mk (projZeroEquiv GenericField 5) hH n P hP)) := by
  apply ((eulerChartPolynomialToLaurent_equation_isUnit H hH i).pow n).mul_left_inj.mp
  rw [eulerChartPolynomialToLaurent_fraction H hH i n P hP]
  have hs := congrArg (eulerChartConeBaseToLaurent H hH i)
    (homogeneousFraction_spec H hH n P hP)
  simpa only [map_mul, map_pow, eulerChartConeBaseToLaurent_polynomial] using hs

lemma eulerChartConeBaseToLaurent_degreeZero (i : Fin 6)
    (a : ProjSecAway (projZeroEquiv GenericField 5) H) :
    eulerChartConeBaseToLaurent H hH i (awayValAlg H a) =
      LaurentPolynomial.C (algebraMap _ (EulerChartBase H hH i) a) := by
  obtain ⟨n, P, hP, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (ProjGrad GenericField 5) hH a
  exact eulerChartConeBaseToLaurent_fraction H hH i n P hP

lemma eulerChartConeBaseToLaurent_entry_isUnit (i : Fin 6) :
    IsUnit (eulerChartConeBaseToLaurent H hH i
      (awayValAlg H (eulerChartEntry H hH i i))) := by
  rw [eulerChartConeBaseToLaurent_degreeZero]
  exact (IsLocalization.Away.algebraMap_isUnit (eulerChartEntry H hH i i)).map
    LaurentPolynomial.C

/-- The inverse Laurent-coordinate homomorphism on the localized cone. -/
def eulerChartConeToLaurent (i : Fin 6) :
    EulerChartCone H hH i →ₐ[GenericField] LaurentPolynomial (EulerChartBase H hH i) :=
  IsLocalization.Away.liftAlgHom (awayValAlg H (eulerChartEntry H hH i i))
    (f := eulerChartConeBaseToLaurent H hH i)
    (eulerChartConeBaseToLaurent_entry_isUnit H hH i)

lemma eulerChartConeToLaurent_algebraMap (i : Fin 6) (a : Localization.Away H) :
    eulerChartConeToLaurent H hH i
        (algebraMap (Localization.Away H) (EulerChartCone H hH i) a) =
      eulerChartConeBaseToLaurent H hH i a :=
  IsLocalization.Away.lift_eq _ (eulerChartConeBaseToLaurent_entry_isUnit H hH i) a

lemma eulerChartConeToLaurent_coordinate (i j : Fin 6) :
    eulerChartConeToLaurent H hH i (eulerChartCoordinate H hH i j) =
      LaurentPolynomial.T 1 * LaurentPolynomial.C (eulerChartRatio H hH i j) := by
  rw [eulerChartCoordinate, eulerChartConeToLaurent_algebraMap,
    eulerChartConeBaseToLaurent_polynomial, eulerChartPolynomialToLaurent,
    MvPolynomial.aeval_X]
  rfl

lemma eulerChartConeToLaurent_base (i : Fin 6) (a : EulerChartBase H hH i) :
    eulerChartConeToLaurent H hH i (eulerChartBaseToCone H hH i a) =
      LaurentPolynomial.C a := by
  have he : (eulerChartConeToLaurent H hH i).comp (eulerChartBaseToCone H hH i) =
      IsScalarTower.toAlgHom GenericField (EulerChartBase H hH i)
        (LaurentPolynomial (EulerChartBase H hH i)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (eulerChartEntry H hH i i))
    apply AlgHom.ext
    intro b
    change eulerChartConeToLaurent H hH i
        (eulerChartBaseToCone H hH i (algebraMap _ (EulerChartBase H hH i) b)) = _
    rw [eulerChartBaseToCone_algebraMap, eulerChartConeToLaurent_algebraMap,
      eulerChartConeBaseToLaurent_degreeZero]
    rfl
  exact AlgHom.congr_fun he a

lemma eulerChartLaurentToCone_polynomial (i : Fin 6) (P : GenericSpatialPoly) :
    eulerChartLaurentToCone H hH i (eulerChartPolynomialToLaurent H hH i P) =
      algebraMap (Localization.Away H) (EulerChartCone H hH i)
        (algebraMap GenericSpatialPoly (Localization.Away H) P) := by
  have he : (eulerChartLaurentToCone H hH i).comp (eulerChartPolynomialToLaurent H hH i) =
      (IsScalarTower.toAlgHom GenericField (Localization.Away H)
        (EulerChartCone H hH i)).comp
          (IsScalarTower.toAlgHom GenericField GenericSpatialPoly (Localization.Away H)) := by
    apply MvPolynomial.algHom_ext
    intro j
    change eulerChartLaurentToCone H hH i
      (eulerChartPolynomialToLaurent H hH i (MvPolynomial.X j)) =
        eulerChartCoordinate H hH i j
    rw [eulerChartPolynomialToLaurent, MvPolynomial.aeval_X, map_mul,
      eulerChartLaurentToCone_T]
    change eulerChartCoordinate H hH i i *
      eulerChartLaurentToCone H hH i (LaurentPolynomial.C (eulerChartRatio H hH i j)) = _
    rw [eulerChartLaurentToCone_C, mul_comm, eulerChartRatio_coordinate]
  exact AlgHom.congr_fun he P

lemma eulerChartLaurentToCone_coneBase (i : Fin 6) (a : Localization.Away H) :
    eulerChartLaurentToCone H hH i (eulerChartConeBaseToLaurent H hH i a) =
      algebraMap (Localization.Away H) (EulerChartCone H hH i) a := by
  have he : (eulerChartLaurentToCone H hH i).comp (eulerChartConeBaseToLaurent H hH i) =
      IsScalarTower.toAlgHom GenericField (Localization.Away H) (EulerChartCone H hH i) := by
    apply IsLocalization.algHom_ext (Submonoid.powers H)
    apply AlgHom.ext
    intro P
    change eulerChartLaurentToCone H hH i (eulerChartConeBaseToLaurent H hH i
      (algebraMap GenericSpatialPoly (Localization.Away H) P)) = _
    rw [eulerChartConeBaseToLaurent_polynomial, eulerChartLaurentToCone_polynomial]
    rfl
  exact AlgHom.congr_fun he a

lemma eulerChartLaurent_left_inv (i : Fin 6) (a : EulerChartCone H hH i) :
    eulerChartLaurentToCone H hH i (eulerChartConeToLaurent H hH i a) = a := by
  have he : (eulerChartLaurentToCone H hH i).comp (eulerChartConeToLaurent H hH i) =
      AlgHom.id GenericField (EulerChartCone H hH i) := by
    apply IsLocalization.algHom_ext
      (Submonoid.powers (awayValAlg H (eulerChartEntry H hH i i)))
    apply AlgHom.ext
    intro b
    change eulerChartLaurentToCone H hH i (eulerChartConeToLaurent H hH i
      (algebraMap (Localization.Away H) (EulerChartCone H hH i) b)) = _
    rw [eulerChartConeToLaurent_algebraMap, eulerChartLaurentToCone_coneBase]
    rfl
  exact AlgHom.congr_fun he a

lemma eulerChartLaurent_right_inv (i : Fin 6) (a : LaurentPolynomial (EulerChartBase H hH i)) :
    eulerChartConeToLaurent H hH i (eulerChartLaurentToCone H hH i a) = a := by
  have he : (eulerChartConeToLaurent H hH i).comp (eulerChartLaurentToCone H hH i) =
      AlgHom.id GenericField (LaurentPolynomial (EulerChartBase H hH i)) := by
    apply laurentAlgHom_ext
    · intro b
      change eulerChartConeToLaurent H hH i
        (eulerChartLaurentToCone H hH i (LaurentPolynomial.C b)) = _
      rw [eulerChartLaurentToCone_C, eulerChartConeToLaurent_base]
      rfl
    · change eulerChartConeToLaurent H hH i
        (eulerChartLaurentToCone H hH i (LaurentPolynomial.T 1)) = _
      rw [eulerChartLaurentToCone_T, eulerChartConeToLaurent_coordinate,
        eulerChartRatio_self, map_one, mul_one]
      rfl
  exact AlgHom.congr_fun he a

/-- Laurent presentation of each Euler partition chart of a homogeneous cone localization. -/
def eulerChartLaurentEquiv (i : Fin 6) :
    EulerChartCone H hH i ≃ₐ[GenericField] LaurentPolynomial (EulerChartBase H hH i) :=
  AlgEquiv.ofAlgHom (eulerChartConeToLaurent H hH i) (eulerChartLaurentToCone H hH i)
    (AlgHom.ext (eulerChartLaurent_right_inv H hH i))
    (AlgHom.ext (eulerChartLaurent_left_inv H hH i))

/-- Differential forms on the localized base inject into forms on the cone chart. -/
lemma eulerChartBaseToCone_deRham_injective (i : Fin 6) (p : ℕ) :
    Function.Injective (deRhamMap (eulerChartBaseToCone H hH i) p) :=
  deRhamMap_injective_of_comp (eulerChartBaseToCone H hH i) (eulerChartConeToLaurent H hH i)
    (IsScalarTower.toAlgHom GenericField (EulerChartBase H hH i)
      (LaurentPolynomial (EulerChartBase H hH i)))
    (AlgHom.ext (eulerChartConeToLaurent_base H hH i)) p
    (laurentDeRhamMap_injective (EulerChartBase H hH i) p)

attribute [local irreducible] deRhamMap deRhamAlgMap

include hH in
/-- Differential forms on a homogeneous affine chart inject into cone differential forms. -/
lemma awayValAlg_deRham_injective (p : ℕ) :
    Function.Injective (deRhamMap (awayValAlg H) p) := by
  let A₀ := ProjSecAway (projZeroEquiv GenericField 5) H
  let t : Fin 6 → A₀ := fun i ↦ eulerChartEntry H hH i i
  let Mloc (r : Set.range t) := deRhamModule GenericField (Localization.Away r.val) p
  let floc (r : Set.range t) : deRhamModule GenericField A₀ p →ₗ[A₀] Mloc r :=
    deRhamMapA GenericField A₀ (Localization.Away r.val) p
  let (r : Set.range t) : IsLocalizedModule.Away r.val (floc r) :=
    isLocalizedModule_deRhamModule GenericField A₀ (Localization.Away r.val) (Submonoid.powers r.val) p
  exact module_injective_of_local_injective t (eulerChartEntry_span H hH) Mloc floc
    (deRhamMap (awayValAlg H) p) (fun i ↦ deRhamModule GenericField (EulerChartCone H hH i) p)
    (fun i ↦ deRhamMap (eulerChartBaseToCone H hH i) p)
    (fun i ↦ deRhamMap (IsScalarTower.toAlgHom GenericField (Localization.Away H) (EulerChartCone H hH i)) p)
    (fun i ω ↦ deRhamMap_comp_square_apply
      (IsScalarTower.toAlgHom GenericField A₀ (EulerChartBase H hH i))
      (eulerChartBaseToCone H hH i) (awayValAlg H)
      (IsScalarTower.toAlgHom GenericField (Localization.Away H) (EulerChartCone H hH i))
      (AlgHom.ext (eulerChartBaseToCone_algebraMap H hH i)) p ω)
    (fun i ↦ eulerChartBaseToCone_deRham_injective H hH i p)

/-- The affine-to-Euler cochain comparison is injective in every nonnegative degree. -/
lemma awayAffineToEulerChain_f_injective (p : ℕ) :
    Function.Injective ((awayAffineToEulerChain H hH).f (Int.ofNat p)) := by
  intro ω η h
  apply awayValAlg_deRham_injective H hH p
  exact congrArg (fun z : Euler.basicForms (Euler.awayEulerCoord H) p ↦ z.val) h

end HomogeneousPartition

section LaurentFactor

open scoped TensorProduct

abbrev LaurentFactor := LaurentPolynomial GenericField

instance laurentFactor_scalarTower :
    IsScalarTower GenericField (Polynomial GenericField) LaurentFactor := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  simp only [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_apply,
    Polynomial.toLaurent_C, LaurentPolynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

instance laurentFactor_formallyEtale :
    Algebra.FormallyEtale (Polynomial GenericField) LaurentFactor :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers Polynomial.X)

/-- The cotangent module of the one-dimensional Laurent factor. -/
def laurentFactorCotangentEquiv :
    KaehlerDifferential GenericField LaurentFactor ≃ₗ[LaurentFactor] LaurentFactor :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale GenericField
    (Polynomial GenericField) LaurentFactor).symm.trans
      ((LinearEquiv.baseChange (Polynomial GenericField) LaurentFactor _ _
        (KaehlerDifferential.polynomialEquiv GenericField)).trans
        (TensorProduct.AlgebraTensorModule.rid (Polynomial GenericField) LaurentFactor
          LaurentFactor))

lemma laurentFactorCotangentEquiv_D_T :
    laurentFactorCotangentEquiv
      (KaehlerDifferential.D GenericField LaurentFactor (LaurentPolynomial.T 1)) = 1 := by
  have ht : algebraMap (Polynomial GenericField) LaurentFactor Polynomial.X =
      LaurentPolynomial.T 1 := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
  rw [← ht, laurentFactorCotangentEquiv, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X]
  simp

/-- The underlying module of the dual numbers is the product of its two coefficients. -/
def dualNumberProd (A : Type) [CommRing A] : TrivSqZeroExt A A ≃ₗ[A] A × A where
  toFun z := (z.fst, z.snd)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Scalar and differential components of the total Laurent de Rham algebra. -/
def laurentFactorFormEquiv : DeRhamAlg GenericField LaurentFactor ≃ₗ[LaurentFactor]
    LaurentFactor × LaurentFactor :=
  ((exteriorAlgebraEquiv laurentFactorCotangentEquiv).trans
    CliffordAlgebraDualNumber.equiv).toLinearEquiv.trans (dualNumberProd LaurentFactor)

lemma laurentFactorFormEquiv_scalar (a : LaurentFactor) :
    laurentFactorFormEquiv (algebraMap LaurentFactor (DeRhamAlg GenericField LaurentFactor) a) =
      (a, 0) := by
  change dualNumberProd LaurentFactor (CliffordAlgebraDualNumber.equiv
    ((exteriorAlgebraEquiv laurentFactorCotangentEquiv)
      (algebraMap LaurentFactor (DeRhamAlg GenericField LaurentFactor) a))) = _
  rw [AlgEquiv.commutes, AlgEquiv.commutes]
  rfl

lemma laurentFactorFormEquiv_dT :
    laurentFactorFormEquiv (ExteriorAlgebra.ι LaurentFactor
      (KaehlerDifferential.D GenericField LaurentFactor (LaurentPolynomial.T 1))) =
        (0, 1) := by
  change dualNumberProd LaurentFactor (CliffordAlgebraDualNumber.equiv
    ((exteriorAlgebraEquiv laurentFactorCotangentEquiv)
      (ExteriorAlgebra.ι LaurentFactor
        (KaehlerDifferential.D GenericField LaurentFactor (LaurentPolynomial.T 1))))) = _
  rw [exteriorAlgebraEquiv_ι, laurentFactorCotangentEquiv_D_T,
    CliffordAlgebraDualNumber.equiv_ι, one_smul]
  rfl

lemma laurentFactorFormEquiv_symm (a b : LaurentFactor) :
    laurentFactorFormEquiv.symm (a, b) =
      algebraMap LaurentFactor (DeRhamAlg GenericField LaurentFactor) a +
        b • ExteriorAlgebra.ι LaurentFactor
          (KaehlerDifferential.D GenericField LaurentFactor (LaurentPolynomial.T 1)) := by
  apply laurentFactorFormEquiv.injective
  rw [LinearEquiv.apply_symm_apply, map_add, map_smul,
    laurentFactorFormEquiv_scalar, laurentFactorFormEquiv_dT]
  simp

lemma laurentFactorFormEquiv_symm_horizontal (a : LaurentFactor) :
    laurentFactorFormEquiv.symm (a, 0) =
      algebraMap LaurentFactor (DeRhamAlg GenericField LaurentFactor) a := by
  apply laurentFactorFormEquiv.injective
  rw [LinearEquiv.apply_symm_apply, laurentFactorFormEquiv_scalar]

lemma laurentFactorFormEquiv_symm_vertical (a : LaurentFactor) :
    laurentFactorFormEquiv.symm (0, a) =
      algebraMap LaurentFactor (DeRhamAlg GenericField LaurentFactor) a *
        ExteriorAlgebra.ι LaurentFactor
          (KaehlerDifferential.D GenericField LaurentFactor (LaurentPolynomial.T 1)) := by
  rw [← Algebra.smul_def]
  apply laurentFactorFormEquiv.injective
  rw [LinearEquiv.apply_symm_apply, map_smul, laurentFactorFormEquiv_dT]
  simp

/-- Euler differentiation on the one-dimensional Laurent factor. -/
def laurentFactorEuler : Derivation GenericField LaurentFactor LaurentFactor :=
  ((LaurentPolynomial.T 1 : LaurentFactor) • laurentFactorCotangentEquiv.toLinearMap).compDer
    (KaehlerDifferential.D GenericField LaurentFactor)

lemma laurentFactorEuler_T : laurentFactorEuler (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
  change (LaurentPolynomial.T 1 : LaurentFactor) • laurentFactorCotangentEquiv
    (KaehlerDifferential.D GenericField LaurentFactor (LaurentPolynomial.T 1)) = _
  rw [laurentFactorCotangentEquiv_D_T, smul_eq_mul, mul_one]

lemma laurentFactorEuler_C (a : GenericField) :
    laurentFactorEuler (LaurentPolynomial.C a) = 0 := by
  have ha : algebraMap GenericField LaurentFactor a = LaurentPolynomial.C a := by
    rw [LaurentPolynomial.algebraMap_apply]
    rfl
  rw [← ha, Derivation.map_algebraMap]

lemma laurentFactorEuler_T_int (n : ℤ) :
    laurentFactorEuler (LaurentPolynomial.T n) = (n : LaurentFactor) * LaurentPolynomial.T n := by
  rw [derivation_laurent_T, laurentFactorEuler_T, mul_assoc, ← LaurentPolynomial.T_add,
    sub_add_cancel]

lemma laurentFactorEuler_monomial (n : ℤ) (a : GenericField) :
    laurentFactorEuler (LaurentPolynomial.C a * LaurentPolynomial.T n) =
      (n : GenericField) • (LaurentPolynomial.C a * LaurentPolynomial.T n) := by
  rw [Derivation.leibniz, laurentFactorEuler_C, smul_zero, add_zero,
    laurentFactorEuler_T_int]
  rw [smul_eq_mul, Algebra.smul_def, map_intCast]
  ring

lemma laurentFactorEuler_coeff (a : LaurentFactor) (n : ℤ) :
    (laurentFactorEuler a).coeff n = (n : GenericField) * a.coeff n := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, mul_add]
  | C_mul_T m a =>
    rw [laurentFactorEuler_monomial]
    simp only [AddMonoidAlgebra.coeff_smul_apply, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst m
      rfl
    · rw [mul_zero, mul_zero]

lemma laurentFactorEuler_eq_zero_iff (a : LaurentFactor) :
    laurentFactorEuler a = 0 ↔ a = LaurentPolynomial.C (a.coeff 0) := by
  constructor
  · intro ha
    apply LaurentPolynomial.ext
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · have hc := congrArg (fun z : LaurentFactor ↦ z.coeff n) ha
      rw [laurentFactorEuler_coeff] at hc
      have hne : (n : GenericField) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hz : a.coeff n = 0 := (mul_eq_zero.mp hc).resolve_left hne
      simp only [hz, LaurentPolynomial.C_apply, ite_eq_right hn]
  · intro ha
    rw [ha, laurentFactorEuler_C]

end LaurentFactor

section LaurentTotalForms

open scoped TensorProduct

variable (B : Type) [CommRing B] [Algebra GenericField B]

open scoped AlgebraMonoidAlgebra in
local instance laurentFactorAlgebra : Algebra LaurentFactor (LaurentPolynomial B) :=
  inferInstance

open scoped AlgebraMonoidAlgebra in
local instance laurentFactorTower :
    IsScalarTower GenericField LaurentFactor (LaurentPolynomial B) := inferInstance

open scoped AlgebraMonoidAlgebra in
local instance laurentPushout :
    Algebra.IsPushout GenericField B LaurentFactor (LaurentPolynomial B) := inferInstance

/-- Horizontal coefficient space in the Laurent differential-form decomposition. -/
abbrev LaurentHorizontal := DeRhamAlg GenericField B ⊗[GenericField] LaurentFactor

/-- Total Laurent differential forms split into horizontal and vertical coefficient spaces. -/
def laurentTotalFormEquiv :
    ((DeRhamAlg GenericField B ⊗[GenericField] LaurentFactor) ×
      (DeRhamAlg GenericField B ⊗[GenericField] LaurentFactor)) ≃ₗ[GenericField]
      DeRhamAlg GenericField (LaurentPolynomial B) :=
  ((TensorProduct.prodRight GenericField GenericField (DeRhamAlg GenericField B)
    LaurentFactor LaurentFactor).symm.trans
      (TensorProduct.congr (LinearEquiv.refl GenericField (DeRhamAlg GenericField B))
        (laurentFactorFormEquiv.restrictScalars GenericField).symm)).trans
          (deRhamAlgPushoutEquiv GenericField B LaurentFactor (LaurentPolynomial B))

lemma laurentFactorMap_T :
    IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B)
      (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
  change AddMonoidAlgebra.mapRingHom ℤ (algebraMap GenericField B)
    (LaurentPolynomial.T 1) = _
  change AddMonoidAlgebra.mapRingHom ℤ (algebraMap GenericField B)
    (AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

lemma laurentFactorMap_T_int (n : ℤ) :
    IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B)
      (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom ℤ (algebraMap GenericField B)
    (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

lemma laurentFactorMap_C (c : GenericField) :
    IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B)
      (LaurentPolynomial.C c) = LaurentPolynomial.C (algebraMap GenericField B c) := by
  change AddMonoidAlgebra.mapRingHom ℤ (algebraMap GenericField B)
    (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 _
  rw [AddMonoidAlgebra.mapRingHom_single]

private lemma tensor_lTensor_ker_of_one_dim {K E F : Type} [CommRing K]
    [AddCommGroup E] [Module K E] [Module.Flat K E]
    [AddCommGroup F] [Module K F]
    (T : F →ₗ[K] F) (v₀ : F) (hker : ∀ a : F, T a = 0 → ∃ c : K, a = c • v₀)
    (u : E ⊗[K] F) (hu : T.lTensor E u = 0) :
    ∃ η : E, u = η ⊗ₜ[K] v₀ := by
  have hk : LinearMap.ker (T.lTensor E) = LinearMap.range ((LinearMap.ker T).subtype.lTensor E) :=
    Module.Flat.ker_lTensor_eq (S := K) (M := E) T
  have huz : u ∈ LinearMap.range ((LinearMap.ker T).subtype.lTensor E) := hk ▸ hu
  obtain ⟨z, rfl⟩ := huz
  clear hu
  induction z using TensorProduct.inductionOn with
  | tmul η a =>
    obtain ⟨c, hc⟩ := hker a.val a.property
    refine ⟨c • η, ?_⟩
    rw [LinearMap.lTensor_tmul, Submodule.coe_subtype, hc, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | add x y hx hy =>
    obtain ⟨η, hη⟩ := hx
    obtain ⟨ξ, hξ⟩ := hy
    exact ⟨η + ξ, by rw [map_add, hη, hξ, TensorProduct.add_tmul]⟩

private lemma addMonoidHom_tensor_eq_of_tmul {K E F M : Type} [CommRing K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [AddCommGroup M]
    (f g : E ⊗[K] F →+ M) (h : ∀ x y, f (x ⊗ₜ[K] y) = g (x ⊗ₜ[K] y)) (u : E ⊗[K] F) :
    f u = g u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma addEquiv_prod_horizontal_of_zero {H M : Type} [AddCommGroup H] [AddCommGroup M]
    (e : H × H ≃+ M) (L : M →+ M) (C : H ≃+ H)
    (hL0 : ∀ u, L (e (u, 0)) = 0) (hL1 : ∀ v, L (e (0, v)) = e (C v, 0))
    (ω : M) (hω : L ω = 0) : ∃ u : H, ω = e (u, 0) := by
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective ω
  have hp : (u, v) = (u, 0) + (0, v) := Prod.ext (add_zero u).symm (zero_add v).symm
  rw [hp, map_add, map_add, hL0, hL1, zero_add] at hω
  have hz : (C v, (0 : H)) = 0 := e.injective (hω.trans (map_zero e).symm)
  have hv0 : v = 0 := C.injective ((congrArg Prod.fst hz).trans (map_zero C).symm)
  exact ⟨u, hv0 ▸ rfl⟩

private lemma derivation_cotangent_zero_of_map {K B C : Type} [CommRing K]
    [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (δ : Derivation K C C) (hf : ∀ b : B, δ (f b) = 0)
    (ω : KaehlerDifferential K B) :
    δ.liftKaehlerDifferential (kaehlerMap f ω) = 0 := by
  have hw : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨b, rfl⟩ := hw
    rw [kaehlerMap_D, Derivation.liftKaehlerDifferential_comp_D]
    exact hf b
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ hω hη => rw [map_add, map_add, hω, hη, add_zero]
  | smul _ _ _ hω => rw [kaehlerMap_smul, map_smul, hω, smul_zero]

private lemma retract_eq_of_mem_range {E F : Type} (i : E → F) (r : F → E)
    (hri : ∀ x, r (i x) = x) (y : F) (hy : ∃ x, i x = y) : i (r y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact congrArg i (hri x)

lemma laurentTotalFormEquiv_horizontal_tmul (η : DeRhamAlg GenericField B) (a : LaurentFactor) :
    laurentTotalFormEquiv B (η ⊗ₜ[GenericField] a, 0) =
      deRhamAlgMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) η *
        algebraMap (LaurentPolynomial B) (DeRhamAlg GenericField (LaurentPolynomial B))
          (IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B) a) := by
  have hp := TensorProduct.prodRight_symm_tmul GenericField GenericField
    (DeRhamAlg GenericField B) LaurentFactor LaurentFactor η a 0
  rw [TensorProduct.tmul_zero] at hp
  rw [laurentTotalFormEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hp,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change deRhamAlgPushoutEquiv GenericField B LaurentFactor (LaurentPolynomial B)
    (η ⊗ₜ[GenericField] laurentFactorFormEquiv.symm (a, 0)) = _
  rw [laurentFactorFormEquiv_symm_horizontal,
    deRhamAlgPushoutEquiv_tmul, deRhamAlgMap_algebraMap]

lemma laurentTotalFormEquiv_vertical_tmul (η : DeRhamAlg GenericField B) (a : LaurentFactor) :
    laurentTotalFormEquiv B (0, η ⊗ₜ[GenericField] a) =
      deRhamAlgMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) η *
        (algebraMap (LaurentPolynomial B) (DeRhamAlg GenericField (LaurentPolynomial B))
          (IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B) a) *
          ExteriorAlgebra.ι (LaurentPolynomial B)
            (KaehlerDifferential.D GenericField (LaurentPolynomial B) (LaurentPolynomial.T 1))) := by
  have hp := TensorProduct.prodRight_symm_tmul GenericField GenericField
    (DeRhamAlg GenericField B) LaurentFactor LaurentFactor η 0 a
  rw [TensorProduct.tmul_zero] at hp
  rw [laurentTotalFormEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hp,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change deRhamAlgPushoutEquiv GenericField B LaurentFactor (LaurentPolynomial B)
    (η ⊗ₜ[GenericField] laurentFactorFormEquiv.symm (0, a)) = _
  rw [laurentFactorFormEquiv_symm_vertical, deRhamAlgPushoutEquiv_tmul,
    map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
    kaehlerMap_D, laurentFactorMap_T]

lemma laurentHorizontal_euler_kernel (u : LaurentHorizontal B)
    (hu : laurentFactorEuler.toLinearMap.lTensor (DeRhamAlg GenericField B) u = 0) :
    ∃ η : DeRhamAlg GenericField B, u = η ⊗ₜ[GenericField] (1 : LaurentFactor) :=
  tensor_lTensor_ker_of_one_dim laurentFactorEuler.toLinearMap (1 : LaurentFactor)
    (fun a ha ↦ ⟨a.coeff 0, ((laurentFactorEuler_eq_zero_iff a).mp ha).trans (by
      rw [← Algebra.algebraMap_eq_smul_one, LaurentPolynomial.algebraMap_apply]; rfl)⟩) u hu

variable (δ : Derivation GenericField (LaurentPolynomial B) (LaurentPolynomial B))
    (hC : ∀ b : B, δ (LaurentPolynomial.C b) = 0)
    (hT : δ (LaurentPolynomial.T 1) = LaurentPolynomial.T 1)

include hC hT in
lemma laurentEuler_factor_natural (a : LaurentFactor) :
    δ (IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B) a) =
      IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B)
        (laurentFactorEuler a) := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n c =>
    rw [map_mul, laurentFactorMap_C, laurentFactorMap_T_int, Derivation.leibniz,
      hC, smul_zero, add_zero, derivation_laurent_T, hT,
      laurentFactorEuler_monomial, map_smul, map_mul, laurentFactorMap_C,
      laurentFactorMap_T_int, mul_assoc, ← LaurentPolynomial.T_add, sub_add_cancel,
      smul_eq_mul, Algebra.smul_def, map_intCast]
    exact mul_left_comm _ _ _

include hC in
lemma laurentEuler_cotangent_coeff (ω : KaehlerDifferential GenericField B) :
    δ.liftKaehlerDifferential
      (kaehlerMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) ω) = 0 :=
  derivation_cotangent_zero_of_map
    (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) δ hC ω

include hC in
lemma laurentInterior_coeff (η : DeRhamAlg GenericField B) :
    Euler.interiorContraction δ.liftKaehlerDifferential
      (deRhamAlgMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) η) = 0 := by
  have hf (ω : KaehlerDifferential GenericField B) :
      δ.liftKaehlerDifferential
          (kaehlerMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) ω) =
        IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)
          ((0 : KaehlerDifferential GenericField B →ₗ[B] B) ω) :=
    (laurentEuler_cotangent_coeff B δ hC ω).trans
      (map_zero (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B))).symm
  rw [Euler.interiorContraction_natural _ _ _ hf,
    QcrHypersurfaceBridge.interiorContraction_zero, map_zero]

include hC in
lemma laurentLie_coeff (η : DeRhamAlg GenericField B) :
    Euler.lieDeriv δ.liftKaehlerDifferential
      (deRhamAlgMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) η) = 0 := by
  have hf (ω : KaehlerDifferential GenericField B) :
      δ.liftKaehlerDifferential
          (kaehlerMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) ω) =
        IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)
          ((0 : KaehlerDifferential GenericField B →ₗ[B] B) ω) :=
    (laurentEuler_cotangent_coeff B δ hC ω).trans
      (map_zero (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B))).symm
  rw [Euler.lieDeriv_natural _ _ _ hf, QcrHypersurfaceBridge.lieDeriv_zero, map_zero]

def deRhamParityLinearEquiv :
    DeRhamAlg GenericField B ≃ₗ[GenericField] DeRhamAlg GenericField B :=
  { (deRhamParity GenericField B).toLinearMap.restrictScalars GenericField with
    invFun := deRhamParity GenericField B
    left_inv := deRhamParity_apply_self GenericField B
    right_inv := deRhamParity_apply_self GenericField B }

def laurentFactorShiftEquiv : LaurentFactor ≃ₗ[GenericField] LaurentFactor where
  toFun a := LaurentPolynomial.T 1 * a
  invFun a := LaurentPolynomial.T (-1) * a
  left_inv a := by
    change (LaurentPolynomial.T (-1) : LaurentFactor) * (LaurentPolynomial.T 1 * a) = a
    rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul]
  right_inv a := by
    change (LaurentPolynomial.T 1 : LaurentFactor) * (LaurentPolynomial.T (-1) * a) = a
    rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, one_mul]
  map_add' a b := mul_add _ a b
  map_smul' c a := by
    change (LaurentPolynomial.T 1 : LaurentFactor) * (c • a) = c • (LaurentPolynomial.T 1 * a)
    exact mul_smul_comm c (LaurentPolynomial.T 1 : LaurentFactor) a

/-- Contraction identifies the vertical coefficients with horizontal coefficients. -/
def laurentHorizontalContractionEquiv : LaurentHorizontal B ≃ₗ[GenericField] LaurentHorizontal B :=
  TensorProduct.congr (deRhamParityLinearEquiv B) laurentFactorShiftEquiv

lemma laurentHorizontalContractionEquiv_tmul (η : DeRhamAlg GenericField B) (a : LaurentFactor) :
    laurentHorizontalContractionEquiv B (η ⊗ₜ[GenericField] a) =
      deRhamParity GenericField B η ⊗ₜ[GenericField] (LaurentPolynomial.T 1 * a) := by
  rw [laurentHorizontalContractionEquiv, TensorProduct.congr_tmul]
  rfl

include hC in
lemma laurentInterior_horizontal_tmul (η : DeRhamAlg GenericField B) (a : LaurentFactor) :
    Euler.interiorContraction δ.liftKaehlerDifferential
      (laurentTotalFormEquiv B (η ⊗ₜ[GenericField] a, 0)) = 0 := by
  rw [laurentTotalFormEquiv_horizontal_tmul, Euler.interiorContraction_mul,
    laurentInterior_coeff B δ hC, zero_mul, Euler.interiorContraction_algebraMap,
    mul_zero, add_zero]

include hC hT in
lemma laurentInterior_vertical_tmul (η : DeRhamAlg GenericField B) (a : LaurentFactor) :
    Euler.interiorContraction δ.liftKaehlerDifferential
      (laurentTotalFormEquiv B (0, η ⊗ₜ[GenericField] a)) =
        laurentTotalFormEquiv B
          (laurentHorizontalContractionEquiv B (η ⊗ₜ[GenericField] a), 0) := by
  rw [laurentTotalFormEquiv_vertical_tmul, laurentHorizontalContractionEquiv_tmul,
    laurentTotalFormEquiv_horizontal_tmul, Euler.interiorContraction_mul,
    laurentInterior_coeff B δ hC, zero_mul, zero_add, Euler.interiorContraction_mul,
    Euler.interiorContraction_algebraMap, zero_mul, zero_add, AlgHom.commutes,
    Euler.interiorContraction_ι, Derivation.liftKaehlerDifferential_comp_D, hT,
    deRhamAlgMap_parity, map_mul, laurentFactorMap_T, map_mul]
  congr 1
  exact Algebra.commutes
    (IsScalarTower.toAlgHom GenericField LaurentFactor (LaurentPolynomial B) a)
    (algebraMap (LaurentPolynomial B) (DeRhamAlg GenericField (LaurentPolynomial B))
      (LaurentPolynomial.T 1))

include hC in
lemma laurentInterior_horizontal (u : LaurentHorizontal B) :
    Euler.interiorContraction δ.liftKaehlerDifferential
      (laurentTotalFormEquiv B (u, 0)) = 0 :=
  addMonoidHom_tensor_eq_of_tmul
    ((Euler.interiorContraction δ.liftKaehlerDifferential).toAddMonoidHom.comp
      ((laurentTotalFormEquiv B).toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inl _ _)))
    0 (laurentInterior_horizontal_tmul B δ hC) u

include hC hT in
lemma laurentInterior_vertical (v : LaurentHorizontal B) :
    Euler.interiorContraction δ.liftKaehlerDifferential (laurentTotalFormEquiv B (0, v)) =
      laurentTotalFormEquiv B (laurentHorizontalContractionEquiv B v, 0) :=
  addMonoidHom_tensor_eq_of_tmul
    ((Euler.interiorContraction δ.liftKaehlerDifferential).toAddMonoidHom.comp
      ((laurentTotalFormEquiv B).toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))
    ((laurentTotalFormEquiv B).toAddEquiv.toAddMonoidHom.comp
      ((AddMonoidHom.inl _ _).comp (laurentHorizontalContractionEquiv B).toAddEquiv.toAddMonoidHom))
    (laurentInterior_vertical_tmul B δ hC hT) v

include hC hT in
lemma laurent_horizontal_of_contraction_zero
    (ω : DeRhamAlg GenericField (LaurentPolynomial B))
    (hω : Euler.interiorContraction δ.liftKaehlerDifferential ω = 0) :
    ∃ u : LaurentHorizontal B, ω = laurentTotalFormEquiv B (u, 0) :=
  addEquiv_prod_horizontal_of_zero (laurentTotalFormEquiv B).toAddEquiv
    (Euler.interiorContraction δ.liftKaehlerDifferential).toAddMonoidHom
    (laurentHorizontalContractionEquiv B).toAddEquiv
    (laurentInterior_horizontal B δ hC) (laurentInterior_vertical B δ hC hT) ω hω

include hC hT in
lemma laurentLie_horizontal_tmul (η : DeRhamAlg GenericField B) (a : LaurentFactor) :
    Euler.lieDeriv δ.liftKaehlerDifferential
      (laurentTotalFormEquiv B (η ⊗ₜ[GenericField] a, 0)) =
        laurentTotalFormEquiv B
          (laurentFactorEuler.toLinearMap.lTensor (DeRhamAlg GenericField B)
            (η ⊗ₜ[GenericField] a), 0) := by
  rw [LinearMap.lTensor_tmul, laurentTotalFormEquiv_horizontal_tmul,
    laurentTotalFormEquiv_horizontal_tmul, Euler.lieDeriv_mul, laurentLie_coeff B δ hC,
    zero_mul, zero_add, Euler.lieDeriv_algebraMap,
    Derivation.liftKaehlerDifferential_comp_D, laurentEuler_factor_natural B δ hC hT]
  rfl

include hC hT in
lemma laurentLie_horizontal (u : LaurentHorizontal B) :
    Euler.lieDeriv δ.liftKaehlerDifferential (laurentTotalFormEquiv B (u, 0)) =
      laurentTotalFormEquiv B
        (laurentFactorEuler.toLinearMap.lTensor (DeRhamAlg GenericField B) u, 0) :=
  addMonoidHom_tensor_eq_of_tmul
    ((Euler.lieDeriv δ.liftKaehlerDifferential).toAddMonoidHom.comp
      ((laurentTotalFormEquiv B).toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inl _ _)))
    ((laurentTotalFormEquiv B).toAddEquiv.toAddMonoidHom.comp
      ((AddMonoidHom.inl _ _).comp
        (laurentFactorEuler.toLinearMap.lTensor (DeRhamAlg GenericField B)).toAddMonoidHom))
    (laurentLie_horizontal_tmul B δ hC hT) u

include hC hT in
/-- Horizontal, Euler-invariant total Laurent forms descend to the coefficient ring. -/
theorem laurent_basic_total_descends (ω : DeRhamAlg GenericField (LaurentPolynomial B))
    (hi : Euler.interiorContraction δ.liftKaehlerDifferential ω = 0)
    (hl : Euler.lieDeriv δ.liftKaehlerDifferential ω = 0) :
    ∃ η : DeRhamAlg GenericField B,
      deRhamAlgMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) η = ω := by
  obtain ⟨u, hu⟩ := laurent_horizontal_of_contraction_zero B δ hC hT ω hi
  have hz := (laurentTotalFormEquiv B).injective
    (((laurentLie_horizontal B δ hC hT u).symm.trans ((congrArg _ hu.symm).trans hl)).trans
      (map_zero _).symm)
  obtain ⟨η, hη⟩ := laurentHorizontal_euler_kernel B u (congrArg Prod.fst hz)
  refine ⟨η, ?_⟩
  rw [hu, hη, laurentTotalFormEquiv_horizontal_tmul, map_one, map_one, mul_one]

include hC hT in
/-- The natural map from coefficient differential forms onto Laurent basic forms is surjective. -/
theorem laurent_basic_forms_surjective (p : ℕ)
    (ω : Euler.basicForms δ.liftKaehlerDifferential p) :
    ∃ η : deRhamModule GenericField B p,
      deRhamMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)) p η = ω.val := by
  refine ⟨deRhamMap (laurentEvalOne B) p ω.val, Subtype.ext ?_⟩
  exact retract_eq_of_mem_range
    (deRhamAlgMap (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B)))
    (deRhamAlgMap (laurentEvalOne B))
    (fun η ↦ by
      have hc := deRhamAlgMap_comp (laurentEvalOne B)
        (IsScalarTower.toAlgHom GenericField B (LaurentPolynomial B))
      rw [laurentEvalOne_coeff, deRhamAlgMap_id] at hc
      exact (AlgHom.congr_fun hc η).symm)
    ω.val.val (laurent_basic_total_descends B δ hC hT ω.val.val ω.property.1 ω.property.2)

end LaurentTotalForms

section LocalizedVectorFields

open QcrJacobianFrame

variable {A C : Type} [CommRing A] [CommRing C]
    [Algebra GenericField A] [Algebra GenericField C]

lemma localizedDerivation_coeff (D : Derivation GenericField A A) (t : A) (c : GenericField) :
    localizedDerivation (S := Localization.Away t) (Submonoid.powers t)
        (D.restrictScalars ℤ) (algebraMap GenericField (Localization.Away t) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply GenericField A (Localization.Away t),
    localizedDerivation_algebraMap]
  change algebraMap A (Localization.Away t) (D (algebraMap GenericField A c)) = 0
  rw [Derivation.map_algebraMap, map_zero]

/-- Extend a coefficient-field derivation to a principal localization. -/
def localizedKDerivation (D : Derivation GenericField A A) (t : A) :
    Derivation GenericField (Localization.Away t) (Localization.Away t) where
  toFun := localizedDerivation (Submonoid.powers t) (D.restrictScalars ℤ)
  map_add' := map_add _
  map_smul' c z := by
    rw [Algebra.smul_def, Derivation.leibniz, localizedDerivation_coeff,
      smul_zero, add_zero]
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' := Derivation.leibniz _

lemma localizedKDerivation_algebraMap (D : Derivation GenericField A A) (t a : A) :
    localizedKDerivation D t (algebraMap A (Localization.Away t) a) =
      algebraMap A (Localization.Away t) (D a) :=
  localizedDerivation_algebraMap _ _ _

/-- Transport a vector field along an algebra isomorphism. -/
def transportKDerivation (e : A ≃ₐ[GenericField] C) (D : Derivation GenericField A A) :
    Derivation GenericField C C where
  toFun z := e (D (e.symm z))
  map_add' a b := (congrArg (fun x ↦ e (D x)) (map_add e.symm a b)).trans
    ((congrArg e (map_add D _ _)).trans (map_add e _ _))
  map_smul' c a := (congrArg (fun x ↦ e (D x)) (map_smul e.symm.toLinearEquiv c a)).trans
    ((congrArg e (map_smul D.toLinearMap c _)).trans (map_smul e.toLinearEquiv c _))
  map_one_eq_zero' := (congrArg (fun x ↦ e (D x)) (map_one e.symm)).trans
    ((congrArg e D.map_one_eq_zero).trans (map_zero e))
  leibniz' a b :=
    (congrArg (fun x ↦ e (D x)) (map_mul e.symm a b)).trans
      ((congrArg e (D.leibniz _ _)).trans
        ((map_add e _ _).trans
          (congrArg₂ (· + ·)
            ((map_mul e _ _).trans (congrArg (· * _) (e.apply_symm_apply a)))
            ((map_mul e _ _).trans (congrArg (· * _) (e.apply_symm_apply b))))))

lemma transportKDerivation_apply (e : A ≃ₐ[GenericField] C) (D : Derivation GenericField A A)
    (a : A) : transportKDerivation e D (e a) = e (D a) := by
  change e (D (e.symm (e a))) = _
  rw [AlgEquiv.symm_apply_apply]

end LocalizedVectorFields

lemma deRhamMap_algEquiv_injective {A C : Type} [CommRing A] [CommRing C]
    [Algebra GenericField A] [Algebra GenericField C]
    (e : A ≃ₐ[GenericField] C) (p : ℕ) : Function.Injective (deRhamMap e.toAlgHom p) :=
  deRhamMap_injective_of_comp e.toAlgHom e.symm.toAlgHom (AlgHom.id GenericField A)
    e.symm_comp p (by rw [deRhamMap_id]; exact Function.injective_id)

private lemma module_preimage_of_local_power {R A ι M N : Type} [CommRing R] [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module A N] [Fintype ι]
    (f : R →+* A) (φ : M →+ N) (hsmul : ∀ r m, φ (r • m) = f r • φ m)
    (s : ι → R) (hs : ∑ i, s i = 1) (ω : N)
    (hlocal : ∀ i, ∃ (n : ℕ) (η : M), φ η = f (s i) ^ n • ω) :
    ∃ η : M, φ η = ω := by
  let I : Ideal R :=
    { carrier := {r | ∃ η : M, φ η = f r • ω}
      zero_mem' := ⟨0, by rw [map_zero, map_zero, zero_smul]⟩
      add_mem' := by
        rintro a b ⟨η, hη⟩ ⟨ξ, hξ⟩
        exact ⟨η + ξ, by rw [map_add, hη, hξ, map_add, add_smul]⟩
      smul_mem' := by
        rintro r a ⟨η, hη⟩
        exact ⟨r • η, by rw [hsmul, hη, smul_eq_mul, map_mul, smul_smul]⟩ }
  have hrad (i : ι) : s i ∈ I.radical := by
    obtain ⟨n, η, hη⟩ := hlocal i
    exact ⟨n, η, by simpa only [map_pow] using hη⟩
  have h1 : (1 : R) ∈ I.radical := by
    rw [← hs]
    exact Ideal.sum_mem _ fun i _ ↦ hrad i
  have ht : I = ⊤ := Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨η, hη⟩ : (1 : R) ∈ I := by rw [ht]; trivial
  exact ⟨η, by simpa only [map_one, one_smul] using hη⟩

/-- Local power multiples of a form give a global preimage along a partition of unity. -/
lemma deRham_preimage_of_local_power {R A ι : Type} [CommRing R] [CommRing A]
    [Algebra GenericField R] [Algebra GenericField A] [Fintype ι]
    (f : R →ₐ[GenericField] A) (s : ι → R) (hs : ∑ i, s i = 1)
    (p : ℕ) (ω : deRhamModule GenericField A p)
    (hlocal : ∀ i, ∃ (n : ℕ) (η : deRhamModule GenericField R p),
      deRhamMap f p η = f (s i) ^ n • ω) :
    ∃ η : deRhamModule GenericField R p, deRhamMap f p η = ω :=
  module_preimage_of_local_power f.toRingHom (deRhamMap f p).toAddMonoidHom
    (deRhamMap_smul f p) s hs ω hlocal

section HomogeneousBasicDescent

variable (H : GenericSpatialPoly) {d : ℕ} (hH : H.IsHomogeneous (d + 1))

/-- The Euler vector field on a partition chart of the cone. -/
def eulerChartEuler (i : Fin 6) :
    Derivation GenericField (EulerChartCone H hH i) (EulerChartCone H hH i) :=
  localizedKDerivation (Euler.awayEuler H) (awayValAlg H (eulerChartEntry H hH i i))

/-- The same vector field in Laurent coordinates. -/
def eulerChartLaurentEuler (i : Fin 6) :
    Derivation GenericField (LaurentPolynomial (EulerChartBase H hH i))
      (LaurentPolynomial (EulerChartBase H hH i)) :=
  transportKDerivation (eulerChartLaurentEquiv H hH i) (eulerChartEuler H hH i)

private lemma localizedKDerivation_base_zero_aux {K R A : Type} [CommRing K]
    [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]
    (f : R →ₐ[K] A) (t : R)
    (D : Derivation K A A) (hDf : ∀ a : R, D (f a) = 0)
    (Dloc : Derivation K (Localization.Away (f t)) (Localization.Away (f t)))
    (hDloc : ∀ a : A, Dloc (algebraMap A (Localization.Away (f t)) a) =
      algebraMap A (Localization.Away (f t)) (D a))
    (b : Localization.Away t) :
    Dloc (IsLocalization.Away.mapₐ (Localization.Away t) (Localization.Away (f t)) f t b) = 0 := by
  let g := IsLocalization.Away.mapₐ (Localization.Away t) (Localization.Away (f t)) f t
  have hz (a : R) : Dloc (g (algebraMap R (Localization.Away t) a)) = 0 := by
    have hga : g (algebraMap R (Localization.Away t) a) =
        algebraMap A (Localization.Away (f t)) (f a) := by
      simp only [g, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl
    rw [hga, hDloc, hDf, map_zero]
  have hn := Euler.derivation_localization_natural (Submonoid.powers t) g
    (0 : Derivation K (Localization.Away t) (Localization.Away t)) Dloc
    (fun a ↦ (hz a).trans (map_zero g).symm) b
  exact hn.trans (map_zero g)

lemma eulerChartEuler_base (i : Fin 6) (b : EulerChartBase H hH i) :
    eulerChartEuler H hH i (eulerChartBaseToCone H hH i b) = 0 :=
  localizedKDerivation_base_zero_aux (awayValAlg H) (eulerChartEntry H hH i i)
    (Euler.awayEuler H) (awayEuler_awayValAlg H hH) (eulerChartEuler H hH i)
    (localizedKDerivation_algebraMap (Euler.awayEuler H) _) b

lemma eulerChartEuler_coordinate (i : Fin 6) :
    eulerChartEuler H hH i (eulerChartCoordinate H hH i i) =
      eulerChartCoordinate H hH i i := by
  change localizedKDerivation (Euler.awayEuler H) _
    (algebraMap (Localization.Away H) _
      (algebraMap GenericSpatialPoly (Localization.Away H) (MvPolynomial.X i))) = _
  rw [localizedKDerivation_algebraMap]
  have hx := awayEuler_polynomial H (MvPolynomial.isHomogeneous_X GenericField i)
  simp only [Nat.cast_one, one_mul] at hx
  exact congrArg (algebraMap (Localization.Away H) (EulerChartCone H hH i)) hx

private lemma transportKDerivation_zero_of_apply {K A C : Type} [CommRing K]
    [CommRing A] [CommRing C] [Algebra K A] [Algebra K C]
    (e : A ≃ₐ[K] C) (D : Derivation K A A) (D' : Derivation K C C)
    (hD' : ∀ a, D' (e a) = e (D a)) {a : A} {c : C} (he : e a = c) (h0 : D a = 0) :
    D' c = 0 := by
  rw [← he, hD', h0, map_zero]

private lemma transportKDerivation_fixed_of_apply {K A C : Type} [CommRing K]
    [CommRing A] [CommRing C] [Algebra K A] [Algebra K C]
    (e : A ≃ₐ[K] C) (D : Derivation K A A) (D' : Derivation K C C)
    (hD' : ∀ a, D' (e a) = e (D a)) {a : A} {c : C} (he : e a = c) (hf : D a = a) :
    D' c = c := by
  rw [← he, hD', hf]

lemma eulerChartLaurentEuler_C (i : Fin 6) (b : EulerChartBase H hH i) :
    eulerChartLaurentEuler H hH i (LaurentPolynomial.C b) = 0 :=
  transportKDerivation_zero_of_apply (eulerChartLaurentEquiv H hH i)
    (eulerChartEuler H hH i) (eulerChartLaurentEuler H hH i)
    (transportKDerivation_apply _ _)
    (eulerChartConeToLaurent_base H hH i b) (eulerChartEuler_base H hH i b)

lemma eulerChartLaurentEuler_T (i : Fin 6) :
    eulerChartLaurentEuler H hH i (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 :=
  transportKDerivation_fixed_of_apply (eulerChartLaurentEquiv H hH i)
    (eulerChartEuler H hH i) (eulerChartLaurentEuler H hH i)
    (transportKDerivation_apply _ _)
    ((eulerChartConeToLaurent_coordinate H hH i i).trans
      (by rw [eulerChartRatio_self, map_one, mul_one]))
    (eulerChartEuler_coordinate H hH i)

/-- Restriction of basic cone forms to a partition chart. -/
def eulerChartBasicMap (i : Fin 6) (p : ℕ) :
    Euler.basicForms (Euler.awayEulerCoord H) p →ₗ[GenericField]
      Euler.basicForms (eulerChartEuler H hH i).liftKaehlerDifferential p :=
  Euler.basicFormsMap
    (IsScalarTower.toAlgHom GenericField (Localization.Away H) (EulerChartCone H hH i))
    (Euler.awayEulerCoord H) (eulerChartEuler H hH i).liftKaehlerDifferential
    (Euler.cotangent_natural _ (Euler.awayEuler H) (eulerChartEuler H hH i)
      (localizedKDerivation_algebraMap (Euler.awayEuler H)
        (awayValAlg H (eulerChartEntry H hH i i)))) p

lemma eulerChartLaurentEuler_natural (i : Fin 6) (a : EulerChartCone H hH i) :
    eulerChartLaurentEuler H hH i (eulerChartLaurentEquiv H hH i a) =
      eulerChartLaurentEquiv H hH i (eulerChartEuler H hH i a) :=
  transportKDerivation_apply _ _ _

attribute [local irreducible] eulerChartEuler eulerChartLaurentEuler Euler.basicForms
attribute [local irreducible] deRhamMap deRhamAlgMap

private lemma basic_forms_surj_of_laurent_aux {B C : Type} [CommRing B] [CommRing C]
    [Algebra GenericField B] [Algebra GenericField C]
    (f : B →ₐ[GenericField] C) (e : C ≃ₐ[GenericField] LaurentPolynomial B)
    (he : ∀ b, e (f b) = LaurentPolynomial.C b)
    (D : Derivation GenericField C C)
    (DL : Derivation GenericField (LaurentPolynomial B) (LaurentPolynomial B))
    (hnat : ∀ a, DL (e a) = e (D a))
    (hC : ∀ b, DL (LaurentPolynomial.C b) = 0)
    (hT : DL (LaurentPolynomial.T 1) = LaurentPolynomial.T 1)
    (p : ℕ) (ω : Euler.basicForms D.liftKaehlerDifferential p) :
    ∃ η : deRhamModule GenericField B p, deRhamMap f p η = ω.val := by
  let ωL := Euler.basicFormsMap e.toAlgHom D.liftKaehlerDifferential DL.liftKaehlerDifferential
    (Euler.cotangent_natural e.toAlgHom D DL hnat) p ω
  obtain ⟨η, hη⟩ := laurent_basic_forms_surjective B DL hC hT p ωL
  refine ⟨η, deRhamMap_algEquiv_injective e p ?_⟩
  exact (deRhamMap_comp_apply e.toAlgHom f p η).symm.trans
    ((congrArg (fun φ ↦ deRhamMap φ p η) (AlgHom.ext he)).trans hη)

private lemma module_power_lift_of_away_surj {R A M N Mloc Nloc : Type}
    [CommRing R] [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup Mloc] [AddCommGroup Nloc]
    [Module R M] [Module A N] [Module R Mloc] [Module A Nloc]
    (f : R →+* A) (t : R) (φ : M → N) (hφ_smul : ∀ r m, φ (r • m) = f r • φ m)
    (fs : M →ₗ[R] Mloc) [IsLocalizedModule.Away t fs]
    (fc : N →ₗ[A] Nloc) [IsLocalizedModule.Away (f t) fc]
    (g : Mloc → Nloc)
    (hg_smul : ∀ r ξ, g (r • ξ) = f r • g ξ)
    (hsq : ∀ η, g (fs η) = fc (φ η))
    (ω : N) (hsurj : ∃ ξ : Mloc, g ξ = fc ω) :
    ∃ (n : ℕ) (η : M), φ η = f t ^ n • ω := by
  obtain ⟨ξ, hξ⟩ := hsurj
  obtain ⟨n, η, hn⟩ := IsLocalizedModule.Away.surj fs t ξ
  have heq : fc (φ η) = fc (f t ^ n • ω) := by
    rw [← hsq η, ← hn, hg_smul, hξ, map_pow, map_smul]
  obtain ⟨m, hm⟩ := IsLocalizedModule.Away.exists_of_eq (f t) heq
  refine ⟨m + n, t ^ m • η, ?_⟩
  rw [hφ_smul, map_pow, hm, smul_smul, pow_add]

/-- Basic forms on a partition chart descend to its degree-zero coordinate ring. -/
lemma eulerChart_basic_forms_surjective (i : Fin 6) (p : ℕ)
    (ω : Euler.basicForms (eulerChartEuler H hH i).liftKaehlerDifferential p) :
    ∃ η : deRhamModule GenericField (EulerChartBase H hH i) p,
      deRhamMap (eulerChartBaseToCone H hH i) p η = ω.val :=
  basic_forms_surj_of_laurent_aux (eulerChartBaseToCone H hH i) (eulerChartLaurentEquiv H hH i)
    (eulerChartConeToLaurent_base H hH i) (eulerChartEuler H hH i)
    (eulerChartLaurentEuler H hH i) (eulerChartLaurentEuler_natural H hH i)
    (eulerChartLaurentEuler_C H hH i) (eulerChartLaurentEuler_T H hH i) p ω

lemma eulerChart_forms_square (i : Fin 6) (p : ℕ)
    (η : deRhamModule GenericField (ProjSecAway (projZeroEquiv GenericField 5) H) p) :
    deRhamMap (eulerChartBaseToCone H hH i) p
        (deRhamMap (IsScalarTower.toAlgHom GenericField
          (ProjSecAway (projZeroEquiv GenericField 5) H) (EulerChartBase H hH i)) p η) =
      deRhamMap (IsScalarTower.toAlgHom GenericField (Localization.Away H)
        (EulerChartCone H hH i)) p (deRhamMap (awayValAlg H) p η) :=
  deRhamMap_comp_square_apply
    (IsScalarTower.toAlgHom GenericField
      (ProjSecAway (projZeroEquiv GenericField 5) H) (EulerChartBase H hH i))
    (eulerChartBaseToCone H hH i) (awayValAlg H)
    (IsScalarTower.toAlgHom GenericField (Localization.Away H) (EulerChartCone H hH i))
    (AlgHom.ext (eulerChartBaseToCone_algebraMap H hH i)) p η

lemma eulerChart_basic_power_lift (i : Fin 6) (p : ℕ)
    (ω : Euler.basicForms (Euler.awayEulerCoord H) p) :
    ∃ (n : ℕ) (η : deRhamModule GenericField
        (ProjSecAway (projZeroEquiv GenericField 5) H) p),
      deRhamMap (awayValAlg H) p η =
        awayValAlg H (eulerChartEntry H hH i i) ^ n • ω.val := by
  let A₀ := ProjSecAway (projZeroEquiv GenericField 5) H
  let t : A₀ := eulerChartEntry H hH i i
  let fs := deRhamMapA GenericField A₀ (EulerChartBase H hH i) p
  let fc := deRhamMapA GenericField (Localization.Away H) (EulerChartCone H hH i) p
  let : IsLocalizedModule.Away t fs :=
    isLocalizedModule_deRhamModule GenericField A₀ (EulerChartBase H hH i)
      (Submonoid.powers t) p
  let : IsLocalizedModule.Away (awayValAlg H t) fc :=
    isLocalizedModule_deRhamModule GenericField (Localization.Away H) (EulerChartCone H hH i)
      (Submonoid.powers (awayValAlg H t)) p
  exact module_power_lift_of_away_surj (awayValAlg H).toRingHom t
    (deRhamMap (awayValAlg H) p) (deRhamMap_smul (awayValAlg H) p) fs fc
    (deRhamMap (eulerChartBaseToCone H hH i) p)
    (fun r ξ ↦
      (congrArg (deRhamMap (eulerChartBaseToCone H hH i) p)
        (algebraMap_smul (EulerChartBase H hH i) r ξ).symm).trans
        ((deRhamMap_smul (eulerChartBaseToCone H hH i) p
          (algebraMap A₀ (EulerChartBase H hH i) r) ξ).trans
          ((congrArg (fun x : EulerChartCone H hH i ↦
            x • deRhamMap (eulerChartBaseToCone H hH i) p ξ)
            (eulerChartBaseToCone_algebraMap H hH i r)).trans
            (algebraMap_smul (EulerChartCone H hH i) (awayValAlg H r) _))))
    (eulerChart_forms_square H hH i p) ω.val
    (eulerChart_basic_forms_surjective H hH i p (eulerChartBasicMap H hH i p ω))

include hH in
/-- Every basic cone form descends to the homogeneous degree-zero ring. -/
theorem away_basic_forms_surjective (p : ℕ)
    (ω : Euler.basicForms (Euler.awayEulerCoord H) p) :
    ∃ η : deRhamModule GenericField (ProjSecAway (projZeroEquiv GenericField 5) H) p,
      deRhamMap (awayValAlg H) p η = ω.val :=
  deRham_preimage_of_local_power (awayValAlg H)
    (fun i : Fin 6 ↦ eulerChartEntry H hH i i) (eulerChartEntry_sum H hH) p ω.val
      (fun i ↦ eulerChart_basic_power_lift H hH i p ω)

/-- The affine-to-Euler comparison is bijective in every nonnegative cochain degree. -/
theorem awayAffineToEulerChain_f_bijective (p : ℕ) :
    Function.Bijective ((awayAffineToEulerChain H hH).f (Int.ofNat p)) := by
  refine ⟨awayAffineToEulerChain_f_injective H hH p, ?_⟩
  intro ω
  obtain ⟨η, hη⟩ := away_basic_forms_surjective H hH p ω
  exact ⟨η, Subtype.ext hη⟩

end HomogeneousBasicDescent

/-- Descent identifies the affine de Rham complex with the basic Euler complex. -/
theorem awayAffineToEulerChain_isQuasiIso (H : GenericSpatialPoly) {d : ℕ}
    (hH : H.IsHomogeneous (d + 1)) : (awayAffineToEulerChain H hH).IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro n
  cases n with
  | ofNat p => exact awayAffineToEulerChain_f_bijective H hH p
  | negSucc p =>
    change Function.Bijective (fun x : PUnit ↦ (x : PUnit))
    exact Function.bijective_id

lemma isQuasiIso_transport {A B C : KComplex GenericField} (h : B = C)
    (f : KChainMap A B) (hf : f.IsQuasiIso) : (h ▸ f).IsQuasiIso := by
  subst C
  exact hf

lemma mapH_of_commuting_square {A B C D : KComplex GenericField}
    (f : KChainMap A C) (g : KChainMap B D) (u : KChainMap A B) (v : KChainMap C D)
    (hc : v.comp f = g.comp u) (n : ℤ) (x : A.H n) :
    v.mapH n (f.mapH n x) = g.mapH n (u.mapH n x) :=
  (LinearMap.congr_fun (KChainMap.mapH_comp v f n) x).symm.trans
    ((congrArg (fun q ↦ q.mapH n x) hc).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp g u n) x))

theorem complementAffineToEulerChain_isQuasiIso :
    complementAffineToEulerChain.IsQuasiIso := by
  exact isQuasiIso_transport
    (show Euler.basicComplex (Euler.awayEulerCoord genericF) = Euler.eulerComplex from
      congrArg Euler.basicComplex Euler.awayEulerCoord_genericF)
    (awayAffineToEulerChain genericF Euler.genericF_homogeneous)
    (awayAffineToEulerChain_isQuasiIso genericF Euler.genericF_homogeneous)

theorem doubleComplementAffineToEulerChain_isQuasiIso :
    doubleComplementAffineToEulerChain.IsQuasiIso := by
  have h := Euler.genericF_homogeneous.mul supportDegree_homogeneous
  have hd : 6 + supportDegree = (5 + supportDegree) + 1 := by omega
  rw [hd] at h
  exact awayAffineToEulerChain_isQuasiIso _ h

/-- The comparison for the actual hypersurface complement on fifth cohomology. -/
def eulerU5Equiv : H_dR sU hU 5 ≃ₗ[GenericField] Euler.eulerComplex.H 5 :=
  (complementDeRhamEquiv 5).symm.trans
    (complementAffineToEulerChain_isQuasiIso.equiv 5)

/-- The comparison after removing the support divisor. -/
def eulerUOpen5Equiv : H_dR sUOpen hUOpen 5 ≃ₗ[GenericField]
    (Euler.eulerComplexAway QcrSupportDivisor.supportDivisorPoly).H 5 :=
  (doubleComplementDeRhamEquiv 5).symm.trans
    (doubleComplementAffineToEulerChain_isQuasiIso.equiv 5)

/-- The 33 sextic frame classes transported through affine descent and residue. -/
def alphaFrame_HdR (a : Fin 33) : H_dR sX hX 4 :=
  residueX (eulerU5Equiv.symm (alphaFrameEuler a))

/-- The class corresponding to the numerator `X₀³Y₀³`. -/
def alphaA_HdR : H_dR sX hX 4 := alphaFrame_HdR ⟨28, by decide⟩

lemma eulerU5Equiv_apply (z : H_dR sU hU 5) :
    eulerU5Equiv z = complementToEuler 5 z := rfl

lemma eulerUOpen5Equiv_apply (z : H_dR sUOpen hUOpen 5) :
    eulerUOpen5Equiv z = doubleComplementToEuler 5 z := rfl

section AffineNaturality

variable {A B : Type} [CommRing A] [CommRing B]
  [Algebra GenericField A] [Algebra GenericField B]
  {X Y : Scheme} [IsAffine X] [IsAffine Y]
  {sX' : X ⟶ Spec (CommRingCat.of GenericField)}
  {sY' : Y ⟶ Spec (CommRingCat.of GenericField)}
  {f : X ⟶ Y}

private lemma mapH_of_commuting_square_K {K : Type} [Field K] {A B C D : KComplex K}
    (f : KChainMap A C) (g : KChainMap B D) (u : KChainMap A B) (v : KChainMap C D)
    (hc : v.comp f = g.comp u) (n : ℤ) (x : A.H n) :
    v.mapH n (f.mapH n x) = g.mapH n (u.mapH n x) :=
  (LinearMap.congr_fun (KChainMap.mapH_comp v f n) x).symm.trans
    ((congrArg (fun q ↦ q.mapH n x) hc).trans
      (LinearMap.congr_fun (KChainMap.mapH_comp g u n) x))

private lemma affineDeRhamEquiv_natural_field {K : Type} [Field K]
    {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {X Y : Scheme} [IsAffine X] [IsAffine Y]
    {sX' : X ⟶ Spec (CommRingCat.of K)} {sY' : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY' = sX')
    (hx : Nonempty (FinAffineCover X)) (hy : Nonempty (FinAffineCover Y))
    (ex : B ≃ₐ[K] Sec sX' ⊤) (ey : A ≃ₐ[K] Sec sY' ⊤) (r : A →ₐ[K] B)
    (hsq : (secPullback hf (le_preimage_top f ⊤)).comp ey.toAlgHom = ex.toAlgHom.comp r)
    (n : ℤ) (z : (deRhamComplex K A).H n) :
    H_dR_pullback hf hx hy n (H_dR_of_isAffine sY' hy n (deRhamComplexEquiv ey n z)) =
      H_dR_of_isAffine sX' hx n
        (deRhamComplexEquiv ex n ((QcrHypersurfaceResidue.deRhamComplexMap r).mapH n z)) := by
  rw [H_dR_of_isAffine_natural]
  apply congrArg (H_dR_of_isAffine sX' hx n)
  exact (mapH_of_commuting_square_K
    (QcrHypersurfaceResidue.deRhamComplexMap r)
    (QcrHypersurfaceResidue.deRhamComplexMap (secPullback hf (le_preimage_top f ⊤)))
    (QcrHypersurfaceResidue.deRhamComplexMap ey.toAlgHom)
    (QcrHypersurfaceResidue.deRhamComplexMap ex.toAlgHom)
    ((QcrHypersurfaceResidue.deRhamComplexMap_comp _ _).symm.trans
      ((congrArg QcrHypersurfaceResidue.deRhamComplexMap hsq.symm).trans
        (QcrHypersurfaceResidue.deRhamComplexMap_comp _ _))) n z).symm

lemma affineDeRhamEquiv_natural (hf : f ≫ sY' = sX')
    (hx : Nonempty (FinAffineCover X)) (hy : Nonempty (FinAffineCover Y))
    (ex : B ≃ₐ[GenericField] Sec sX' ⊤) (ey : A ≃ₐ[GenericField] Sec sY' ⊤)
    (r : A →ₐ[GenericField] B)
    (hsq : (secPullback hf (le_preimage_top f ⊤)).comp ey.toAlgHom =
      ex.toAlgHom.comp r) (n : ℤ)
    (exH : (deRhamComplex GenericField B).H n ≃ₗ[GenericField] H_dR sX' hx n)
    (eyH : (deRhamComplex GenericField A).H n ≃ₗ[GenericField] H_dR sY' hy n)
    (hexH : exH = (deRhamComplexEquiv ex n).trans (H_dR_of_isAffine sX' hx n))
    (heyH : eyH = (deRhamComplexEquiv ey n).trans (H_dR_of_isAffine sY' hy n))
    (z : (deRhamComplex GenericField A).H n) :
    H_dR_pullback hf hx hy n (eyH z) =
      exH ((QcrHypersurfaceResidue.deRhamComplexMap r).mapH n z) := by
  subst exH
  subst eyH
  have h1 := h_dR_pullback_commRing_heq (K := GenericField) genericField_commRing_eq
    (sX₁ := sX') (sY₁ := sY') (sX₂ := sX') (sY₂ := sY') HEq.rfl HEq.rfl
    hf hf hx hy n
    (H_dR_of_isAffine sY' hy n (deRhamComplexEquiv ey n z))
    (H_dR_of_isAffine sY' hy n (deRhamComplexEquiv ey n z)) HEq.rfl
  exact (eq_of_heq h1).trans
    (affineDeRhamEquiv_natural_field (K := GenericField) hf hx hy ex ey r hsq n z)

end AffineNaturality

lemma presheaf_maps_comp_eq {Y : Scheme} {U₁ U₂ U₃ U₄ : Y.Opens}
    (f : Opposite.op U₁ ⟶ Opposite.op U₂) (g : Opposite.op U₂ ⟶ Opposite.op U₄)
    (f' : Opposite.op U₁ ⟶ Opposite.op U₃) (g' : Opposite.op U₃ ⟶ Opposite.op U₄) :
    Y.presheaf.map f ≫ Y.presheaf.map g = Y.presheaf.map f' ≫ Y.presheaf.map g' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg Y.presheaf.map (Subsingleton.elim _ _)

lemma secTopOpenEquiv_restrict {Y : Scheme} (s : Y ⟶ Spec (CommRingCat.of GenericField))
    {U V : Y.Opens} (h : V ≤ U) (a : Sec (U.ι ≫ s) ⊤) :
    secTopOpenEquiv s V
      (secPullback (f := Y.homOfLE h)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (le_preimage_top (Y.homOfLE h) ⊤) a) =
      secRes s h (secTopOpenEquiv s U a) := by
  change ((Y.homOfLE h).appLE ⊤ ⊤ _ ≫ V.topIso.hom).hom a =
    (U.topIso.hom ≫ Y.presheaf.map (homOfLE h).op).hom a
  rw [Scheme.homOfLE_appLE]
  change (Y.presheaf.map _ ≫ Y.presheaf.map _).hom a =
    (Y.presheaf.map _ ≫ Y.presheaf.map _).hom a
  exact congrArg (fun ψ : Γ(Y, U.ι ''ᵁ ⊤) ⟶ Γ(Y, V) ↦ ψ.hom a)
    (presheaf_maps_comp_eq (Y := Y)
      (homOfLE (Y.ι_image_homOfLE_le_ι_image h ⊤)).op
      (eqToIso (Scheme.Opens.ι_image_top V).symm).op.hom
      (eqToIso (Scheme.Opens.ι_image_top U).symm).op.hom (homOfLE h).op)

private lemma projSectionsEquiv_restriction_aux
    {m₁ m₂ : ℕ} {T₁ T₂ : GenericSpatialPoly}
    (hT₁ : T₁.IsHomogeneous m₁) (hm₁ : 0 < m₁) (hT₂ : T₂.IsHomogeneous m₂)
    (hprod : genericF * QcrSupportDivisor.supportDivisorPoly = T₁ * T₂)
    (hle : doubleComplementOpen ≤ projOpenH GenericField 5 T₁)
    (e₁ : ProjSecAway (projZeroEquiv GenericField 5) T₁ ≃ₐ[GenericField]
      Sec ((projOpenH GenericField 5 T₁).ι ≫ sProjSpace GenericField 5) ⊤)
    (he₁ : ∀ z, secTopOpenEquiv (sProjSpace GenericField 5) (projOpenH GenericField 5 T₁) (e₁ z) =
      projBasicOpenSecEquiv (projZeroEquiv GenericField 5) hT₁ hm₁ z)
    (z : ProjSecAway (projZeroEquiv GenericField 5) T₁) :
    secPullback (f := (ProjSpace GenericField 5).homOfLE hle)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
      (le_preimage_top ((ProjSpace GenericField 5).homOfLE hle) ⊤) (e₁ z) =
      doubleComplementSectionsEquiv
        (projAwayMapAlg (projZeroEquiv GenericField 5) hT₂ hprod z) := by
  apply (secTopOpenEquiv (sProjSpace GenericField 5) doubleComplementOpen).injective
  have hres := (secTopOpenEquiv_restrict (sProjSpace GenericField 5) hle (e₁ z)).trans
    (congrArg (secRes (sProjSpace GenericField 5) hle) (he₁ z))
  exact hres.trans ((projBasicOpenSecEquiv_res (projZeroEquiv GenericField 5)
    hT₁ hm₁ hT₂ hprod hle z).trans
    ((secTopOpenEquiv (sProjSpace GenericField 5) doubleComplementOpen).apply_symm_apply _).symm)

lemma complementSectionsEquiv_restriction :
    (secPullback jUOpen_comp_sU (le_preimage_top jUOpen ⊤)).comp
        complementSectionsEquiv.toAlgHom =
      doubleComplementSectionsEquiv.toAlgHom.comp complementRestrictionAlg :=
  AlgHom.ext fun z ↦
    projSectionsEquiv_restriction_aux Euler.genericF_homogeneous (by decide : 0 < 6)
      supportDegree_homogeneous rfl (doubleComplementOpen_eq.le.trans inf_le_left)
      complementSectionsEquiv
      (fun _ ↦ (secTopOpenEquiv (sProjSpace GenericField 5) complementOpen).apply_symm_apply _) z

lemma complementDeRhamEquiv_restriction (n : ℤ)
    (z : (deRhamComplex GenericField complementRing).H n) :
    H_dR_pullback jUOpen_comp_sU hUOpen hU n (complementDeRhamEquiv n z) =
      doubleComplementDeRhamEquiv n
        ((QcrHypersurfaceResidue.deRhamComplexMap complementRestrictionAlg).mapH n z) := by
  exact affineDeRhamEquiv_natural (A := complementRing) (B := doubleComplementRing)
    (X := U_open) (Y := U_X) (sX' := sUOpen) (sY' := sU) (f := jUOpen)
    jUOpen_comp_sU hUOpen hU
    doubleComplementSectionsEquiv complementSectionsEquiv complementRestrictionAlg
      complementSectionsEquiv_restriction n (doubleComplementDeRhamEquiv n)
      (complementDeRhamEquiv n) rfl rfl z

private lemma equiv_square_of_surj {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    (e₁ : A₁ → B₁) (e₁s : B₁ → A₁) (h₁ : ∀ x, e₁s (e₁ x) = x) (hs₁ : Function.Surjective e₁)
    (e₂ : A₂ → B₂) (e₂s : B₂ → A₂) (h₂ : ∀ x, e₂s (e₂ x) = x)
    (q₁ : A₁ → C₁) (q₂ : A₂ → C₂) (u : A₁ → A₂) (f : B₁ → B₂) (g : C₁ → C₂)
    (hfe : ∀ x, f (e₁ x) = e₂ (u x)) (hq : ∀ x, q₂ (u x) = g (q₁ x)) (z : B₁) :
    q₂ (e₂s (f z)) = g (q₁ (e₁s z)) := by
  obtain ⟨x, rfl⟩ := hs₁ z
  rw [hfe x, h₂, h₁, hq x]

/-- Affine descent identifies geometric restriction with Euler localization. -/
theorem eulerU5Equiv_restriction (z : H_dR sU hU 5) :
    eulerUOpen5Equiv (H_dR_pullback jUOpen_comp_sU hUOpen hU 5 z) =
      resAway QcrSupportDivisor.supportDivisorPoly (eulerU5Equiv z) :=
  equiv_square_of_surj
    (complementDeRhamEquiv 5) (complementDeRhamEquiv 5).symm
    (complementDeRhamEquiv 5).symm_apply_apply (complementDeRhamEquiv 5).surjective
    (doubleComplementDeRhamEquiv 5) (doubleComplementDeRhamEquiv 5).symm
    (doubleComplementDeRhamEquiv 5).symm_apply_apply
    (complementAffineToEulerChain.mapH 5) (doubleComplementAffineToEulerChain.mapH 5)
    ((QcrHypersurfaceResidue.deRhamComplexMap complementRestrictionAlg).mapH 5)
    (H_dR_pullback jUOpen_comp_sU hUOpen hU 5)
    ((Euler.resAwayChain QcrSupportDivisor.supportDivisorPoly).mapH 5)
    (complementDeRhamEquiv_restriction 5)
    (mapH_of_commuting_square
      (QcrHypersurfaceResidue.deRhamComplexMap complementRestrictionAlg)
      (Euler.resAwayChain QcrSupportDivisor.supportDivisorPoly)
      complementAffineToEulerChain doubleComplementAffineToEulerChain
      affineToEulerChain_restriction 5) z

abbrev supportRing := ProjSecAway (projZeroEquiv GenericField 5)
  QcrSupportDivisor.supportDivisorPoly

def supportSectionsEquiv : supportRing ≃ₐ[GenericField] Sec sP5Open ⊤ :=
  (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
    supportDegree_homogeneous supportDegree_pos).trans
      (secTopOpenEquiv (sProjSpace GenericField 5) supportOpen).symm

def supportDeRhamEquiv (n : ℤ) :
    (deRhamComplex GenericField supportRing).H n ≃ₗ[GenericField]
      H_dR sP5Open hP5Open n :=
  (deRhamComplexEquiv supportSectionsEquiv n).trans
    (H_dR_of_isAffine sP5Open hP5Open n)

def supportAffineToEulerChain :
    KChainMap (deRhamComplex GenericField supportRing)
      (Euler.eulerComplexRegular QcrSupportDivisor.supportDivisorPoly) :=
  awayAffineToEulerChain _ supportDegree_homogeneous

lemma supportAffineToEulerChain_isQuasiIso : supportAffineToEulerChain.IsQuasiIso := by
  have hd : supportDegree = (supportDegree - 1) + 1 := by
    have := supportDegree_pos
    omega
  have h := supportDegree_homogeneous
  rw [hd] at h
  exact awayAffineToEulerChain_isQuasiIso _ h

def eulerP5Open5Equiv : H_dR sP5Open hP5Open 5 ≃ₗ[GenericField]
    (Euler.eulerComplexRegular QcrSupportDivisor.supportDivisorPoly).H 5 :=
  (supportDeRhamEquiv 5).symm.trans (supportAffineToEulerChain_isQuasiIso.equiv 5)

def supportRestrictionAlg : supportRing →ₐ[GenericField] doubleComplementRing :=
  projAwayMapAlg (projZeroEquiv GenericField 5) Euler.genericF_homogeneous
    (mul_comm _ _)

lemma supportSectionsEquiv_restriction :
    (secPullback jUOpenAmbient_comp_sP5Open (le_preimage_top jUOpenAmbient ⊤)).comp
        supportSectionsEquiv.toAlgHom =
      doubleComplementSectionsEquiv.toAlgHom.comp supportRestrictionAlg :=
  AlgHom.ext fun z ↦
    projSectionsEquiv_restriction_aux supportDegree_homogeneous supportDegree_pos
      Euler.genericF_homogeneous (mul_comm _ _) (doubleComplementOpen_eq.le.trans inf_le_right)
      supportSectionsEquiv
      (fun _ ↦ (secTopOpenEquiv (sProjSpace GenericField 5) supportOpen).apply_symm_apply _) z

lemma awayValAlg_supportRestriction (x : supportRing) :
    awayValAlg (genericF * QcrSupportDivisor.supportDivisorPoly) (supportRestrictionAlg x) =
      Euler.regToAwayAlg QcrSupportDivisor.supportDivisorPoly
        (awayValAlg QcrSupportDivisor.supportDivisorPoly x) := by
  exact HomogeneousLocalization.val_awayMap (ProjGrad GenericField 5)
    Euler.genericF_homogeneous (mul_comm _ _) x

private lemma deRham_basicComplex_chain_square
    {K R₁ R₂ A₁ A₂ : Type} [Field K]
    [CommRing R₁] [CommRing R₂] [CommRing A₁] [CommRing A₂]
    [Algebra K R₁] [Algebra K R₂] [Algebra K A₁] [Algebra K A₂]
    (a : R₁ →ₐ[K] R₂) (l : A₁ →ₐ[K] A₂)
    (v₁ : R₁ →ₐ[K] A₁) (v₂ : R₂ →ₐ[K] A₂)
    (hsq : v₂.comp a = l.comp v₁)
    (E₁ : KaehlerDifferential K A₁ →ₗ[A₁] A₁) (E₂ : KaehlerDifferential K A₂ →ₗ[A₂] A₂)
    (hl : ∀ ω, E₂ (kaehlerMap l ω) = l (E₁ ω))
    (c₁ : KChainMap (deRhamComplex K R₁) (Euler.basicComplex E₁))
    (c₂ : KChainMap (deRhamComplex K R₂) (Euler.basicComplex E₂))
    (hc₁ : ∀ (p : ℕ) (ω : deRhamModule K R₁ p),
      (c₁.f (Int.ofNat p) ω : Euler.basicForms E₁ p).val = deRhamMap v₁ p ω)
    (hc₂ : ∀ (p : ℕ) (ω : deRhamModule K R₂ p),
      (c₂.f (Int.ofNat p) ω : Euler.basicForms E₂ p).val = deRhamMap v₂ p ω) :
    c₂.comp (QcrHypersurfaceResidue.deRhamComplexMap a) =
      (Euler.basicComplexMap l E₁ E₂ hl).comp c₁ := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat p =>
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    exact (hc₂ p _).trans ((deRhamMap_comp_square_apply a v₂ v₁ l hsq p ω).trans
      (congrArg (deRhamMap l p) (hc₁ p ω).symm))
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

lemma supportAffineToEulerChain_restriction :
    doubleComplementAffineToEulerChain.comp
        (QcrHypersurfaceResidue.deRhamComplexMap supportRestrictionAlg) =
      (Euler.regToAwayChain QcrSupportDivisor.supportDivisorPoly).comp
        supportAffineToEulerChain :=
  deRham_basicComplex_chain_square supportRestrictionAlg
    (Euler.regToAwayAlg QcrSupportDivisor.supportDivisorPoly)
    (awayValAlg QcrSupportDivisor.supportDivisorPoly)
    (awayValAlg (genericF * QcrSupportDivisor.supportDivisorPoly))
    (AlgHom.ext awayValAlg_supportRestriction)
    _ _ _ supportAffineToEulerChain doubleComplementAffineToEulerChain
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

lemma supportDeRhamEquiv_restriction (n : ℤ)
    (z : (deRhamComplex GenericField supportRing).H n) :
    H_dR_pullback jUOpenAmbient_comp_sP5Open hUOpen hP5Open n
        (supportDeRhamEquiv n z) =
      doubleComplementDeRhamEquiv n
        ((QcrHypersurfaceResidue.deRhamComplexMap supportRestrictionAlg).mapH n z) := by
  exact affineDeRhamEquiv_natural (A := supportRing) (B := doubleComplementRing)
    (X := U_open) (Y := P5_open) (sX' := sUOpen) (sY' := sP5Open)
    (f := jUOpenAmbient) jUOpenAmbient_comp_sP5Open hUOpen hP5Open
    doubleComplementSectionsEquiv supportSectionsEquiv supportRestrictionAlg
      supportSectionsEquiv_restriction n (doubleComplementDeRhamEquiv n)
      (supportDeRhamEquiv n) rfl rfl z

theorem eulerP5Open5Equiv_restriction (z : H_dR sP5Open hP5Open 5) :
    eulerUOpen5Equiv
        (H_dR_pullback jUOpenAmbient_comp_sP5Open hUOpen hP5Open 5 z) =
      regToAway QcrSupportDivisor.supportDivisorPoly (eulerP5Open5Equiv z) :=
  equiv_square_of_surj
    (supportDeRhamEquiv 5) (supportDeRhamEquiv 5).symm
    (supportDeRhamEquiv 5).symm_apply_apply (supportDeRhamEquiv 5).surjective
    (doubleComplementDeRhamEquiv 5) (doubleComplementDeRhamEquiv 5).symm
    (doubleComplementDeRhamEquiv 5).symm_apply_apply
    (supportAffineToEulerChain.mapH 5) (doubleComplementAffineToEulerChain.mapH 5)
    ((QcrHypersurfaceResidue.deRhamComplexMap supportRestrictionAlg).mapH 5)
    (H_dR_pullback jUOpenAmbient_comp_sP5Open hUOpen hP5Open 5)
    ((Euler.regToAwayChain QcrSupportDivisor.supportDivisorPoly).mapH 5)
    (supportDeRhamEquiv_restriction 5)
    (mapH_of_commuting_square
      (QcrHypersurfaceResidue.deRhamComplexMap supportRestrictionAlg)
      (Euler.regToAwayChain QcrSupportDivisor.supportDivisorPoly)
      supportAffineToEulerChain doubleComplementAffineToEulerChain
      supportAffineToEulerChain_restriction 5) z

def projAwayChange {T S : GenericSpatialPoly} (h : T = S) :
    ProjSecAway (projZeroEquiv GenericField 5) T ≃ₐ[GenericField]
      ProjSecAway (projZeroEquiv GenericField 5) S := by
  subst S
  exact AlgEquiv.refl

lemma projBasicOpenSecEquiv_map_eq
    (φ : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5)
    (hφ : HomogeneousIdeal.irrelevant (ProjGrad GenericField 5) ≤
      (HomogeneousIdeal.irrelevant (ProjGrad GenericField 5)).map φ)
    (hφe : ∀ r : GenericField, φ (projZeroEquiv GenericField 5 r : GenericSpatialPoly) =
      (projZeroEquiv GenericField 5 r : GenericSpatialPoly))
    (fM : ProjSpace GenericField 5 ⟶ ProjSpace GenericField 5)
    (hfm : Proj.map φ hφ = fM)
    (hs : fM ≫ sProj (projZeroEquiv GenericField 5) =
      sProj (projZeroEquiv GenericField 5))
    {m : ℕ} {T S : GenericSpatialPoly} (hT : T.IsHomogeneous m)
    (hS : S.IsHomogeneous m) (hm : 0 < m) (hTS : φ T = S)
    (hle : projOpenH GenericField 5 S ≤ fM ⁻¹ᵁ projOpenH GenericField 5 T)
    (eT : ProjSecAway (projZeroEquiv GenericField 5) T ≃ₐ[GenericField]
      Sec (sProj (projZeroEquiv GenericField 5)) (projOpenH GenericField 5 T))
    (eS : ProjSecAway (projZeroEquiv GenericField 5) S ≃ₐ[GenericField]
      Sec (sProj (projZeroEquiv GenericField 5)) (projOpenH GenericField 5 S))
    (heT : eT = projBasicOpenSecEquiv (projZeroEquiv GenericField 5) hT hm)
    (heS : eS = projBasicOpenSecEquiv (projZeroEquiv GenericField 5) hS hm)
    (a : ProjSecAway (projZeroEquiv GenericField 5) T →ₐ[GenericField]
      ProjSecAway (projZeroEquiv GenericField 5) S)
    (ha : a = (projAwayChange hTS).toAlgHom.comp
      (projAwayMapGraded (projZeroEquiv GenericField 5)
        (projZeroEquiv GenericField 5) φ hφe T)) :
    (secPullback hs hle).comp eT.toAlgHom = eS.toAlgHom.comp a := by
  subst eT
  subst eS
  subst a
  subst fM
  subst S
  ext z
  exact projBasicOpenSecEquiv_map (projZeroEquiv GenericField 5)
    (projZeroEquiv GenericField 5) φ hφ hφe hs hT hm hle z

lemma H_gradedAction_apply (g : Symmetry.H) (P : GenericSpatialPoly) :
    H_gradedAction g P = Symmetry.polynomialAction g P :=
  AlgHom.congr_fun (signedPermPoly_eq_polynomialAction g) P

lemma H_gradedAction_coeff (g : Symmetry.H) (r : GenericField) :
    H_gradedAction g (projZeroEquiv GenericField 5 r : GenericSpatialPoly) =
      (projZeroEquiv GenericField 5 r : GenericSpatialPoly) := by
  change H_gradedAction g (MvPolynomial.C r) = MvPolynomial.C r
  rw [H_gradedAction_apply, Symmetry.polynomialAction_C]

lemma H_gradedAction_genericF (g : Symmetry.H) : H_gradedAction g genericF = genericF :=
  (H_gradedAction_apply g genericF).trans (Symmetry.polynomialAction_genericF g)

def complementActionAlg (g : Symmetry.H) : complementRing →ₐ[GenericField] complementRing :=
  (projAwayChange (H_gradedAction_genericF g)).toAlgHom.comp
    (projAwayMapGraded (projZeroEquiv GenericField 5) (projZeroEquiv GenericField 5)
      (H_gradedAction g) (H_gradedAction_coeff g) genericF)

lemma secTopOpenEquiv_action {Y : Scheme} (s : Y ⟶ Spec (CommRingCat.of GenericField))
    {f : Y ⟶ Y} (hf : f ≫ s = s) (U : Y.Opens) (hU : U ≤ f ⁻¹ᵁ U)
    {v : U.toScheme ⟶ U.toScheme} (hv : v ≫ U.ι = U.ι ≫ f)
    (hvs : v ≫ (U.ι ≫ s) = U.ι ≫ s) (a : Sec (U.ι ≫ s) ⊤) :
    secTopOpenEquiv s U (secPullback hvs (le_preimage_top v ⊤) a) =
      secPullback hf hU (secTopOpenEquiv s U a) := by
  have hv' : v = f.resLE U U hU := by
    apply (cancel_mono U.ι).mp
    exact hv.trans (Scheme.Hom.resLE_comp_ι f hU).symm
  change (v.appLE ⊤ ⊤ _ ≫ U.topIso.hom).hom a =
    (U.topIso.hom ≫ f.appLE U U hU).hom a
  have ht : v.appLE ⊤ ⊤ (le_preimage_top v ⊤) = v.app ⊤ := by
    exact (Scheme.Hom.app_eq_appLE v (U := ⊤)).symm
  rw [ht, hv', Scheme.Hom.resLE_app_top]
  have hh : (U.topIso.hom ≫ f.appLE U U hU ≫ U.topIso.inv) ≫ U.topIso.hom =
      U.topIso.hom ≫ f.appLE U U hU := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun ψ : Γ(U.toScheme, ⊤) ⟶ Γ(Y, U) ↦ ψ.hom a) hh

lemma affineOpenSections_action {Y : Scheme}
    (s : Y ⟶ Spec (CommRingCat.of GenericField))
    {f : Y ⟶ Y} (hf : f ≫ s = s) (U : Y.Opens) (hU : U ≤ f ⁻¹ᵁ U)
    {v : U.toScheme ⟶ U.toScheme} (hv : v ≫ U.ι = U.ι ≫ f)
    (hvs : v ≫ (U.ι ≫ s) = U.ι ≫ s)
    {A : Type} [CommRing A] [Algebra GenericField A]
    (e : A ≃ₐ[GenericField] Sec (U.ι ≫ s) ⊤)
    (eU : A ≃ₐ[GenericField] Sec s U)
    (he : e = eU.trans (secTopOpenEquiv s U).symm) (a : A →ₐ[GenericField] A)
    (ha : (secPullback hf hU).comp eU.toAlgHom = eU.toAlgHom.comp a) :
    (secPullback hvs (le_preimage_top v ⊤)).comp e.toAlgHom = e.toAlgHom.comp a := by
  have he' (z : A) : secTopOpenEquiv s U (e z) = eU z := by
    rw [he, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  ext z
  apply (secTopOpenEquiv s U).injective
  exact (secTopOpenEquiv_action s hf U hU hv hvs (e z)).trans
    ((congrArg (secPullback hf hU) (he' z)).trans
      ((AlgHom.congr_fun ha z).trans ((he' (a z)).symm)))

lemma complementSectionsEquiv_action (g : Symmetry.H) :
    (secPullback (H_U_Action_comp_sU g) (le_preimage_top (H_U_Action g) ⊤)).comp
        complementSectionsEquiv.toAlgHom =
      complementSectionsEquiv.toAlgHom.comp (complementActionAlg g) := by
  apply affineOpenSections_action (sProjSpace GenericField 5)
    (H_projAction_comp_sP5 g) complementOpen (H_projAction_preimage_complement g).ge
    (H_U_Action_jU g) (H_U_Action_comp_sU g) complementSectionsEquiv
    (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
      Euler.genericF_homogeneous (by decide : 0 < 6)) rfl (complementActionAlg g)
  exact projBasicOpenSecEquiv_map_eq (H_gradedAction g)
    (irrelevant_le_map_of_graded_surj _
      (signedPermGraded_surjective GenericField 5 (H_coordPerm g) (H_coordSign g)))
    (H_gradedAction_coeff g) (H_projAction g) rfl (H_projAction_comp_sP5 g)
    Euler.genericF_homogeneous Euler.genericF_homogeneous (by decide : 0 < 6)
    (H_gradedAction_genericF g) (H_projAction_preimage_complement g).ge
    (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
      Euler.genericF_homogeneous (by decide : 0 < 6))
    (projBasicOpenSecEquiv (projZeroEquiv GenericField 5)
      Euler.genericF_homogeneous (by decide : 0 < 6))
    rfl rfl (complementActionAlg g) rfl

lemma projAwayChange_mk {T S : GenericSpatialPoly} {d : ℕ} (h : T = S)
    (hT : T.IsHomogeneous d) (hS : S.IsHomogeneous d) (n : ℕ)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous (n • d)) :
    projAwayChange h (ProjSecAway.mk (projZeroEquiv GenericField 5) hT n P hP) =
      ProjSecAway.mk (projZeroEquiv GenericField 5) hS n P hP := by
  subst S
  rfl

lemma projAwayMapChange_mk
    (φ : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5)
    (hφe : ∀ r : GenericField, φ (projZeroEquiv GenericField 5 r : GenericSpatialPoly) =
      (projZeroEquiv GenericField 5 r : GenericSpatialPoly))
    {T S : GenericSpatialPoly} {d : ℕ}
    (hT : T.IsHomogeneous d) (hS : S.IsHomogeneous d) (hTS : φ T = S)
    (a : ProjSecAway (projZeroEquiv GenericField 5) T →ₐ[GenericField]
      ProjSecAway (projZeroEquiv GenericField 5) S)
    (ha : a = (projAwayChange hTS).toAlgHom.comp
      (projAwayMapGraded (projZeroEquiv GenericField 5)
        (projZeroEquiv GenericField 5) φ hφe T))
    (n : ℕ) (P : GenericSpatialPoly) (hP : P.IsHomogeneous (n • d)) :
    a (ProjSecAway.mk (projZeroEquiv GenericField 5) hT n P hP) =
      ProjSecAway.mk (projZeroEquiv GenericField 5) hS n (φ P) (φ.map_mem hP) := by
  subst a
  change projAwayChange hTS
    (HomogeneousLocalization.Away.map φ T
      (HomogeneousLocalization.Away.mk (ProjGrad GenericField 5)
        hT n P hP)) = _
  exact (congrArg (projAwayChange hTS)
    (HomogeneousLocalization.Away.map_mk φ T hT n P hP)).trans
    (projAwayChange_mk hTS _ _ n _ _)

lemma complementActionAlg_mk (g : Symmetry.H) (n : ℕ) (P : GenericSpatialPoly)
    (hP : P.IsHomogeneous (n • 6)) :
    complementActionAlg g
        (ProjSecAway.mk (projZeroEquiv GenericField 5) Euler.genericF_homogeneous n P hP) =
      ProjSecAway.mk (projZeroEquiv GenericField 5) Euler.genericF_homogeneous n
        (H_gradedAction g P) ((H_gradedAction g).map_mem hP) :=
  projAwayMapChange_mk (H_gradedAction g) (H_gradedAction_coeff g)
    Euler.genericF_homogeneous Euler.genericF_homogeneous (H_gradedAction_genericF g)
    (complementActionAlg g) rfl n P hP

lemma awayValAlg_map_natural {H : GenericSpatialPoly} {d : ℕ}
    (hH : H.IsHomogeneous (d + 1))
    (φ : ProjGrad GenericField 5 →+*ᵍ ProjGrad GenericField 5) (hφ : φ H = H)
    (hφe : ∀ r : GenericField, φ (projZeroEquiv GenericField 5 r : GenericSpatialPoly) =
      (projZeroEquiv GenericField 5 r : GenericSpatialPoly))
    (a : ProjSecAway (projZeroEquiv GenericField 5) H →ₐ[GenericField]
      ProjSecAway (projZeroEquiv GenericField 5) H)
    (ha : a = (projAwayChange hφ).toAlgHom.comp
      (projAwayMapGraded (projZeroEquiv GenericField 5)
        (projZeroEquiv GenericField 5) φ hφe H))
    (l : Localization.Away H →ₐ[GenericField] Localization.Away H)
    (hl : ∀ P : GenericSpatialPoly,
      l (algebraMap GenericSpatialPoly (Localization.Away H) P) =
        algebraMap GenericSpatialPoly (Localization.Away H) (φ P))
    (z : ProjSecAway (projZeroEquiv GenericField 5) H) :
    awayValAlg H (a z) = l (awayValAlg H z) := by
  obtain ⟨n, P, hP, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (ProjGrad GenericField 5) hH z
  refine (congrArg (awayValAlg H)
    (projAwayMapChange_mk φ hφe hH hH hφ a ha n P hP)).trans ?_
  let f : Localization.Away H := algebraMap GenericSpatialPoly _ H
  have hf : IsUnit (f ^ n) := (IsLocalization.Away.algebraMap_isUnit H).pow n
  apply hf.mul_left_inj.mp
  have hspec := homogeneousFraction_spec H hH n P hP
  have hspec' := homogeneousFraction_spec H hH n (φ P) (φ.map_mem hP)
  rw [map_pow] at hspec hspec'
  change _ * f ^ n = _ * f ^ n
  calc
    _ = algebraMap GenericSpatialPoly (Localization.Away H) (φ P) := hspec'
    _ = l (algebraMap GenericSpatialPoly (Localization.Away H) P) := (hl P).symm
    _ = l (awayValAlg H (ProjSecAway.mk (projZeroEquiv GenericField 5)
          hH n P hP) * f ^ n) := congrArg _ hspec.symm
    _ = _ := by
      have hgF : l f = f := (hl H).trans
        (congrArg (algebraMap GenericSpatialPoly (Localization.Away H)) hφ)
      rw [map_mul, map_pow, hgF]
      rfl

lemma localizedAction_graded_polynomial (g : Symmetry.H) (P : GenericSpatialPoly) :
    Symmetry.localizedAction g (algebraMap GenericSpatialPoly (Localization.Away genericF) P) =
      algebraMap GenericSpatialPoly (Localization.Away genericF) (H_gradedAction g P) :=
  (Symmetry.localizedAction_polynomial g P).trans
    (congrArg (algebraMap GenericSpatialPoly (Localization.Away genericF))
      (H_gradedAction_apply g P).symm)

lemma awayValAlg_complementAction (g : Symmetry.H) (z : complementRing) :
    awayValAlg genericF (complementActionAlg g z) =
      Symmetry.localizedAction g (awayValAlg genericF z) :=
  awayValAlg_map_natural Euler.genericF_homogeneous (H_gradedAction g)
    (H_gradedAction_genericF g) (H_gradedAction_coeff g) (complementActionAlg g) rfl
    (Symmetry.localizedAction g) (localizedAction_graded_polynomial g) z

lemma awayAffineToEulerChain_action_of {H : GenericSpatialPoly} {d : ℕ}
    (hH : H.IsHomogeneous d)
    (a : ProjSecAway (projZeroEquiv GenericField 5) H →ₐ[GenericField]
      ProjSecAway (projZeroEquiv GenericField 5) H)
    (l : Localization.Away H →ₐ[GenericField] Localization.Away H)
    (E : KaehlerDifferential GenericField (Localization.Away H) →ₗ[Localization.Away H]
      Localization.Away H) (hE : Euler.awayEulerCoord H = E)
    (hl : ∀ ω, E (kaehlerMap l ω) = l (E ω))
    (D : KComplex GenericField) (hD : D = Euler.basicComplex E)
    (c : KChainMap (deRhamComplex GenericField
      (ProjSecAway (projZeroEquiv GenericField 5) H)) D)
    (hc : HEq c (awayAffineToEulerChain H hH))
    (t : KChainMap D D)
    (ht : HEq t (Euler.basicComplexMap l E E hl))
    (hv : (awayValAlg H).comp a = l.comp (awayValAlg H)) :
    c.comp (QcrHypersurfaceResidue.deRhamComplexMap a) = t.comp c := by
  subst D
  subst E
  have hc' : c = awayAffineToEulerChain H hH := eq_of_heq hc
  subst c
  have ht' : t = Euler.basicComplexMap l (Euler.awayEulerCoord H)
    (Euler.awayEulerCoord H) hl := eq_of_heq ht
  subst t
  exact deRham_basicComplex_chain_square a l (awayValAlg H) (awayValAlg H) hv
    _ _ hl (awayAffineToEulerChain H hH) (awayAffineToEulerChain H hH)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

lemma eq_mpr_heq {A B : Type} (h : A = B) (b : B) : HEq (Eq.mpr h b) b := by
  subst B
  rfl

lemma complementAffineToEulerChain_heq :
    HEq complementAffineToEulerChain
      (awayAffineToEulerChain genericF Euler.genericF_homogeneous) := by
  unfold complementAffineToEulerChain
  exact (eq_mpr_heq _ _).trans (eq_mpr_heq _ _)

lemma actionChain_heq (g : Symmetry.H) : HEq (Symmetry.actionChain g)
    (Euler.basicComplexMap (Symmetry.localizedAction g) Euler.eulerCoord Euler.eulerCoord
      (Symmetry.localizedAction_cotangent g)) := HEq.rfl

/-- Bundle a pointwise square before specializing to large affine presentations. -/
lemma algHom_square_of_pointwise {A B C D : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra GenericField A] [Algebra GenericField B]
    [Algebra GenericField C] [Algebra GenericField D]
    (f : A →ₐ[GenericField] B) (g : C →ₐ[GenericField] D)
    (u : A →ₐ[GenericField] C) (v : B →ₐ[GenericField] D)
    (h : ∀ z, v (f z) = g (u z)) : v.comp f = g.comp u := AlgHom.ext h

lemma complementAction_val_square (g : Symmetry.H) :
    (awayValAlg genericF).comp (complementActionAlg g) =
      (Symmetry.localizedAction g).comp (awayValAlg genericF) :=
  algHom_square_of_pointwise (complementActionAlg g) (Symmetry.localizedAction g)
    (awayValAlg genericF) (awayValAlg genericF) (awayValAlg_complementAction g)

lemma complementAffineToEulerChain_action (g : Symmetry.H) :
    complementAffineToEulerChain.comp
        (QcrHypersurfaceResidue.deRhamComplexMap (complementActionAlg g)) =
      (Symmetry.actionChain g).comp complementAffineToEulerChain :=
  awayAffineToEulerChain_action_of Euler.genericF_homogeneous (complementActionAlg g)
    (Symmetry.localizedAction g) Euler.eulerCoord Euler.awayEulerCoord_genericF
    (Symmetry.localizedAction_cotangent g) Euler.eulerComplex rfl complementAffineToEulerChain
    complementAffineToEulerChain_heq
    (Symmetry.actionChain g) (actionChain_heq g) (complementAction_val_square g)

attribute [local irreducible] Symmetry.actionChain complementAffineToEulerChain

lemma complementDeRhamEquiv_action (g : Symmetry.H) (n : ℤ)
    (z : (deRhamComplex GenericField complementRing).H n) :
    H_U_Rep n g (complementDeRhamEquiv n z) =
      complementDeRhamEquiv n
        ((QcrHypersurfaceResidue.deRhamComplexMap (complementActionAlg g)).mapH n z) := by
  have hn := affineDeRhamEquiv_natural (A := complementRing) (B := complementRing)
    (X := U_X) (Y := U_X) (sX' := sU) (sY' := sU) (f := H_U_Action g)
    (H_U_Action_comp_sU g) hU hU
    complementSectionsEquiv complementSectionsEquiv (complementActionAlg g)
      (complementSectionsEquiv_action g) n (complementDeRhamEquiv n)
      (complementDeRhamEquiv n) rfl rfl z
  exact (LinearMap.congr_fun (H_U_Rep_eq_pullback n g) (complementDeRhamEquiv n z)).trans hn

/-- The Euler comparison intertwines the geometric and localized symmetry actions. -/
theorem eulerU5Equiv_H_equivariant (g : Symmetry.H) (z : H_dR sU hU 5) :
    eulerU5Equiv (H_U_Rep 5 g z) = g • eulerU5Equiv z :=
  equiv_square_of_surj
    (complementDeRhamEquiv 5) (complementDeRhamEquiv 5).symm
    (complementDeRhamEquiv 5).symm_apply_apply (complementDeRhamEquiv 5).surjective
    (complementDeRhamEquiv 5) (complementDeRhamEquiv 5).symm
    (complementDeRhamEquiv 5).symm_apply_apply
    (complementAffineToEulerChain.mapH 5) (complementAffineToEulerChain.mapH 5)
    ((QcrHypersurfaceResidue.deRhamComplexMap (complementActionAlg g)).mapH 5)
    (H_U_Rep 5 g) ((Symmetry.actionChain g).mapH 5)
    (complementDeRhamEquiv_action g 5)
    (fun x ↦ by
      have hn := mapH_of_commuting_square
        (A := deRhamComplex GenericField complementRing) (B := Euler.eulerComplex)
        (C := deRhamComplex GenericField complementRing) (D := Euler.eulerComplex)
        (QcrHypersurfaceResidue.deRhamComplexMap (complementActionAlg g))
        (Symmetry.actionChain g) complementAffineToEulerChain complementAffineToEulerChain
        (complementAffineToEulerChain_action g) 5 x
      with_reducible exact hn) z

theorem eulerU5Equiv_symm_H_equivariant (g : Symmetry.H) (α : Euler.eulerComplex.H 5) :
    H_U_Rep 5 g (eulerU5Equiv.symm α) = eulerU5Equiv.symm (g • α) := by
  apply eulerU5Equiv.injective
  rw [eulerU5Equiv_H_equivariant, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Every member of the geometric sextic frame has the required character. -/
theorem alphaFrame_HdR_mem_chi (a : Fin 33) : alphaFrame_HdR a ∈ H4XChi := by
  apply (mem_H4XChi_iff _).mpr
  intro g
  change H_X_Rep 4 g (residueX (eulerU5Equiv.symm (alphaFrameEuler a))) =
    (Symmetry.chi g : GenericField) • residueX (eulerU5Equiv.symm (alphaFrameEuler a))
  rw [residueX_H_equivariant, eulerU5Equiv_symm_H_equivariant,
    Symmetry.eulerH5_smul, alphaFrameEuler_character, map_smul, map_smul]

/-- Geometric residue expressed on the Euler model of the complement. -/
def eulerResidueX : Euler.eulerComplex.H 5 →ₗ[GenericField] H_dR sX hX 4 :=
  residueX.comp eulerU5Equiv.symm.toLinearMap

def eulerResidueOpen : (Euler.eulerComplexAway QcrSupportDivisor.supportDivisorPoly).H 5
    →ₗ[GenericField] H_dR sXOpen hXOpen 4 :=
  residueOpen.comp eulerUOpen5Equiv.symm.toLinearMap

lemma eulerResidueX_H_equivariant (g : Symmetry.H) (α : Euler.eulerComplex.H 5) :
    eulerResidueX (g • α) = H_X_Rep 4 g (eulerResidueX α) := by
  change residueX (eulerU5Equiv.symm (g • α)) =
    H_X_Rep 4 g (residueX (eulerU5Equiv.symm α))
  rw [residueX_H_equivariant, eulerU5Equiv_symm_H_equivariant]

lemma linear_square_of_eq_maps {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module GenericField A] [Module GenericField B]
    [Module GenericField C] [Module GenericField D]
    (f f' : A →ₗ[GenericField] B) (g g' : C →ₗ[GenericField] D)
    (u : A →ₗ[GenericField] C) (v : B →ₗ[GenericField] D)
    (hf : f = f') (hg : g = g') (h : ∀ z, v (f' z) = g' (u z)) (z : A) :
    v (f z) = g (u z) := by
  subst f'
  subst g'
  exact h z

lemma residueX_restrict_actual (z : H_dR sU hU 5) :
    H_dR_pullback jXOpen_comp_sX hXOpen hX 4 (residueX z) =
      residueOpen (H_dR_pullback jUOpen_comp_sU hUOpen hU 5 z) := by
  apply linear_square_of_eq_maps residueX
    (hypersurfaceDivisorData.residue hP5 hU hX 4) residueOpen
    (hypersurfaceOpenDivisorData.residue hP5Open hUOpen hXOpen 4)
    (H_dR_pullback jUOpen_comp_sU hUOpen hU 5)
    (H_dR_pullback jXOpen_comp_sX hXOpen hX 4)
    (by unfold residueX; rfl) (by unfold residueOpen; rfl)
    QcrHypersurfaceBridge.residueX_restrict z

lemma eulerResidueX_restrict (α : Euler.eulerComplex.H 5) :
    H_dR_pullback jXOpen_comp_sX hXOpen hX 4 (eulerResidueX α) =
      eulerResidueOpen (resAway QcrSupportDivisor.supportDivisorPoly α) := by
  have he : eulerUOpen5Equiv.symm (resAway QcrSupportDivisor.supportDivisorPoly α) =
      H_dR_pullback jUOpen_comp_sU hUOpen hU 5 (eulerU5Equiv.symm α) := by
    apply eulerUOpen5Equiv.injective
    rw [LinearEquiv.apply_symm_apply, eulerU5Equiv_restriction,
      LinearEquiv.apply_symm_apply]
  change H_dR_pullback jXOpen_comp_sX hXOpen hX 4
    (residueX (eulerU5Equiv.symm α)) =
      residueOpen (eulerUOpen5Equiv.symm (resAway QcrSupportDivisor.supportDivisorPoly α))
  rw [he]
  exact residueX_restrict_actual _

lemma kernel_transport_of_exactness {A B C U V : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup U] [AddCommGroup V]
    [Module GenericField A] [Module GenericField B] [Module GenericField C]
    [Module GenericField U] [Module GenericField V]
    (e : A ≃ₗ[GenericField] U) (eB : B ≃ₗ[GenericField] V)
    (r r' : A →ₗ[GenericField] C) (hr : r = r')
    (u : B →ₗ[GenericField] A) (v : V →ₗ[GenericField] U)
    (hx : ∀ x, r' x = 0 ↔ ∃ y, u y = x)
    (hv : ∀ y, e (u y) = v (eB y)) (R : U →ₗ[GenericField] C)
    (hR : R = r.comp e.symm.toLinearMap) : LinearMap.ker R ≤ LinearMap.range v := by
  intro α hα
  have hz : r (e.symm α) = 0 := by
    change R α = 0 at hα
    rw [hR] at hα
    exact hα
  have hz' : r' (e.symm α) = 0 := (congrArg (fun f ↦ f (e.symm α)) hr).symm.trans hz
  obtain ⟨y, hy⟩ := (hx _).mp hz'
  refine ⟨eB y, ?_⟩
  exact (hv y).symm.trans ((congrArg e hy).trans (e.apply_symm_apply α))

lemma eulerResidueOpen_ker_le_range : LinearMap.ker eulerResidueOpen ≤
    LinearMap.range (regToAway QcrSupportDivisor.supportDivisorPoly) :=
  kernel_transport_of_exactness eulerUOpen5Equiv eulerP5Open5Equiv residueOpen
    (hypersurfaceOpenDivisorData.residue hP5Open hUOpen hXOpen 4)
    (by unfold residueOpen; rfl)
    (H_dR_pullback jUOpenAmbient_comp_sP5Open hUOpen hP5Open 5)
    (regToAway QcrSupportDivisor.supportDivisorPoly) (residueOpen_exact_at_complement 4)
    eulerP5Open5Equiv_restriction eulerResidueOpen rfl

lemma range_transport {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module GenericField A] [Module GenericField B] [Module GenericField C]
    (e : A ≃ₗ[GenericField] B) (r : A →ₗ[GenericField] C) (R : B →ₗ[GenericField] C)
    (hR : R = r.comp e.symm.toLinearMap) (β : C) (hβ : ∃ z, r z = β) :
    ∃ α, R α = β := by
  obtain ⟨z, hz⟩ := hβ
  refine ⟨e z, ?_⟩
  rw [hR, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact hz

lemma eulerResidueX_surj_chi : ∀ β ∈ H4XChi,
    ∃ α ∈ eulerH5Chi, eulerResidueX α = β := by
  apply surj_chi_of_equivariant (H_X_Rep 4) eulerResidueX eulerResidueX_H_equivariant
  intro β hβ
  exact range_transport eulerU5Equiv residueX eulerResidueX rfl β (residueX_surj_chi β hβ)

/-- The global residue bridge with its geometric character sector and support restriction. -/
def genericHypersurfaceResidueBridge : HypersurfaceResidueBridge
    QcrSupportDivisor.supportDivisorPoly (H_dR sX hX 4) (H_dR sXOpen hXOpen 4) where
  resX := eulerResidueX
  resXOpen := eulerResidueOpen
  restrictOpen := H_dR_pullback jXOpen_comp_sX hXOpen hX 4
  H4XChi := H4XChi
  comm := LinearMap.ext eulerResidueX_restrict
  ker_resXOpen := eulerResidueOpen_ker_le_range
  surj_chi := eulerResidueX_surj_chi

/-- Any nonzero supported geometric character class forces a nontrivial frame kernel. -/
theorem genericFrameKernel_ne_bot_of_nonzero_chi_supported
    (β : H_dR sX hX 4) (hβ : β ≠ 0) (hchi : β ∈ H4XChi)
    (hsupp : H_dR_pullback jXOpen_comp_sX hXOpen hX 4 β = 0) :
    QcrSymbols.genericFrameKernel ≠ ⊥ :=
  QcrGriffithsBridge.genericFrameKernel_ne_bot_of_H4_supported
    QcrSupportDivisor.supportDivisorPoly QcrSupportDivisor.supportDivisorPoly_ne_zero
    QcrSupportDivisor.supportDivisorPoly_not_dvd_genericF
    genericHypersurfaceResidueBridge β hchi hβ hsupp

end QcrHypersurfaceFinal
