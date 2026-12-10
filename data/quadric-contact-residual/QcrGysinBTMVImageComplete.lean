import Proposal.QcrGysinBTMVImageFinal

/-!
# Čech suspension and the overlap orientation

The suspension lemmas verify the negative sign for the positive mapping-fiber
boundary, including the totalization factor. The chart-zero volume transports
to the overlap volume with sign `+1`.

The concrete primitives for the two suspensions, and therefore the final image
unit and image identities, remain to be established.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrGysinBTGlobalEnlargeDet QcrGysinBTMVImageClose QcrGysinBTMVImageEnd
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicProjectiveTraceComplete
open QcrHypersurfaceResidue QcrGysinBTProductEval
open QcrGysinBT QcrGysinBTNumeratorBridge QcrGysinBTMVImage

namespace QcrGysinBTMVImageComplete

section Suspension

variable {K : Type} [CommRing K]

/-- A primitive on the second open computes the positive Mayer–Vietoris
boundary with a minus sign. This statement applies directly to total complexes. -/
theorem mayerVietorisConnecting_suspension (S : KChainSquare K)
    (hS : S.comparison.IsQuasiIso) (n : ℤ)
    (b : S.D.obj n) (hb : S.D.d n b = 0)
    (ω : S.A.obj (n + 1)) (hω : S.A.d (n + 1) ω = 0)
    (hU : S.f.f (n + 1) ω = 0)
    (c : S.C.obj n) (hc : S.C.d n c = S.g.f (n + 1) ω)
    (hI : S.k.f n c = b) :
    mayerVietorisConnecting S hS n (S.D.mkH n b hb) =
      -S.A.mkH (n + 1) ω hω := by
  have hz : (KComplex.fib S.f).d (n + 1) (-ω, 0) = 0 := by
    apply Prod.ext
    · change S.A.d (n + 1) (-ω) = 0
      simp only [map_neg, hω, neg_zero]
    · change S.B.objEq _ (S.f.f (n + 1) (-ω) - S.B.dEq _ 0) = 0
      simp only [map_neg, hU, neg_zero, map_zero, sub_self]
  have hlift : S.comparison.mapH (n + 1)
      ((KComplex.fib S.f).mkH (n + 1) (-ω, 0) hz) =
      KComplex.fibBoundary S.k n (S.D.mkH n b hb) := by
    erw [KChainMap.mapH_mkH, fibBoundary_mkH]
    apply ((KComplex.fib S.k).mkH_eq_mkH_iff _ _ _ _ _).mpr
    apply ((KComplex.fib S.k).mem_boundaries_succ_iff n _).mpr
    refine ⟨(-c, 0), ?_⟩
    apply Prod.ext
    · change S.C.d n (-c) = S.g.f (n + 1) (-ω) - 0
      simp only [map_neg, hc, sub_zero]
    · change S.D.objEq _ (S.k.f n (-c) - S.D.dEq _ 0) =
        S.h.f (n + 1 - 1) 0 - S.D.objEq _ b
      simp only [map_neg, hI, map_zero, sub_zero, zero_sub]
  erw [mayerVietorisConnecting_of_lift_class S hS n _ _ hlift,
    KChainMap.mapH_mkH]
  rfl

end Suspension

section CechSuspension

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}

/-- Pullback preserves a cochain placed in one total bidegree. -/
theorem pullback_totSingle {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (C : FinAffineCover X) (D : FinAffineCover Y)
    (ρ : Fin C.m → Fin D.m) (hρ : ∀ i, C.open_ i ≤ f ⁻¹ᵁ D.open_ (ρ i))
    {p q n : ℕ} (hpq : p + q = n) (c : cechObj sY D.open_ p q) :
    (pullbackChainMap hf C D ρ hρ).f (Int.ofNat n)
      ((cechDeRhamBicomplex sY D).totSingle hpq c) =
      (cechDeRhamBicomplex sX C).totSingle hpq
        (familyCechPullback hf D.open_ C.open_ ρ hρ p q c) := by
  funext i j h α
  change deRhamMap (secPullback hf _) i
    ((cechDeRhamBicomplex sY D).totSingle hpq c i j h (ρ ∘ α)) =
      (cechDeRhamBicomplex sX C).totSingle hpq
        (familyCechPullback hf D.open_ C.open_ ρ hρ p q c) i j h α
  by_cases hi : i = p
  · subst i
    have hj : j = q := by have := h.down; omega
    subst j
    simp only [KBicomplex.totSingle, ↓reduceDIte]
    rfl
  · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    exact map_zero _

/-- Alternating cochains pull back to zero when the refinement indices factor
through a family with at most `q` members. -/
theorem familyCechPullback_zero_of_small_image {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {a b r p q : ℕ} (V : Fin a → Y.Opens) (W : Fin b → X.Opens)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i))
    (ι : Fin r → Fin a) (κ : Fin b → Fin r) (hidx : ρ = ι ∘ κ) (hr : r ≤ q)
    (c : cechObj sY V p q)
    (hc : ∀ α, ¬Function.Injective α → c α = 0) :
    familyCechPullback hf V W ρ hρ p q c = 0 := by
  funext α
  have hni : ¬Function.Injective (ρ ∘ α) := by
    intro hinj
    have hκ : Function.Injective (κ ∘ α) := by
      intro i j hij
      apply hinj
      simpa only [hidx, Function.comp_apply] using congrArg ι hij
    have hcard := Fintype.card_le_of_injective (κ ∘ α) hκ
    simp only [Fintype.card_fin] at hcard
    omega
  change deRhamMap (secPullback hf _) p (c (ρ ∘ α)) = 0
  rw [hc _ hni, map_zero]

variable [X.IsSeparated]

/-- Čech suspension with the totalization sign made explicit. -/
theorem cech_mv_suspension (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (Q : ExcisionCoverQuad U V) (hUV : U ⊔ V = ⊤)
    {p q : ℕ}
    (η : ClosedCech ((U ⊓ V).ι ≫ s) Q.CovUV p q)
    (ω : ClosedCech s Q.CovX p (q + 1))
    (hU : familyCechPullback (g := U.ι) rfl Q.CovX.open_ Q.CovU.open_
      Q.ρX Q.hρX p (q + 1) ω.val = 0)
    (c : cechObj (V.ι ≫ s) Q.CovV.open_ p q)
    (hc : cechDeRhamDH (V.ι ≫ s) Q.CovV p q c = 0)
    (hδ : cechDiff (V.ι ≫ s) Q.CovV.open_ p q c =
      (-1 : ℤ) ^ p • familyCechPullback (g := V.ι) rfl
        Q.CovX.open_ Q.CovV.open_ Q.πV Q.hπV p (q + 1) ω.val)
    (hI : familyCechPullback
      (g := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      Q.CovV.open_ Q.CovUV.open_ Q.ρV Q.hρV p q c = η.val) :
    mayerVietorisConnecting (Q.toChainSquare s) (Q.comparison_isQuasiIso s hUV)
      (Int.ofNat (p + q)) η.toTotalClass = -ω.toTotalClass := by
  refine mayerVietorisConnecting_suspension (Q.toChainSquare s)
    (Q.comparison_isQuasiIso s hUV) (Int.ofNat (p + q))
    η.toTotal η.toTotal_closed ω.toTotal ω.toTotal_closed ?_
    ((cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle rfl c) ?_ ?_
  · change (pullbackChainMap (f := U.ι) rfl Q.CovU Q.CovX Q.ρX Q.hρX).f
      (Int.ofNat (p + (q + 1))) ((cechDeRhamBicomplex s Q.CovX).totSingle rfl ω.val) = 0
    erw [pullback_totSingle, hU]
    funext i j h
    by_cases hi : i = p
    · subst i
      have hj : j = q + 1 := by have := h.down; omega
      subst j
      simp only [KBicomplex.totSingle, ↓reduceDIte]
      rfl
    · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
      rfl
  · change (cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totD (p + q)
      ((cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle rfl c) =
        (pullbackChainMap (f := V.ι) rfl Q.CovV Q.CovX Q.πV Q.hπV).f
          (Int.ofNat (p + (q + 1)))
          ((cechDeRhamBicomplex s Q.CovX).totSingle rfl ω.val)
    erw [KBicomplex.totD_totSingle_of_dH_eq_zero _ rfl _ hc]
    change (cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle _
      ((-1 : ℤ) ^ p • cechDiff (V.ι ≫ s) Q.CovV.open_ p q c) = _
    rw [hδ, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    exact (pullback_totSingle rfl Q.CovV Q.CovX Q.πV Q.hπV rfl ω.val).symm
  · change (pullbackChainMap
      (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      Q.CovUV Q.CovV Q.ρV Q.hρV).f (Int.ofNat (p + q))
        ((cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle rfl c) = η.toTotal
    erw [pullback_totSingle, hI]
    rfl

end CechSuspension

attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] overlapChartPolynomial overlapFieldHom
attribute [local irreducible] sAmbientP5L ambientToProjective

/-- Chart zero has orientation `+1` relative to the overlap volume. -/
theorem overlapBaseVolume_eq_chart_pullback
    (h₀ : (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (0 : Fin 6)) :
    deRhamMap (secPullback overlapChartMorphism_comp_structure h₀) 7
      (deRhamWedge GenericField _ 2 5
        (deRhamMap
          ((productChartPolynomialEquiv 0).toAlgHom.comp
            (IsScalarTower.toAlgHom GenericField PfaffianField
              (MvPolynomial (Fin 5) PfaffianField)))
          2 canonicalPfaffianTwoForm)
        (exteriorPower.ιMulti _ 5 (fun i ↦ KaehlerDifferential.D GenericField _
          (productChartPolynomialEquiv 0 (MvPolynomial.X i))))) =
      overlapBaseVolume := by
  refine (deRhamMap_wedge (secPullback overlapChartMorphism_comp_structure h₀)
    2 5 _ _).trans ?_
  unfold overlapBaseVolume overlapFieldHom overlapChartPolynomial
  apply congrArg₂ (fun α β ↦ deRhamWedge GenericField _ 2 5 α β)
  · exact (LinearMap.congr_fun (deRhamMap_comp _ _ 2) canonicalPfaffianTwoForm).symm
  · refine (deRhamMap_ιMulti GenericField _ _ 5 _).trans ?_
    congr 1
    funext i
    exact kaehlerMap_D _ _

end QcrGysinBTMVImageComplete
