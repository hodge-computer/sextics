import Proposal.QcrGysinBTMVConnecting
import Proposal.QcrGysinBTMVImageDone

/-!
The ambient endpoint of the fixed supported Mayer–Vietoris roof.

The roof boundary and the concrete monic boundary are both evaluated on positive
overlap boundaries (every overlap class is one, since the overlap is affine), where
each becomes minus an iterated canonical Mayer–Vietoris boundary; the two iterated
boundaries agree by naturality of canonical Mayer–Vietoris for morphisms of
two-open covers.  The resulting sign of the ambient endpoint is `+1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open TopologicalSpace
open QcrSymbols QcrGysinBT QcrGysinBTFinal
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTDivisorRoofClose QcrGysinBTMVConnectingBridge
open QcrGysinBTDivisorRoof
open QcrGysinBTDivisorNorm
open QcrGysinBTOverlapDivisorBridge QcrGysinBTCoherentEnlarge
open QcrGysinBTMVImage QcrGysinBTMVImageClose QcrGysinBTMVImageSeal
open QcrGysinBTMVImageEnd QcrGysinBTMVImageFinal QcrGysinBTMVImageComplete
open QcrGysinBTMVImageTheorem QcrGysinBTMVImageDone

namespace QcrGysinBTMVEndpointAmbient

section CanonicalNaturality

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] KChainMap.mapH pullbackChainMap

section MVRestrict

variable {K : Type} [CommRing K] {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {U V : X.Opens} {U' V' : Y.Opens}

/-- The two families of ambient charts of a two-open cover form a cover. -/
def appendCover (hUV : U ⊔ V = ⊤) (CU : FinAffineCover U.toScheme)
    (CV : FinAffineCover V.toScheme) : FinAffineCover X where
  m := CU.m + CV.m
  open_ := Fin.append CU.toAmbient CV.toAmbient
  isAffine k := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]; exact CU.toAmbient_isAffine i
    · rw [Fin.append_right]; exact CV.toAmbient_isAffine j
  covers := by
    rw [← hUV]
    apply Opens.ext; ext x
    change x ∈ ⨆ k, Fin.append CU.toAmbient CV.toAmbient k ↔ x ∈ U ⊔ V
    simp only [Opens.mem_iSup, Opens.mem_sup]
    constructor
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.addCases (fun i hk ↦ ?_) (fun j hk ↦ ?_) k
      · rw [Fin.append_left] at hk; exact Or.inl (CU.toAmbient_le i hk)
      · rw [Fin.append_right] at hk; exact Or.inr (CV.toAmbient_le j hk)
    · rintro (hx | hx)
      · have h' : x ∈ ⨆ j, CU.toAmbient j := by rw [CU.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.castAdd CV.m j, by rw [Fin.append_left]; exact hj⟩
      · have h' : x ∈ ⨆ j, CV.toAmbient j := by rw [CV.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd CU.m j, by rw [Fin.append_right]; exact hj⟩

/-- The block cover quadruple attached to covers of the two opens. -/
def blockQuad (hUV : U ⊔ V = ⊤) (CU : FinAffineCover U.toScheme)
    (CV : FinAffineCover V.toScheme) : ExcisionCoverQuad U V :=
  splitQuad hUV (appendCover hUV CU CV) CU CV (Fin.castAdd CV.m) (Fin.natAdd CU.m)
    (fun i ↦ le_of_eq (Fin.append_left CU.toAmbient CV.toAmbient i).symm)
    (fun i ↦ le_of_eq (Fin.append_right CU.toAmbient CV.toAmbient i).symm)

omit [X.IsSeparated] [Y.IsSeparated] in
theorem toAmbient_le_preimage {W : X.Opens} {W' : Y.Opens} (jX : Y ⟶ X)
    (jW : W'.toScheme ⟶ W.toScheme) (hsq : jW ≫ W.ι = W'.ι ≫ jX)
    (C : FinAffineCover W.toScheme) (C' : FinAffineCover W'.toScheme)
    (a : Fin C'.m) (b : Fin C.m) (h : C'.open_ a ≤ jW ⁻¹ᵁ C.open_ b) :
    C'.toAmbient a ≤ jX ⁻¹ᵁ C.toAmbient b := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨jW y, h hy, ?_⟩
  change (jW ≫ W.ι) y = (W'.ι ≫ jX) y
  rw [hsq]

omit [X.IsSeparated] [Y.IsSeparated] in
theorem inter_square (jX : Y ⟶ X) (jU : U'.toScheme ⟶ U.toScheme)
    (jUV : (U' ⊓ V').toScheme ⟶ (U ⊓ V).toScheme)
    (squareU : jU ≫ U.ι = U'.ι ≫ jX)
    (squareLeft : jUV ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
      Y.homOfLE (inf_le_left : U' ⊓ V' ≤ U') ≫ jU) :
    jUV ≫ (U ⊓ V).ι = (U' ⊓ V').ι ≫ jX := by
  rw [← Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U), ← Category.assoc, squareLeft,
    Category.assoc, squareU, ← Category.assoc, Scheme.homOfLE_ι]

/-- Refinements of the two open covers give a map of block quadruples. -/
def blockCoverMap
    (jX : Y ⟶ X) (jU : U'.toScheme ⟶ U.toScheme) (jV : V'.toScheme ⟶ V.toScheme)
    (jUV : (U' ⊓ V').toScheme ⟶ (U ⊓ V).toScheme)
    (overX : jX ≫ sX = sY)
    (squareU : jU ≫ U.ι = U'.ι ≫ jX) (squareV : jV ≫ V.ι = V'.ι ≫ jX)
    (squareLeft : jUV ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
      Y.homOfLE (inf_le_left : U' ⊓ V' ≤ U') ≫ jU)
    (squareRight : jUV ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) =
      Y.homOfLE (inf_le_right : U' ⊓ V' ≤ V') ≫ jV)
    (overUV : jUV ≫ (U ⊓ V).ι ≫ sX = (U' ⊓ V').ι ≫ sY)
    (hUV : U ⊔ V = ⊤) (hUV' : U' ⊔ V' = ⊤)
    (CU : FinAffineCover U.toScheme) (CV : FinAffineCover V.toScheme)
    (CU' : FinAffineCover U'.toScheme) (CV' : FinAffineCover V'.toScheme)
    (rU : Fin CU'.m → Fin CU.m) (hrU : ∀ i, CU'.open_ i ≤ jU ⁻¹ᵁ CU.open_ (rU i))
    (rV : Fin CV'.m → Fin CV.m) (hrV : ∀ i, CV'.open_ i ≤ jV ⁻¹ᵁ CV.open_ (rV i)) :
    SupportExcisionCoverMap sX sY (blockQuad hUV CU CV) (blockQuad hUV' CU' CV') where
  jX := jX
  jU := jU
  jV := jV
  jUV := jUV
  overX := overX
  overU := by rw [← Category.assoc, squareU, Category.assoc, overX]
  overV := by rw [← Category.assoc, squareV, Category.assoc, overX]
  overUV := overUV
  squareU := squareU
  squareV := squareV
  squareLeft := squareLeft
  squareRight := squareRight
  rX := Fin.addCases (m := CU'.m) (n := CV'.m)
    (fun i ↦ Fin.castAdd CV.m (rU i)) (fun j ↦ Fin.natAdd CU.m (rV j))
  rU := rU
  rV := Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m)
    (fun i ↦ Fin.castAdd CV.m (finProdFinEquiv
      (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2)))
    (fun j ↦ Fin.natAdd (CU.m * CV.m) (rV j))
  rUV := fun i : Fin (CU'.m * CV'.m) ↦
    (finProdFinEquiv (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2) :
      Fin (CU.m * CV.m))
  hrX := by
    intro i
    refine Fin.addCases (m := CU'.m) (n := CV'.m) (fun a ↦ ?_) (fun b ↦ ?_) i
    · change Fin.append CU'.toAmbient CV'.toAmbient (Fin.castAdd CV'.m a) ≤
        jX ⁻¹ᵁ Fin.append CU.toAmbient CV.toAmbient
          (Fin.addCases (m := CU'.m) (n := CV'.m)
            (fun i ↦ Fin.castAdd CV.m (rU i)) (fun j ↦ Fin.natAdd CU.m (rV j))
            (Fin.castAdd CV'.m a))
      rw [Fin.append_left, Fin.addCases_left, Fin.append_left]
      exact toAmbient_le_preimage jX jU squareU CU CU' a (rU a) (hrU a)
    · change Fin.append CU'.toAmbient CV'.toAmbient (Fin.natAdd CU'.m b) ≤
        jX ⁻¹ᵁ Fin.append CU.toAmbient CV.toAmbient
          (Fin.addCases (m := CU'.m) (n := CV'.m)
            (fun i ↦ Fin.castAdd CV.m (rU i)) (fun j ↦ Fin.natAdd CU.m (rV j))
            (Fin.natAdd CU'.m b))
      rw [Fin.append_right, Fin.addCases_right, Fin.append_right]
      exact toAmbient_le_preimage jX jV squareV CV CV' b (rV b) (hrV b)
  hrU := hrU
  hrV := by
    intro i x hx
    change V'.ι x ∈ Fin.append (CU'.interOpens CV').toAmbient CV'.toAmbient i at hx
    change V.ι (jV x) ∈ Fin.append (CU.interOpens CV).toAmbient CV.toAmbient
      (Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m)
        (fun i ↦ Fin.castAdd CV.m (finProdFinEquiv
          (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2)))
        (fun j ↦ Fin.natAdd (CU.m * CV.m) (rV j)) i)
    have hx' : V.ι (jV x) = jX (V'.ι x) := by
      change (jV ≫ V.ι) x = (V'.ι ≫ jX) x
      rw [squareV]
    rw [hx']
    revert hx
    refine Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m) (fun a ha ↦ ?_) (fun b hb ↦ ?_) i
    · erw [Fin.append_left, interOpens_toAmbient] at ha
      erw [Fin.addCases_left, Fin.append_left, interOpens_toAmbient, Equiv.symm_apply_apply]
      exact ⟨toAmbient_le_preimage jX jU squareU CU CU' _ _ (hrU _) ha.1,
        toAmbient_le_preimage jX jV squareV CV CV' _ _ (hrV _) ha.2⟩
    · erw [Fin.append_right] at hb
      erw [Fin.addCases_right, Fin.append_right]
      exact toAmbient_le_preimage jX jV squareV CV CV' _ _ (hrV _) hb
  hrUV := by
    intro i x hx
    change (U' ⊓ V').ι x ∈ CU'.toAmbient (finProdFinEquiv.symm i).1 ⊓
      CV'.toAmbient (finProdFinEquiv.symm i).2 at hx
    change (U ⊓ V).ι (jUV x) ∈
      CU.toAmbient (finProdFinEquiv.symm (finProdFinEquiv
        (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2))).1 ⊓
      CV.toAmbient (finProdFinEquiv.symm (finProdFinEquiv
        (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2))).2
    rw [Equiv.symm_apply_apply]
    have hx' : (U ⊓ V).ι (jUV x) = jX ((U' ⊓ V').ι x) := by
      change (jUV ≫ (U ⊓ V).ι) x = ((U' ⊓ V').ι ≫ jX) x
      rw [inter_square jX jU jUV squareU squareLeft]
    rw [hx']
    exact ⟨toAmbient_le_preimage jX jU squareU CU CU' _ _ (hrU _) hx.1,
      toAmbient_le_preimage jX jV squareV CV CV' _ _ (hrV _) hx.2⟩
  indicesU := by
    funext i
    exact (Fin.addCases_left (m := CU'.m) (n := CV'.m)
      (motive := fun _ ↦ Fin (CU.m + CV.m)) (left := fun i ↦ Fin.castAdd CV.m (rU i))
      (right := fun j ↦ Fin.natAdd CU.m (rV j)) i).symm
  indicesV := by
    funext i
    refine Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m) (fun a ↦ ?_) (fun b ↦ ?_) i
    · change Fin.addCases (m := CU.m * CV.m) (n := CV.m)
          (motive := fun _ ↦ Fin (CU.m + CV.m))
          (fun j ↦ Fin.castAdd CV.m (finProdFinEquiv.symm j).1) (Fin.natAdd CU.m)
          (Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m)
            (fun i ↦ Fin.castAdd CV.m (finProdFinEquiv
              (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2)))
            (fun j ↦ Fin.natAdd (CU.m * CV.m) (rV j)) (Fin.castAdd CV'.m a)) =
        Fin.addCases (m := CU'.m) (n := CV'.m)
          (motive := fun _ ↦ Fin (CU.m + CV.m))
          (fun i ↦ Fin.castAdd CV.m (rU i)) (fun j ↦ Fin.natAdd CU.m (rV j))
          (Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m)
            (fun j ↦ Fin.castAdd CV'.m (finProdFinEquiv.symm j).1) (Fin.natAdd CU'.m)
            (Fin.castAdd CV'.m a))
      simp only [Fin.addCases_left, Equiv.symm_apply_apply]
    · change Fin.addCases (m := CU.m * CV.m) (n := CV.m)
          (motive := fun _ ↦ Fin (CU.m + CV.m))
          (fun j ↦ Fin.castAdd CV.m (finProdFinEquiv.symm j).1) (Fin.natAdd CU.m)
          (Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m)
            (fun i ↦ Fin.castAdd CV.m (finProdFinEquiv
              (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2)))
            (fun j ↦ Fin.natAdd (CU.m * CV.m) (rV j)) (Fin.natAdd (CU'.m * CV'.m) b)) =
        Fin.addCases (m := CU'.m) (n := CV'.m)
          (motive := fun _ ↦ Fin (CU.m + CV.m))
          (fun i ↦ Fin.castAdd CV.m (rU i)) (fun j ↦ Fin.natAdd CU.m (rV j))
          (Fin.addCases (m := CU'.m * CV'.m) (n := CV'.m)
            (fun j ↦ Fin.castAdd CV'.m (finProdFinEquiv.symm j).1) (Fin.natAdd CU'.m)
            (Fin.natAdd (CU'.m * CV'.m) b))
      simp only [Fin.addCases_right]
  indicesLeft := by
    funext i
    exact congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2))
  indicesRight := by
    funext i
    exact (Fin.addCases_left (m := CU'.m * CV'.m) (n := CV'.m)
      (motive := fun _ ↦ Fin (CU.m * CV.m + CV.m))
      (left := fun i ↦ Fin.castAdd CV.m (finProdFinEquiv
        (rU (finProdFinEquiv.symm i).1, rV (finProdFinEquiv.symm i).2)))
      (right := fun j ↦ Fin.natAdd (CU.m * CV.m) (rV j)) i).symm

/-- Canonical Mayer–Vietoris is natural for an arbitrary morphism of two-open
covers, independently of the cover quadruples used on either side. -/
theorem H_dR_mayerVietoris_restrict
    (jX : Y ⟶ X) (jU : U'.toScheme ⟶ U.toScheme) (jV : V'.toScheme ⟶ V.toScheme)
    (jUV : (U' ⊓ V').toScheme ⟶ (U ⊓ V).toScheme)
    (overX : jX ≫ sX = sY)
    (squareU : jU ≫ U.ι = U'.ι ≫ jX) (squareV : jV ≫ V.ι = V'.ι ≫ jX)
    (squareLeft : jUV ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
      Y.homOfLE (inf_le_left : U' ⊓ V' ≤ U') ≫ jU)
    (squareRight : jUV ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) =
      Y.homOfLE (inf_le_right : U' ⊓ V' ≤ V') ≫ jV)
    (overUV : jUV ≫ (U ⊓ V).ι ≫ sX = (U' ⊓ V').ι ≫ sY)
    (hUV : U ⊔ V = ⊤) (hUV' : U' ⊔ V' = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hI' : Nonempty (FinAffineCover (U' ⊓ V').toScheme))
    (Q : ExcisionCoverQuad U V) (R : ExcisionCoverQuad U' V') (n : ℤ)
    (c : H_dR ((U ⊓ V).ι ≫ sX) hI n) :
    H_dR_pullback overX hY hX (n + 1) (H_dR_mayerVietoris sX hUV hX hI Q n c) =
      H_dR_mayerVietoris sY hUV' hY hI' R n (H_dR_pullback overUV hI' hI n c) := by
  obtain ⟨CU', rU, hrU⟩ := FinAffineCover.exists_refining_preimage ⟨R.CovU⟩ jU Q.CovU
  obtain ⟨CV', rV, hrV⟩ := FinAffineCover.exists_refining_preimage ⟨R.CovV⟩ jV Q.CovV
  let E := blockCoverMap (sX := sX) (sY := sY) jX jU jV jUV overX squareU squareV
    squareLeft squareRight overUV hUV hUV' Q.CovU Q.CovV CU' CV' rU hrU rV hrV
  rw [H_dR_mayerVietoris_coverIndependent sX hUV hX hI Q (blockQuad hUV Q.CovU Q.CovV) n,
    H_dR_mayerVietoris_coverIndependent sY hUV' hY hI' R (blockQuad hUV' CU' CV') n]
  have h := H_dR_mayerVietoris_natural E hUV hUV' hX hY hI hI' n
    ((H_dR_equiv ((U ⊓ V).ι ≫ sX) hI (blockQuad hUV Q.CovU Q.CovV).CovUV n).symm c)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

end MVRestrict

end CanonicalNaturality

section SelfQuad

variable {K : Type} [CommRing K] {Y : Scheme} [Y.IsSeparated]
variable {L : Type} [DistribLattice L] (D : AffineOpenCoverSystem Y L) (P Q : L)
variable (sY : Y ⟶ Spec (CommRingCat.of K))

/-- The first open of a coherent pair, inside the union open. -/
abbrev selfLeft : (D.open_ (P ⊔ Q)).toScheme.Opens := (D.open_ (P ⊔ Q)).ι ⁻¹ᵁ D.open_ P

/-- The second open of a coherent pair, inside the union open. -/
abbrev selfRight : (D.open_ (P ⊔ Q)).toScheme.Opens := (D.open_ (P ⊔ Q)).ι ⁻¹ᵁ D.open_ Q

omit [Y.IsSeparated] in
theorem self_cover : selfLeft D P Q ⊔ selfRight D P Q = ⊤ := by
  apply top_unique
  intro x _
  have hx : x.val ∈ D.open_ P ⊔ D.open_ Q := by
    rw [← map_sup]
    exact x.property
  rcases hx with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The range of an open of an open subscheme, viewed in the ambient scheme. -/
theorem preimage_ι_range {Z : Scheme} (W A : Z.Opens) (h : A ≤ W) :
    ((W.ι ⁻¹ᵁ A).ι ≫ W.ι).opensRange = A := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr h

omit [Y.IsSeparated] in
theorem selfOverlap_range :
    ((selfLeft D P Q ⊓ selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι).opensRange =
      D.open_ (P ⊓ Q) := by
  have h : selfLeft D P Q ⊓ selfRight D P Q =
      (D.open_ (P ⊔ Q)).ι ⁻¹ᵁ D.open_ (P ⊓ Q) := by
    rw [map_inf]
    rfl
  rw [h]
  exact preimage_ι_range _ _ (OrderHomClass.mono D.open_ (inf_le_left.trans le_sup_left))

/-- The first open of the union open is the first coherent open. -/
def selfLeftIso : (selfLeft D P Q).toScheme ≅ (D.open_ P).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((selfLeft D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι) (D.open_ P).ι
    (congrArg (fun O : Y.Opens ↦ (O : Set Y))
      (show ((selfLeft D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι).opensRange =
          (D.open_ P).ι.opensRange by
        rw [Scheme.Opens.opensRange_ι]
        exact preimage_ι_range _ _ (OrderHomClass.mono D.open_ le_sup_left)))

/-- The second open of the union open is the second coherent open. -/
def selfRightIso : (selfRight D P Q).toScheme ≅ (D.open_ Q).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι) (D.open_ Q).ι
    (congrArg (fun O : Y.Opens ↦ (O : Set Y))
      (show ((selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι).opensRange =
          (D.open_ Q).ι.opensRange by
        rw [Scheme.Opens.opensRange_ι]
        exact preimage_ι_range _ _ (OrderHomClass.mono D.open_ le_sup_right)))

/-- The overlap inside the union open is the coherent overlap open. -/
def selfOverlapIso :
    (selfLeft D P Q ⊓ selfRight D P Q).toScheme ≅ (D.open_ (P ⊓ Q)).toScheme :=
  IsOpenImmersion.isoOfRangeEq
    ((selfLeft D P Q ⊓ selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι) (D.open_ (P ⊓ Q)).ι
    (congrArg (fun O : Y.Opens ↦ (O : Set Y))
      (show ((selfLeft D P Q ⊓ selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι).opensRange =
          (D.open_ (P ⊓ Q)).ι.opensRange by
        rw [Scheme.Opens.opensRange_ι]
        exact selfOverlap_range D P Q))

omit [Y.IsSeparated] in
theorem selfLeftIso_fac :
    (selfLeftIso D P Q).hom ≫ (D.open_ P).ι =
      (selfLeft D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

omit [Y.IsSeparated] in
theorem selfRightIso_fac :
    (selfRightIso D P Q).hom ≫ (D.open_ Q).ι =
      (selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

omit [Y.IsSeparated] in
theorem selfOverlapIso_fac :
    (selfOverlapIso D P Q).hom ≫ (D.open_ (P ⊓ Q)).ι =
      (selfLeft D P Q ⊓ selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- A coherent restriction square is the ordinary two-open square of its union open. -/
def selfQuadIso : CoherentQuadIso D P Q sY ((D.open_ (P ⊔ Q)).ι ≫ sY)
    (selfLeft D P Q) (selfRight D P Q) where
  eX := Iso.refl _
  eU := selfLeftIso D P Q
  eV := selfRightIso D P Q
  eI := selfOverlapIso D P Q
  overX := Category.id_comp _
  overU := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sY) (selfLeftIso_fac D P Q)
  overV := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sY) (selfRightIso_fac D P Q)
  overI := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sY) (selfOverlapIso_fac D P Q)
  squareU := by
    apply (cancel_mono (D.open_ (P ⊔ Q)).ι).mp
    simp only [Category.assoc, Scheme.homOfLE_ι, selfLeftIso_fac, Iso.refl_hom,
      Category.id_comp]
  squareV := by
    apply (cancel_mono (D.open_ (P ⊔ Q)).ι).mp
    simp only [Category.assoc, Scheme.homOfLE_ι, selfRightIso_fac, Iso.refl_hom,
      Category.id_comp]
  squareLeft := by
    apply (cancel_mono (D.open_ P).ι).mp
    simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc, selfLeftIso_fac,
      selfOverlapIso_fac]
  squareRight := by
    apply (cancel_mono (D.open_ Q).ι).mp
    simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc, selfRightIso_fac,
      selfOverlapIso_fac]

omit [Y.IsSeparated] in
theorem selfQuadIso_eX_hom : (selfQuadIso D P Q sY).eX.hom = 𝟙 _ := rfl

omit [Y.IsSeparated] in
theorem selfQuadIso_eI_fac :
    (selfQuadIso D P Q sY).eI.hom ≫ (D.open_ (P ⊓ Q)).ι =
      (selfLeft D P Q ⊓ selfRight D P Q).ι ≫ (D.open_ (P ⊔ Q)).ι :=
  selfOverlapIso_fac D P Q

end SelfQuad

section SurjectivePart

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] KChainMap.mapH pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] H_dR_support H_dR_support_equiv H_dR_support_connecting H_dR_support_iso
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] positiveConnecting

section OverlapSurjective

/-- If the ambient cohomology vanishes in degree `n`, the positive connecting map
onto supported cohomology in degree `n` is surjective. -/
theorem H_dR_support_connecting_surjective_of_subsingleton
    {K : Type} [CommRing K] {X U : Scheme} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ)
    (hvan : Subsingleton (H_dR sX hX n)) (y : H_dR_support hj hX hU n) :
    ∃ b : H_dR sU hU (n - 1), H_dR_support_connecting hj hX hU n b = y := by
  let CX := Classical.choice hX
  obtain ⟨CU, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage hU j CX
  let e := H_dR_support_equiv hj hX hU CX CU ρ hρ n
  have hz : (KComplex.fibProj (pullbackChainMap hj CU CX ρ hρ)).mapH n (e.symm y) = 0 :=
    (H_dR_equiv sX hX CX n).injective (hvan.elim _ _)
  obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib (pullbackChainMap hj CU CX ρ hρ) n (e.symm y)).mp hz
  refine ⟨H_dR_equiv sU hU CU (n - 1) b, ?_⟩
  exact (H_dR_support_connecting_equiv hj hX hU CX CU ρ hρ n b).symm.trans
    ((congrArg e hb).trans (e.apply_symm_apply y))

/-- Degree-eleven de Rham cohomology of the affine overlap vanishes. -/
theorem monicOverlap_deRham11_subsingleton
    (h : Nonempty (FinAffineCover monicOverlapOpen.toScheme)) :
    Subsingleton (H_dR (monicOverlapOpen.ι ≫ sAmbientP5L) h 11) := by
  let C := FinAffineCover.ofIsAffineOpen monicOverlapOpen_isAffine
  exact H_dR_subsingleton_above_of_forms (monicOverlapOpen.ι ≫ sAmbientP5L) C h 7 11
    (by change 7 + 1 ≤ 11; decide)
    (fun p hp _ alpha ↦ ambientOpenAffine_forms_subsingleton monicOverlapOpen
      (C.inter_isAffine alpha) p hp)

/-- On the affine overlap every degree-eleven curve-supported class is a positive
boundary of a degree-ten class of the complement: `H¹¹` of the overlap vanishes. -/
theorem overlapSupport_exists_boundary (y : AmbientClass 3 11) :
    ∃ b : H_dR ((monicOverlapOpen ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L)
        (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) 10,
      y = degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen)
          (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) k)
        (positiveConnecting (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen)
          (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) 10 b) := by
  obtain ⟨b, hb⟩ := H_dR_support_connecting_surjective_of_subsingleton
    (openAmbient_structure
      (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
    (hProjectiveOpen monicOverlapOpen)
    (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) 11
    (monicOverlap_deRham11_subsingleton (hProjectiveOpen monicOverlapOpen)) y
  exact ⟨b, hb.symm.trans (positiveConnecting10_eq (openAmbient_structure
      (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
    (hProjectiveOpen monicOverlapOpen)
    (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) b).symm⟩

end OverlapSurjective

end SurjectivePart

abbrev roofJ := divisorMVSupportInclusion

section GenericCube

variable {K : Type} [Field K]

attribute [local irreducible] Cohom cohomRepr mvAt canonicalEquiv liftMap
attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KComplex.fib KComplex.fibMap KComplex.fibProj KChainMap.mapH
attribute [local irreducible] pullbackChainMap mayerVietorisConnecting

theorem cube_ambientMVConnecting_eq (Q : Core.Cube K)
    (hA : Q.ambientSupport.comparison.IsQuasiIso) (y : Q.d.AmbientClass 11) :
    Q.ambientMVConnecting hA y =
      H_dR_support_equiv Q.a.hfM ⟨Q.whole.A.data.covM⟩ ⟨Q.off.A.data.covM⟩
        Q.whole.A.data.covM Q.off.A.data.covM Q.a.hom.ρ Q.a.hom.hρM 12
        (mayerVietorisConnecting Q.ambientSupport hA 11
          ((H_dR_support_equiv Q.d.hfM ⟨Q.whole.D.data.covM⟩ ⟨Q.off.D.data.covM⟩
            Q.whole.D.data.covM Q.off.D.data.covM Q.d.hom.ρ Q.d.hom.hρM 11).symm y)) := by
  let A := KComplex.fib (ambientRestriction Q.a.hom)
  let D := KComplex.fib (ambientRestriction Q.d.hom)
  let e12 := H_dR_support_equiv Q.a.hfM ⟨Q.whole.A.data.covM⟩ ⟨Q.off.A.data.covM⟩
        Q.whole.A.data.covM Q.off.A.data.covM Q.a.hom.ρ Q.a.hom.hρM 12
  let e11 := H_dR_support_equiv Q.d.hfM ⟨Q.whole.D.data.covM⟩ ⟨Q.off.D.data.covM⟩
            Q.whole.D.data.covM Q.off.D.data.covM Q.d.hom.ρ Q.d.hom.hρM 11
  let MV := mayerVietorisConnecting Q.ambientSupport hA 11
  have h1 : (canonicalEquiv D 11 (Q.d.AmbientClass 11) e11).symm y =
      (cohomRepr D 11).symm (e11.symm y) :=
    canonicalEquiv_symm_apply D 11 (Q.d.AmbientClass 11) e11 y
  have h2 : ∀ z : Cohom D 11, mvAt Q.ambientSupport hA A D rfl rfl z =
      (cohomRepr A 12).symm (MV (cohomRepr D 11 z)) := by
    intro z
    exact (congrFun (mvAt_def Q.ambientSupport hA A D rfl rfl) z).trans
      (liftMap_apply D A 11 12 MV z)
  have h3 : ∀ w : Cohom A 12, canonicalEquiv A 12 (Q.a.AmbientClass 12) e12 w =
      e12 (cohomRepr A 12 w) :=
    canonicalEquiv_apply A 12 (Q.a.AmbientClass 12) e12
  exact (h3 _).trans (congrArg e12
    ((congrArg (cohomRepr A 12) (h2 _)).trans
      (((cohomRepr A 12).apply_symm_apply _).trans
        (congrArg MV ((congrArg (cohomRepr D 11) h1).trans
          ((cohomRepr D 11).apply_symm_apply _))))))

end GenericCube

section RoofBoundary

attribute [local irreducible] H_dR H_dR_support H_dR_equiv H_dR_support_equiv
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KComplex.fib KComplex.fibMap KComplex.fibProj KChainMap.mapH
attribute [local irreducible] pullbackChainMap mayerVietorisConnecting
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveDivisorCover projectiveRestrictedCover
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local implicit_reducible] divisorMVCover divisorMVComplementCover
attribute [local implicit_reducible] FinAffineCover.interOpens FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] divisorMVCoverSystem divisorMVComplementCoverSystem
attribute [local implicit_reducible] model complementModel

abbrev roofE12 := H_dR_support_equiv fixedCube.a.hfM
    ⟨fixedCube.whole.A.data.covM⟩ ⟨fixedCube.off.A.data.covM⟩
    fixedCube.whole.A.data.covM fixedCube.off.A.data.covM
    fixedCube.a.hom.ρ fixedCube.a.hom.hρM 12
abbrev roofE11 := H_dR_support_equiv fixedCube.d.hfM
    ⟨fixedCube.whole.D.data.covM⟩ ⟨fixedCube.off.D.data.covM⟩
    fixedCube.whole.D.data.covM fixedCube.off.D.data.covM
    fixedCube.d.hom.ρ fixedCube.d.hom.hρM 11

abbrev roofSq := (roofJ.chainMap sAmbientP5L).squareMap (1, 0) (0, 1)
abbrev roofT :=
  (divisorMVComplementCoverSystem.restrictionSystem sAmbientP5L).square (1, 0) (0, 1)
abbrev roofS :=
  (divisorMVCoverSystem.restrictionSystem sAmbientP5L).square (1, 0) (0, 1)

theorem roofT_qi : roofT.comparison.IsQuasiIso :=
  divisorMVComplementCoverSystem.restrictionSystem_excision sAmbientP5L (1, 0) (0, 1)
theorem roofS_qi : roofS.comparison.IsQuasiIso :=
  divisorMVCoverSystem.restrictionSystem_excision sAmbientP5L (1, 0) (0, 1)

theorem roof_boundary_raw (β : roofT.D.H 10) :
    ambientMVConnecting (roofE11 (KComplex.fibBoundary roofSq.d 10 β)) =
      -roofE12 (KComplex.fibBoundary roofSq.a 11
        (mayerVietorisConnecting roofT roofT_qi 10 β)) := by
  have h := cube_ambientMVConnecting_eq fixedCube QcrGysinBTDivisorRoofClose.AmbientSupportSquare_isQuasiIso
    (roofE11 (KComplex.fibBoundary roofSq.d 10 β))
  have hb := mayerVietorisConnecting_fiber_boundary roofSq roofS_qi roofT_qi β
  exact h.trans ((congrArg (fun z ↦ roofE12
      (mayerVietorisConnecting fixedCube.ambientSupport QcrGysinBTDivisorRoofClose.AmbientSupportSquare_isQuasiIso 11 z))
      (LinearEquiv.symm_apply_apply roofE11 _)).trans
    ((congrArg roofE12 hb).trans (map_neg roofE12 _)))

/-- The roof boundary of a positive overlap boundary, in canonical classes. -/
theorem roof_boundary (β : roofT.D.H 10) :
    ambientMVConnecting
      (degree10to11 (fun k ↦ H_dR_support fixedCube.d.hfM
          ⟨fixedCube.whole.D.data.covM⟩ ⟨fixedCube.off.D.data.covM⟩ k)
        (positiveConnecting fixedCube.d.hfM
          ⟨fixedCube.whole.D.data.covM⟩ ⟨fixedCube.off.D.data.covM⟩ 10
          (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
            fixedCube.off.D.data.covM 10 β))) =
      -degree11to12 (fun k ↦ H_dR_support fixedCube.a.hfM
          ⟨fixedCube.whole.A.data.covM⟩ ⟨fixedCube.off.A.data.covM⟩ k)
        (positiveConnecting fixedCube.a.hfM
          ⟨fixedCube.whole.A.data.covM⟩ ⟨fixedCube.off.A.data.covM⟩ 11
          (H_dR_equiv fixedCube.off.A.sM ⟨fixedCube.off.A.data.covM⟩
            fixedCube.off.A.data.covM 11
            (degree10to11 (fun k ↦ roofT.A.H k)
              (mayerVietorisConnecting roofT roofT_qi 10 β)))) := by
  have h10 := supportEquiv_positiveBoundary10 fixedCube.d.hfM
    ⟨fixedCube.whole.D.data.covM⟩ ⟨fixedCube.off.D.data.covM⟩
    fixedCube.whole.D.data.covM fixedCube.off.D.data.covM
    fixedCube.d.hom.ρ fixedCube.d.hom.hρM β
  have h11 := supportEquiv_positiveBoundary11 fixedCube.a.hfM
    ⟨fixedCube.whole.A.data.covM⟩ ⟨fixedCube.off.A.data.covM⟩
    fixedCube.whole.A.data.covM fixedCube.off.A.data.covM
    fixedCube.a.hom.ρ fixedCube.a.hom.hρM
    (degree10to11 (fun k ↦ roofT.A.H k) (mayerVietorisConnecting roofT roofT_qi 10 β))
  have hr := roof_boundary_raw β
  exact (congrArg ambientMVConnecting h10).symm.trans (hr.trans (congrArg Neg.neg h11))

end RoofBoundary

section ExcisionPart

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] KChainMap.mapH pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] H_dR_support H_dR_support_equiv H_dR_support_connecting H_dR_support_iso
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] ExcisionCoverQuad.ofCovers
attribute [local irreducible] H_dR_mayerVietoris positiveConnecting
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement

section RoofExcision

theorem curveSupportExcision_eq (n : ℤ) :
    curveSupportExcision n = curveSupportExcisionValue n :=
  checkedValue_eq (curveSupportExcisionValue n)

theorem curve_sup_union : projectiveCurveComplement ⊔ divisorMVOpen 0 = ⊤ := by
  rw [union_eq_neighbourhood]
  exact projectiveCurveComplement_sup_projectionNeighbourhood

section Congr

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]

theorem supportOpenCongr_symm_positiveConnecting
    (s : X ⟶ Spec (CommRingCat.of K)) (V W W' : X.Opens) (hh : W = W')
    (hWV : W ≤ V) (hW'V : W' ≤ V) (hV : Nonempty (FinAffineCover V.toScheme))
    (hW : Nonempty (FinAffineCover W.toScheme)) (hW' : Nonempty (FinAffineCover W'.toScheme))
    (n : ℤ) (c : H_dR (W'.ι ≫ s) hW' n) :
    (supportOpenCongr s V W W' hh hWV hW'V hV hW hW' (n + 1)).symm
      (positiveConnecting (jV := X.homOfLE hW'V) (sX := V.ι ≫ s)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hW' n c) =
      positiveConnecting (jV := X.homOfLE hWV) (sX := V.ι ≫ s)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hW n
        (H_dR_pullback (f := X.homOfLE (le_of_eq hh))
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hW hW' n c) := by
  subst hh
  have h1 := LinearMap.congr_fun (H_dR_pullback_hom_congr (Scheme.homOfLE_rfl X W)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (Category.id_comp _) hW hW' n) c
  have h2 := LinearMap.congr_fun (H_dR_pullback_id (W.ι ≫ s) hW n) c
  exact congrArg (positiveConnecting (jV := X.homOfLE hWV) (sX := V.ι ≫ s)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hW n) (h1.trans h2).symm

/-- Forgetting inverse excision of a positive boundary is canonical Mayer–Vietoris. -/
theorem excision_forget_canonical (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) (hX : Nonempty (FinAffineCover X))
    (hU : Nonempty (FinAffineCover U.toScheme)) (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme)) (R : ExcisionCoverQuad U V)
    (c : H_dR ((U ⊓ V).ι ≫ s) hI 11) :
    H_dR_support_to_H_dR (j := U.ι) (sX := s) rfl hX hU 12
      ((H_dR_support_excision s hUV hX hU hV hI 12).symm
        (positiveConnecting (jV := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ s)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI 11 c)) =
      H_dR_mayerVietoris s hUV hX hI R 11 c := by
  let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
  have h := H_dR_support_excision_boundary s hUV hX hU hV hI
    ((H_dR_equiv ((U ⊓ V).ι ≫ s) hI Q.CovUV 11).symm c)
  dsimp only at h
  erw [LinearEquiv.apply_symm_apply] at h
  exact h.trans ((H_dR_mayerVietoris_apply s hUV hX hI Q 11 c).symm.trans
    (LinearMap.congr_fun (H_dR_mayerVietoris_coverIndependent s hUV hX hI Q R 11) c))

end Congr

/-- Forgetting the inverse curve excision of a positive boundary at the union
vertex is the canonical Mayer–Vietoris boundary of the pair `(P, W₀)`. -/
theorem roof_excision_forget
    (R : ExcisionCoverQuad projectiveCurveComplement (divisorMVOpen 0))
    (c : H_dR ((divisorMVOpen 0 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L)
      ⟨(complementModel 0).data.covM⟩ 11) :
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        ((curveSupportExcision 12).symm
          (degree11to12 (fun k ↦ AmbientClass 0 k)
            (positiveConnecting (openAmbient_structure
              (inf_le_left : divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ divisorMVOpen 0))
              ⟨(model 0).data.covM⟩ ⟨(complementModel 0).data.covM⟩ 11 c))) =
      degree11to12 (fun k ↦ H_dR sAmbientP5L hAmbientP5L k)
        (H_dR_mayerVietoris sAmbientP5L curve_sup_union hAmbientP5L
          (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) R 11
          (H_dR_pullback (f := ambientP5L.homOfLE (le_of_eq (inf_comm
              projectiveCurveComplement (divisorMVOpen 0))))
            (by rw [← Category.assoc, Scheme.homOfLE_ι])
            (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
            ⟨(complementModel 0).data.covM⟩ 11 c)) := by
  have hval : curveSupportExcision 12 =
      (H_dR_support_excision sAmbientP5L curve_sup_union hAmbientP5L
        (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
        (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) 12).toEquiv.trans
      (supportOpenCongr sAmbientP5L (divisorMVOpen 0)
        (projectiveCurveComplement ⊓ divisorMVOpen 0)
        (divisorMVOpen 0 ⊓ projectiveCurveComplement)
        (inf_comm _ _) inf_le_right inf_le_left ⟨(model 0).data.covM⟩
        (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
        ⟨(complementModel 0).data.covM⟩ 12) :=
    (curveSupportExcision_eq 12).trans rfl
  have hσ := supportOpenCongr_symm_positiveConnecting sAmbientP5L (divisorMVOpen 0)
    (projectiveCurveComplement ⊓ divisorMVOpen 0)
    (divisorMVOpen 0 ⊓ projectiveCurveComplement)
    (inf_comm _ _) inf_le_right inf_le_left ⟨(model 0).data.covM⟩
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
    ⟨(complementModel 0).data.covM⟩ 11 c
  have hc := excision_forget_canonical sAmbientP5L curve_sup_union hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) R
    (H_dR_pullback (f := ambientP5L.homOfLE (le_of_eq (inf_comm
        projectiveCurveComplement (divisorMVOpen 0))))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
      ⟨(complementModel 0).data.covM⟩ 11 c)
  rw [hval]
  exact (congrArg (fun z ↦ H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
      (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
      ((H_dR_support_excision sAmbientP5L curve_sup_union hAmbientP5L
        (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
        (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) 12).symm z)) hσ).trans hc

/-- The same formula for the negative of a positive boundary. -/
theorem roof_excision_forget_neg
    (R : ExcisionCoverQuad projectiveCurveComplement (divisorMVOpen 0))
    (c : H_dR ((divisorMVOpen 0 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L)
      ⟨(complementModel 0).data.covM⟩ 11) :
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        ((curveSupportExcision 12).symm
          (-degree11to12 (fun k ↦ AmbientClass 0 k)
            (positiveConnecting (openAmbient_structure
              (inf_le_left : divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ divisorMVOpen 0))
              ⟨(model 0).data.covM⟩ ⟨(complementModel 0).data.covM⟩ 11 c))) =
      -degree11to12 (fun k ↦ H_dR sAmbientP5L hAmbientP5L k)
        (H_dR_mayerVietoris sAmbientP5L curve_sup_union hAmbientP5L
          (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) R 11
          (H_dR_pullback (f := ambientP5L.homOfLE (le_of_eq (inf_comm
              projectiveCurveComplement (divisorMVOpen 0))))
            (by rw [← Category.assoc, Scheme.homOfLE_ι])
            (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
            ⟨(complementModel 0).data.covM⟩ 11 c)) := by
  have h := roof_excision_forget R (-c)
  rw [map_neg, map_neg, map_neg] at h
  exact h

end RoofExcision

end ExcisionPart

section MonicPart

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] KChainMap.mapH pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] H_dR_support H_dR_support_equiv H_dR_support_connecting H_dR_support_iso
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] ExcisionCoverQuad.ofCovers
attribute [local irreducible] AffineOpenCoverSystem.Inclusion.globalSupportEquiv
attribute [local irreducible] H_dR_mayerVietoris positiveConnecting
attribute [local irreducible] finiteAffineGlobalSupportEquiv
attribute [local irreducible] supportSystemMayerVietorisConnecting
attribute [local irreducible] regularImmersionCoverPullbackIso affineIntersectionCoverSystem

section MonicSide

abbrev curveOverlapOffOpen : ambientP5L.Opens := monicOverlapOpen ⊓ projectiveCurveComplement

/-- Stage A: enlargement of a positive boundary is the positive boundary of the restriction. -/
theorem enlarge_positiveBoundary
    (b : H_dR (curveOverlapOffOpen.ι ≫ sAmbientP5L) (hProjectiveOpen curveOverlapOffOpen) 10) :
    QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
      (degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) k)
        (positiveConnecting (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) 10 b)) =
      monicOverlapSupportEquiv
        (degree10to11 (fun k ↦ H_dR_support (j := monicOverlapComplement.ι)
            (sX := monicOverlapOpen.ι ≫ sAmbientP5L) rfl hMonicOverlap hMonicOverlapComplement k)
          (positiveConnecting (jV := monicOverlapComplement.ι)
            (sX := monicOverlapOpen.ι ≫ sAmbientP5L) rfl hMonicOverlap hMonicOverlapComplement 10
            (H_dR_pullback monicToCurveOff_structure hMonicOverlapComplement
              (hProjectiveOpen curveOverlapOffOpen) 10 b))) := by
  exact congrArg monicOverlapSupportEquiv
    (supportEnlargeAlong_positiveConnecting
      (jV := ambientP5L.homOfLE
        (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
      (jU := monicToCurveOff) (j := monicOverlapComplement.ι)
      (openAmbient_structure inf_le_left) monicToCurveOff_structure
      (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen)
      hMonicOverlapComplement rfl monicToCurveOff_comp 10 b)

/-- The coherent overlap cochain class of a canonical class on the monic overlap complement. -/
abbrev overlapBeta
    (b' : H_dR (monicOverlapComplement.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L)
      hMonicOverlapComplement 10) :
    (cechDeRhamComplex projectionOverlapStructure projectionOverlapCover).H 10 :=
  (H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩ projectionOverlapCover 10).symm
    (H_dR_pullback complementOverlapIso_structure ⟨projectionOverlapCover⟩
      hMonicOverlapComplement 10 b')

/-- Stage B: the coherent presentation of a positive boundary on the monic overlap. -/
theorem monicOverlapSupportEquiv_boundary
    (b' : H_dR (monicOverlapComplement.ι ≫ monicOverlapOpen.ι ≫ sAmbientP5L)
      hMonicOverlapComplement 10) :
    monicOverlapSupportEquiv
        (degree10to11 (fun k ↦ H_dR_support (j := monicOverlapComplement.ι)
            (sX := monicOverlapOpen.ι ≫ sAmbientP5L) rfl hMonicOverlap hMonicOverlapComplement k)
          (positiveConnecting (jV := monicOverlapComplement.ι)
            (sX := monicOverlapOpen.ι ≫ sAmbientP5L) rfl hMonicOverlap hMonicOverlapComplement
            10 b')) =
      H_dR_support_equiv
        (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
        ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩
        projectionAmbientOverlapCover projectionOverlapCover projectionInclusion.index
        (projectionInclusion.cover_le (projectionOverlapLabel)) 11
        (KComplex.fibBoundary (pullbackChainMap
          (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
          projectionOverlapCover projectionAmbientOverlapCover projectionInclusion.index
          (projectionInclusion.cover_le (projectionOverlapLabel))) 10
          (overlapBeta b')) := by
  have hc := H_dR_support_iso_connecting
    (j₂ := monicOverlapComplement.ι) (sX₂ := monicOverlapOpen.ι ≫ sAmbientP5L)
    (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
    rfl ambientOverlapIso complementOverlapIso ambientOverlapIso_structure complementOverlapIso_structure
    complementOverlapIso_square ⟨projectionAmbientOverlapCover⟩ hMonicOverlap
    ⟨projectionOverlapCover⟩ hMonicOverlapComplement 11 b'
  rw [← positiveConnecting10_eq, ← positiveConnecting10_eq] at hc
  change monicOverlapSupportEquiv
    (positiveConnecting (jV := monicOverlapComplement.ι)
      (sX := monicOverlapOpen.ι ≫ sAmbientP5L) rfl hMonicOverlap hMonicOverlapComplement 10 b') = _
  rw [monicOverlapSupportEquiv_eq]
  exact hc.trans
    ((supportEquiv_positiveBoundary10
      (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
      ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩ projectionAmbientOverlapCover
      projectionOverlapCover projectionInclusion.index
      (projectionInclusion.cover_le (projectionOverlapLabel)) (overlapBeta b')).trans
        (congrArg (positiveConnecting
          (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
          ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩ 10)
          ((H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩
            projectionOverlapCover 10).apply_symm_apply _))).symm

/-- The coherent complement Mayer–Vietoris class of an arbitrary overlap cochain class. -/
abbrev unionConnectingClass
    (β : (cechDeRhamComplex projectionOverlapStructure projectionOverlapCover).H 10) :
    (cechDeRhamComplex projectionUnionStructure projectionUnionCover).H 11 :=
  degree10to11 (fun n ↦ (cechDeRhamComplex projectionUnionStructure projectionUnionCover).H n)
    (mayerVietorisConnecting ((projectionComplementSystem.restrictionSystem projectionStructure).square
      (projectionLabel 0) (projectionLabel 1))
      (projectionComplementSystem.restrictionSystem_excision projectionStructure
        (projectionLabel 0) (projectionLabel 1)) 10 β)

/-- Stage C: the global coherent boundary of an arbitrary overlap boundary class. -/
theorem projectionGlobalMV_boundary
    (β : (cechDeRhamComplex projectionOverlapStructure projectionOverlapCover).H 10) :
    projectionGlobalMV
      (H_dR_support_equiv
        (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
        ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩
        projectionAmbientOverlapCover projectionOverlapCover projectionInclusion.index
        (projectionInclusion.cover_le (projectionOverlapLabel)) 11
        (KComplex.fibBoundary (pullbackChainMap
          (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
          projectionOverlapCover projectionAmbientOverlapCover projectionInclusion.index
          (projectionInclusion.cover_le (projectionOverlapLabel))) 10 β)) =
      -projectionPositiveBoundary12
        (H_dR_pullback (f := (projectiveProjectionNeighbourhood.toScheme.isoOfEq
            projectionComplement_union_open).inv)
          (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι])
          ⟨projectionComplementCover⟩ ⟨projectionUnionCover⟩ 11
          (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
            (unionConnectingClass β))) := by
  have hi := (supportEquiv_boundary10_raw projectionInclusion projectionStructure
    (projectionOverlapLabel) β).symm
  have hb := supportSystemGlobalBoundary12 projectionInclusion projectionStructure
    (projectionLabel 0) (projectionLabel 1) projectionMonicComplement
    projectionAmbient_union_open projectionComplement_union_open
    (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionComplementCover⟩ β
  exact (congrArg projectionGlobalMV hi).trans hb

/-- The first canonical Mayer–Vietoris class attached to an overlap cochain class. -/
abbrev firstCanonicalClass
    (β : (cechDeRhamComplex projectionOverlapStructure projectionOverlapCover).H 10) :
    H_dR firstStructure ⟨monicQuad.CovUV⟩ 11 :=
  degree10to11 (fun k ↦ H_dR firstStructure ⟨monicQuad.CovUV⟩ k)
    (H_dR_mayerVietoris firstStructure firstOpen_covers ⟨monicQuad.CovUV⟩
      ⟨firstQuad.CovUV⟩ firstQuad 10
      (H_dR_pullback projectionQuadIso.overI ⟨firstQuad.CovUV⟩ ⟨projectionOverlapCover⟩ 10
        (H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩ projectionOverlapCover 10 β)))

/-- Stages D–E: transport of the coherent union class to the canonical intersection. -/
theorem unionConnectingClass_global
    (β : (cechDeRhamComplex projectionOverlapStructure projectionOverlapCover).H 10) :
    H_dR_pullback (f := (projectiveProjectionNeighbourhood.toScheme.isoOfEq
        projectionComplement_union_open).inv)
      (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι])
      ⟨projectionComplementCover⟩ ⟨projectionUnionCover⟩ 11
      (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
        (unionConnectingClass β)) =
      H_dR_pullback (complementIntersectionIso_comp_structure sAmbientP5L
        monicComplementUnion projectiveProjectionNeighbourhood)
        ⟨projectionComplementCover⟩ ⟨monicQuad.CovUV⟩ 11 (firstCanonicalClass β) := by
  have ht : H_dR_pullback projectionQuadIso.overX ⟨monicQuad.CovUV⟩ ⟨projectionUnionCover⟩ 11
      (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
        (unionConnectingClass β)) = firstCanonicalClass β :=
    projectionQuadIso.mayerVietoris_natural10 (K := GenericField) firstQuad firstOpen_covers
      ⟨monicQuad.CovUV⟩ ⟨firstQuad.CovUV⟩ ⟨projectionUnionCover⟩ ⟨projectionOverlapCover⟩ β
  have h := congrArg (H_dR_pullback (complementIntersectionIso_comp_structure sAmbientP5L
    monicComplementUnion projectiveProjectionNeighbourhood)
    ⟨projectionComplementCover⟩ ⟨monicQuad.CovUV⟩ 11) ht
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp
    (complementIntersectionIso_comp_structure sAmbientP5L monicComplementUnion
      projectiveProjectionNeighbourhood)
    projectionQuadIso.overX ⟨projectionComplementCover⟩ ⟨monicQuad.CovUV⟩
    ⟨projectionUnionCover⟩ 11] at h
  exact (LinearMap.congr_fun (H_dR_pullback_hom_congr projection_global_inverse_eq
    ((Category.assoc _ _ _).trans
      ((congrArg (fun f ↦ (complementIntersectionIso monicComplementUnion
          projectiveProjectionNeighbourhood).hom ≫ f)
        projectionQuadIso.overX).trans
        (complementIntersectionIso_comp_structure sAmbientP5L monicComplementUnion
          projectiveProjectionNeighbourhood)))
    (by rw [← Category.assoc, Scheme.isoOfEq_inv_ι])
    ⟨projectionComplementCover⟩ ⟨projectionUnionCover⟩ 11)
      (H_dR_equiv projectionUnionStructure ⟨projectionUnionCover⟩ projectionUnionCover 11
        (unionConnectingClass β))).symm.trans h

/-- Stage F: `δ_MV` of a coherent overlap boundary class. -/
theorem δ_MV_coherent_boundary
    (β : (cechDeRhamComplex projectionOverlapStructure projectionOverlapCover).H 10) :
    δ_MV (H_dR_support_equiv
        (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
        ⟨projectionAmbientOverlapCover⟩ ⟨projectionOverlapCover⟩
        projectionAmbientOverlapCover projectionOverlapCover projectionInclusion.index
        (projectionInclusion.cover_le (projectionOverlapLabel)) 11
        (KComplex.fibBoundary (pullbackChainMap
          (supportInclusion_structure projectionInclusion projectionStructure (projectionOverlapLabel))
          projectionOverlapCover projectionAmbientOverlapCover projectionInclusion.index
          (projectionInclusion.cover_le (projectionOverlapLabel))) 10 β)) =
      -degree11to12 (fun k ↦ H_dR sAmbientP5L hAmbientP5L k)
        (H_dR_mayerVietoris sAmbientP5L monicComplement_sup_projectionNeighbourhood
          hAmbientP5L ⟨monicQuad.CovUV⟩ monicQuad 11 (firstCanonicalClass β)) := by
  have hg := (projectionGlobalMV_boundary β).trans
    (congrArg (fun c ↦ -projectionPositiveBoundary12 c) (unionConnectingClass_global β))
  exact δ_MV_of_boundary _ (firstCanonicalClass β)
    ((monicMayerVietorisConnecting_global _).trans
      (congrArg (monicSupportExcision 12).symm hg))

theorem monicToCurveOff_ι :
    monicToCurveOff ≫ curveOverlapOffOpen.ι = monicOverlapComplement.ι ≫ monicOverlapOpen.ι := by
  rw [← monicToCurveOff_comp, Category.assoc, Scheme.homOfLE_ι]

theorem overlapComposite_structure :
    (complementOverlapIso.hom ≫ monicToCurveOff) ≫ curveOverlapOffOpen.ι ≫ sAmbientP5L =
      projectionOverlapStructure := by
  rw [Category.assoc, monicToCurveOff_structure]
  exact complementOverlapIso_structure

/-- Stage G: the coherent overlap class of the restricted class is its pullback along any
ambient-compatible open immersion of the first overlap. -/
theorem overlapBeta_pullback
    (θ : firstOverlapScheme ⟶ curveOverlapOffOpen.toScheme)
    (hθ : θ ≫ curveOverlapOffOpen.ι = firstOverlapAmbient)
    (hθs : θ ≫ curveOverlapOffOpen.ι ≫ sAmbientP5L = firstOverlapStructure)
    (b : H_dR (curveOverlapOffOpen.ι ≫ sAmbientP5L) (hProjectiveOpen curveOverlapOffOpen) 10) :
    H_dR_pullback projectionQuadIso.overI ⟨firstQuad.CovUV⟩ ⟨projectionOverlapCover⟩ 10
      (H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩ projectionOverlapCover 10
        (overlapBeta (H_dR_pullback monicToCurveOff_structure hMonicOverlapComplement
          (hProjectiveOpen curveOverlapOffOpen) 10 b))) =
      H_dR_pullback hθs ⟨firstQuad.CovUV⟩ (hProjectiveOpen curveOverlapOffOpen) 10 b := by
  have hmor : projectionOverlapIso.hom ≫ complementOverlapIso.hom ≫ monicToCurveOff = θ := by
    apply (cancel_mono curveOverlapOffOpen.ι).mp
    rw [hθ, Category.assoc, Category.assoc, monicToCurveOff_ι, complementOverlapIso_fac,
      projectionOverlapIso_fac]
  have e1 := (H_dR_equiv projectionOverlapStructure ⟨projectionOverlapCover⟩
    projectionOverlapCover 10).apply_symm_apply
      (H_dR_pullback complementOverlapIso_structure ⟨projectionOverlapCover⟩
        hMonicOverlapComplement 10
        (H_dR_pullback monicToCurveOff_structure hMonicOverlapComplement
          (hProjectiveOpen curveOverlapOffOpen) 10 b))
  have c1 := LinearMap.congr_fun (H_dR_pullback_comp complementOverlapIso_structure
    monicToCurveOff_structure ⟨projectionOverlapCover⟩ hMonicOverlapComplement
    (hProjectiveOpen curveOverlapOffOpen) 10) b
  have c2 := LinearMap.congr_fun (H_dR_pullback_comp projectionQuadIso.overI
    overlapComposite_structure ⟨firstQuad.CovUV⟩ ⟨projectionOverlapCover⟩
    (hProjectiveOpen curveOverlapOffOpen) 10) b
  exact (congrArg (H_dR_pullback projectionQuadIso.overI ⟨firstQuad.CovUV⟩
    ⟨projectionOverlapCover⟩ 10) (e1.trans c1.symm)).trans
    (c2.symm.trans (LinearMap.congr_fun (H_dR_pullback_hom_congr hmor
      (by rw [Category.assoc, overlapComposite_structure]; exact projectionQuadIso.overI)
      hθs ⟨firstQuad.CovUV⟩ (hProjectiveOpen curveOverlapOffOpen) 10) b))

/-- Monic side: `δ_MV` of the enlargement of a positive overlap boundary is minus
the iterated canonical Mayer–Vietoris boundary of the restricted class. -/
theorem δ_MV_enlarge_boundary
    (θ : firstOverlapScheme ⟶ curveOverlapOffOpen.toScheme)
    (hθ : θ ≫ curveOverlapOffOpen.ι = firstOverlapAmbient)
    (hθs : θ ≫ curveOverlapOffOpen.ι ≫ sAmbientP5L = firstOverlapStructure)
    (b : H_dR (curveOverlapOffOpen.ι ≫ sAmbientP5L) (hProjectiveOpen curveOverlapOffOpen) 10) :
    δ_MV (QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
      (degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) k)
        (positiveConnecting (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) 10 b))) =
      -degree11to12 (fun k ↦ H_dR sAmbientP5L hAmbientP5L k)
        (H_dR_mayerVietoris sAmbientP5L monicComplement_sup_projectionNeighbourhood
          hAmbientP5L ⟨monicQuad.CovUV⟩ monicQuad 11
          (degree10to11 (fun k ↦ H_dR firstStructure ⟨monicQuad.CovUV⟩ k)
            (H_dR_mayerVietoris firstStructure firstOpen_covers ⟨monicQuad.CovUV⟩
              ⟨firstQuad.CovUV⟩ firstQuad 10
              (H_dR_pullback hθs ⟨firstQuad.CovUV⟩ (hProjectiveOpen curveOverlapOffOpen) 10 b)))) := by
  have hA := enlarge_positiveBoundary b
  have hB := monicOverlapSupportEquiv_boundary
    (H_dR_pullback monicToCurveOff_structure hMonicOverlapComplement
      (hProjectiveOpen curveOverlapOffOpen) 10 b)
  exact (congrArg δ_MV (hA.trans hB)).trans ((δ_MV_coherent_boundary _).trans
    (congrArg (fun z ↦ -degree11to12 (fun k ↦ H_dR sAmbientP5L hAmbientP5L k)
      (H_dR_mayerVietoris sAmbientP5L monicComplement_sup_projectionNeighbourhood
        hAmbientP5L ⟨monicQuad.CovUV⟩ monicQuad 11
        (degree10to11 (fun k ↦ H_dR firstStructure ⟨monicQuad.CovUV⟩ k)
          (H_dR_mayerVietoris firstStructure firstOpen_covers ⟨monicQuad.CovUV⟩
            ⟨firstQuad.CovUV⟩ firstQuad 10 z))))
      (overlapBeta_pullback θ hθ hθs b)))

end MonicSide

end MonicPart

section AssemblyPart

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_equiv H_dR_pullback
attribute [local irreducible] KChainMap.mapH pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] H_dR_support H_dR_support_equiv H_dR_support_connecting H_dR_support_iso
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] ExcisionCoverQuad.ofCovers
attribute [local irreducible] H_dR_mayerVietoris positiveConnecting mayerVietorisConnecting
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveDivisorCover projectiveRestrictedCover
attribute [local irreducible] regularImmersionCoverPullbackIso
attribute [local implicit_reducible] divisorMVCover divisorMVComplementCover
attribute [local implicit_reducible] FinAffineCover.interOpens FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] divisorMVCoverSystem divisorMVComplementCoverSystem
attribute [local implicit_reducible] model complementModel

section Assembly

abbrev roofE := divisorMVComplementCoverSystem
abbrev roofUnion : ambientP5L.Opens := roofE.open_ ((1, 0) ⊔ (0, 1))
abbrev roofLeft := selfLeft roofE (1, 0) (0, 1)
abbrev roofRight := selfRight roofE (1, 0) (0, 1)
abbrev roofQ := selfQuadIso (K := GenericField) roofE (1, 0) (0, 1) sAmbientP5L
abbrev roofUnionStructure := roofUnion.ι ≫ sAmbientP5L

theorem roof_cover : roofLeft ⊔ roofRight = ⊤ := self_cover roofE (1, 0) (0, 1)

def roofInnerQuad : ExcisionCoverQuad roofLeft roofRight :=
  ExcisionCoverQuad.ofCovers roof_cover
    (regularImmersionCoverPullbackIso roofQ.eU (roofE.cover (1, 0)))
    (regularImmersionCoverPullbackIso roofQ.eV (roofE.cover (0, 1)))

theorem hRoofUnion : Nonempty (FinAffineCover roofUnion.toScheme) :=
  ⟨roofE.cover ((1, 0) ⊔ (0, 1))⟩

/-- The inner roof Mayer–Vietoris class in canonical form. -/
theorem roof_inner_canonical (β : roofT.D.H 10) :
    H_dR_equiv fixedCube.off.A.sM ⟨fixedCube.off.A.data.covM⟩ fixedCube.off.A.data.covM 11
        (degree10to11 (fun k ↦ roofT.A.H k) (mayerVietorisConnecting roofT roofT_qi 10 β)) =
      degree10to11 (fun k ↦ H_dR roofUnionStructure hRoofUnion k)
        (H_dR_mayerVietoris roofUnionStructure roof_cover hRoofUnion ⟨roofInnerQuad.CovUV⟩
          roofInnerQuad 10
          (H_dR_pullback roofQ.overI ⟨roofInnerQuad.CovUV⟩ ⟨roofE.cover ((1, 0) ⊓ (0, 1))⟩ 10
            (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
              fixedCube.off.D.data.covM 10 β))) := by
  have h := roofQ.mayerVietoris_natural10 roofInnerQuad roof_cover hRoofUnion
    ⟨roofInnerQuad.CovUV⟩ hRoofUnion ⟨roofE.cover ((1, 0) ⊓ (0, 1))⟩ β
  have hid : ∀ z : H_dR roofUnionStructure hRoofUnion 11,
      H_dR_pullback roofQ.overX hRoofUnion hRoofUnion 11 z = z := fun z ↦
    (LinearMap.congr_fun (H_dR_pullback_hom_congr
      (selfQuadIso_eX_hom roofE (1, 0) (0, 1) sAmbientP5L) roofQ.overX (Category.id_comp _)
      hRoofUnion hRoofUnion 11) z).trans
      (LinearMap.congr_fun (H_dR_pullback_id roofUnionStructure hRoofUnion 11) z)
  exact (hid _).symm.trans h

theorem monicIntersection_le_roofUnion : monicIntersectionOpen ≤ roofUnion :=
  show monicIntersectionOpen ≤ divisorMVOpen 0 ⊓ projectiveCurveComplement from
    le_inf (inf_le_right.trans (le_of_eq union_eq_neighbourhood.symm))
      (inf_le_left.trans monicComplementUnion_le_curveComplement)

abbrev roofKappa : monicIntersectionOpen.toScheme ⟶ roofUnion.toScheme :=
  ambientP5L.homOfLE monicIntersection_le_roofUnion

theorem roofKappa_structure : roofKappa ≫ roofUnionStructure = firstStructure := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

theorem firstOpen_le_left : firstOpen 0 ≤ roofKappa ⁻¹ᵁ roofLeft := by
  intro x hx
  rw [firstOpen_eq_projection] at hx
  change x ∈ roofKappa ⁻¹ᵁ roofUnion.ι ⁻¹ᵁ roofE.open_ (1, 0)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  exact ⟨hx, monicComplementUnion_le_curveComplement x.2.1⟩

theorem firstOpen_le_right : firstOpen 1 ≤ roofKappa ⁻¹ᵁ roofRight := by
  intro x hx
  rw [firstOpen_eq_projection] at hx
  change x ∈ roofKappa ⁻¹ᵁ roofUnion.ι ⁻¹ᵁ roofE.open_ (0, 1)
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  exact ⟨hx, monicComplementUnion_le_curveComplement x.2.1⟩

theorem firstOverlap_le : firstOpen 0 ⊓ firstOpen 1 ≤ roofKappa ⁻¹ᵁ (roofLeft ⊓ roofRight) :=
  fun _ hx ↦ ⟨firstOpen_le_left hx.1, firstOpen_le_right hx.2⟩

abbrev roofJU := roofKappa.resLE roofLeft (firstOpen 0) firstOpen_le_left
abbrev roofJV := roofKappa.resLE roofRight (firstOpen 1) firstOpen_le_right
abbrev roofJUV := roofKappa.resLE (roofLeft ⊓ roofRight) (firstOpen 0 ⊓ firstOpen 1)
  firstOverlap_le

theorem roofJUV_left :
    roofJUV ≫ roofUnion.toScheme.homOfLE (inf_le_left : roofLeft ⊓ roofRight ≤ roofLeft) =
      monicIntersectionOpen.toScheme.homOfLE
        (inf_le_left : firstOpen 0 ⊓ firstOpen 1 ≤ firstOpen 0) ≫ roofJU := by
  apply (cancel_mono roofLeft.ι).mp
  simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]

theorem roofJUV_right :
    roofJUV ≫ roofUnion.toScheme.homOfLE (inf_le_right : roofLeft ⊓ roofRight ≤ roofRight) =
      monicIntersectionOpen.toScheme.homOfLE
        (inf_le_right : firstOpen 0 ⊓ firstOpen 1 ≤ firstOpen 1) ≫ roofJV := by
  apply (cancel_mono roofRight.ι).mp
  simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]

theorem roofJUV_structure :
    roofJUV ≫ (roofLeft ⊓ roofRight).ι ≫ roofUnionStructure =
      (firstOpen 0 ⊓ firstOpen 1).ι ≫ firstStructure := by
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, roofKappa_structure]

/-- The overlap comparison map from the first monic overlap to the curve-off overlap. -/
abbrev roofTheta : firstOverlapScheme ⟶ curveOverlapOffOpen.toScheme :=
  roofJUV ≫ roofQ.eI.hom

theorem roofTheta_fac : roofTheta ≫ curveOverlapOffOpen.ι = firstOverlapAmbient := by
  have h := selfQuadIso_eI_fac (K := GenericField) roofE (1, 0) (0, 1) sAmbientP5L
  calc roofTheta ≫ curveOverlapOffOpen.ι
      = roofJUV ≫ (roofQ.eI.hom ≫ (roofE.open_ ((1, 0) ⊓ (0, 1))).ι) := Category.assoc _ _ _
    _ = roofJUV ≫ ((roofLeft ⊓ roofRight).ι ≫ roofUnion.ι) := congrArg (fun f ↦ roofJUV ≫ f) h
    _ = firstOverlapAmbient := by
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Scheme.homOfLE_ι]

theorem roofTheta_structure :
    roofTheta ≫ curveOverlapOffOpen.ι ≫ sAmbientP5L = firstOverlapStructure := by
  rw [← Category.assoc, roofTheta_fac, Category.assoc]

def roofOuterQuad : ExcisionCoverQuad projectiveCurveComplement (divisorMVOpen 0) :=
  ExcisionCoverQuad.ofCovers curve_sup_union
    (Classical.choice (hProjectiveOpen projectiveCurveComplement))
    (Classical.choice (hProjectiveOpen (divisorMVOpen 0)))

theorem neighbourhood_le_union : projectiveProjectionNeighbourhood ≤ divisorMVOpen 0 :=
  le_of_eq union_eq_neighbourhood.symm

/-- Outer comparison: the canonical boundary of `(P, W₀)` restricts to that of `(M, N)`. -/
theorem outer_mv_restrict
    (c : H_dR ((projectiveCurveComplement ⊓ divisorMVOpen 0).ι ≫ sAmbientP5L)
      (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) 11) :
    H_dR_mayerVietoris sAmbientP5L curve_sup_union hAmbientP5L
        (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) roofOuterQuad 11 c =
      H_dR_mayerVietoris sAmbientP5L monicComplement_sup_projectionNeighbourhood
        hAmbientP5L ⟨monicQuad.CovUV⟩ monicQuad 11
        (H_dR_pullback (f := ambientP5L.homOfLE
            (inf_le_inf monicComplementUnion_le_curveComplement neighbourhood_le_union))
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨monicQuad.CovUV⟩
          (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) 11 c) := by
  have h := H_dR_mayerVietoris_restrict (sX := sAmbientP5L) (sY := sAmbientP5L)
    (𝟙 ambientP5L) (ambientP5L.homOfLE monicComplementUnion_le_curveComplement)
    (ambientP5L.homOfLE neighbourhood_le_union)
    (ambientP5L.homOfLE
      (inf_le_inf monicComplementUnion_le_curveComplement neighbourhood_le_union))
    (Category.id_comp _)
    (by rw [Scheme.homOfLE_ι, Category.comp_id])
    (by rw [Scheme.homOfLE_ι, Category.comp_id])
    (by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE])
    (by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    curve_sup_union monicComplement_sup_projectionNeighbourhood hAmbientP5L hAmbientP5L
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) ⟨monicQuad.CovUV⟩
    roofOuterQuad monicQuad 11 c
  exact (LinearMap.congr_fun (H_dR_pullback_id sAmbientP5L hAmbientP5L (11 + 1)) _).symm.trans h

/-- Inner comparison: the canonical boundary of the roof pair restricts to that
of the first monic pair. -/
theorem inner_mv_restrict
    (c : H_dR ((roofLeft ⊓ roofRight).ι ≫ roofUnionStructure) ⟨roofInnerQuad.CovUV⟩ 10) :
    H_dR_pullback roofKappa_structure ⟨monicQuad.CovUV⟩ hRoofUnion (10 + 1)
        (H_dR_mayerVietoris roofUnionStructure roof_cover hRoofUnion ⟨roofInnerQuad.CovUV⟩
          roofInnerQuad 10 c) =
      H_dR_mayerVietoris firstStructure firstOpen_covers ⟨monicQuad.CovUV⟩
        ⟨firstQuad.CovUV⟩ firstQuad 10
        (H_dR_pullback roofJUV_structure ⟨firstQuad.CovUV⟩ ⟨roofInnerQuad.CovUV⟩ 10 c) :=
  H_dR_mayerVietoris_restrict roofKappa roofJU roofJV roofJUV roofKappa_structure
    (Scheme.Hom.resLE_comp_ι _ _) (Scheme.Hom.resLE_comp_ι _ _) roofJUV_left roofJUV_right
    roofJUV_structure roof_cover firstOpen_covers hRoofUnion ⟨monicQuad.CovUV⟩
    ⟨roofInnerQuad.CovUV⟩ ⟨firstQuad.CovUV⟩ roofInnerQuad firstQuad 10 c

attribute [local irreducible] δ_MV QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
attribute [local irreducible] H_dR_support_to_H_dR curveSupportExcision
attribute [local irreducible] ambientMVConnecting Core.Cube.ambientMVConnecting
attribute [local irreducible] monicMayerVietorisConnecting

/-- The endpoint identity on positive overlap boundaries. -/
theorem endpoint_of_boundary
    (b : H_dR ((monicOverlapOpen ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L) (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) 10) :
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        ((curveSupportExcision 12).symm (ambientMVConnecting
          (degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
              (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
              (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) k)
            (positiveConnecting (openAmbient_structure
              (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
              (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) 10 b)))) =
      δ_MV (QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge
        (degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
            (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
            (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) k)
          (positiveConnecting (openAmbient_structure
            (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
            (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) 10 b))) := by
  obtain ⟨β, rfl⟩ : ∃ β : roofT.D.H 10, H_dR_equiv fixedCube.off.D.sM
      ⟨fixedCube.off.D.data.covM⟩ fixedCube.off.D.data.covM 10 β = b :=
    ⟨_, LinearEquiv.apply_symm_apply _ b⟩
  let c₀ : H_dR ((divisorMVOpen 0 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L)
      ⟨(complementModel 0).data.covM⟩ 11 :=
    H_dR_equiv fixedCube.off.A.sM ⟨fixedCube.off.A.data.covM⟩ fixedCube.off.A.data.covM 11
      (degree10to11 (fun k ↦ roofT.A.H k) (mayerVietorisConnecting roofT roofT_qi 10 β))
  have hswap : ambientP5L.homOfLE (le_of_eq (inf_comm projectiveCurveComplement
      (divisorMVOpen 0))) ≫ (divisorMVOpen 0 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L =
      (projectiveCurveComplement ⊓ divisorMVOpen 0).ι ≫ sAmbientP5L := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  have hjout : ambientP5L.homOfLE
      (inf_le_inf monicComplementUnion_le_curveComplement neighbourhood_le_union) ≫
      (projectiveCurveComplement ⊓ divisorMVOpen 0).ι ≫ sAmbientP5L = firstStructure := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  have hX : (degree10to11 (fun k ↦ H_dR_support fixedCube.d.hfM
        ⟨fixedCube.whole.D.data.covM⟩ ⟨fixedCube.off.D.data.covM⟩ k)
      (positiveConnecting fixedCube.d.hfM
        ⟨fixedCube.whole.D.data.covM⟩ ⟨fixedCube.off.D.data.covM⟩ 10
        (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
          fixedCube.off.D.data.covM 10 β)) : AmbientClass 3 11) =
      degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) k)
        (positiveConnecting (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) 10
          (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
            fixedCube.off.D.data.covM 10 β)) := rfl
  have h1 := roof_boundary β
  have h2 := roof_excision_forget_neg roofOuterQuad c₀
  have hL := (congrArg (fun z : AmbientClass 0 12 ↦
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
    (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
    ((curveSupportExcision 12).symm z)) h1).trans h2
  have hL' := (congrArg (fun z : AmbientClass 3 11 ↦
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι)
    (sX := sAmbientP5L) rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
    ((curveSupportExcision 12).symm (ambientMVConnecting z))) hX).symm.trans hL
  have hR := δ_MV_enlarge_boundary roofTheta roofTheta_fac roofTheta_structure
    (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩ fixedCube.off.D.data.covM 10 β)
  have hX2 : (degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
            (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
            (hProjectiveOpen monicOverlapOpen)
            (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) k)
          (positiveConnecting (openAmbient_structure
            (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
            (hProjectiveOpen monicOverlapOpen)
            (hProjectiveOpen (monicOverlapOpen ⊓ projectiveCurveComplement)) 10
            (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
            fixedCube.off.D.data.covM 10 β))) =
      degree10to11 (fun k ↦ H_dR_support (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) k)
        (positiveConnecting (openAmbient_structure
          (inf_le_left : monicOverlapOpen ⊓ projectiveCurveComplement ≤ monicOverlapOpen))
          (hProjectiveOpen monicOverlapOpen) (hProjectiveOpen curveOverlapOffOpen) 10
          (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
            fixedCube.off.D.data.covM 10 β)) := rfl
  have hR' := (congrArg (fun z ↦ δ_MV (QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge z))
    hX2).trans hR
  have e1 := outer_mv_restrict (H_dR_pullback hswap
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
    ⟨(complementModel 0).data.covM⟩ 11 c₀)
  have hκs : ambientP5L.homOfLE ((inf_le_inf monicComplementUnion_le_curveComplement
      neighbourhood_le_union).trans (le_of_eq (inf_comm projectiveCurveComplement
      (divisorMVOpen 0)))) ≫ (divisorMVOpen 0 ⊓ projectiveCurveComplement).ι ≫ sAmbientP5L =
      firstStructure := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  have hκ := (LinearMap.congr_fun (H_dR_pullback_comp hjout hswap ⟨monicQuad.CovUV⟩
      (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
      ⟨(complementModel 0).data.covM⟩ 11) c₀).symm.trans
      (LinearMap.congr_fun (H_dR_pullback_hom_congr (Scheme.homOfLE_homOfLE _ _ _)
        ((Category.assoc _ _ _).trans ((congrArg (fun t ↦ ambientP5L.homOfLE
          (inf_le_inf monicComplementUnion_le_curveComplement neighbourhood_le_union) ≫ t)
          hswap).trans hjout)) hκs
        ⟨monicQuad.CovUV⟩ ⟨(complementModel 0).data.covM⟩ 11) c₀)
  have hA := roof_inner_canonical β
  have hC := inner_mv_restrict (H_dR_pullback roofQ.overI ⟨roofInnerQuad.CovUV⟩
    ⟨roofE.cover ((1, 0) ⊓ (0, 1))⟩ 10
    (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
            fixedCube.off.D.data.covM 10 β))
  have hθ := (LinearMap.congr_fun (H_dR_pullback_comp roofJUV_structure roofQ.overI
    ⟨firstQuad.CovUV⟩ ⟨roofInnerQuad.CovUV⟩ ⟨roofE.cover ((1, 0) ⊓ (0, 1))⟩ 10)
    (H_dR_equiv fixedCube.off.D.sM ⟨fixedCube.off.D.data.covM⟩
            fixedCube.off.D.data.covM 10 β)).symm
  have hA' := congrArg (H_dR_pullback roofKappa_structure ⟨monicQuad.CovUV⟩ hRoofUnion 11) hA
  have hC' := hC.trans (congrArg (H_dR_mayerVietoris firstStructure
    firstOpen_covers ⟨monicQuad.CovUV⟩ ⟨firstQuad.CovUV⟩ firstQuad 10) hθ)
  have e2 := congrArg (H_dR_mayerVietoris sAmbientP5L
    monicComplement_sup_projectionNeighbourhood hAmbientP5L ⟨monicQuad.CovUV⟩ monicQuad 11)
    (hκ.trans (hA'.trans hC'))
  have e4 := congrArg (fun z ↦ -degree11to12 (fun k ↦ H_dR sAmbientP5L hAmbientP5L k) z)
    (e1.trans e2)
  exact hL'.trans (e4.trans hR'.symm)

/-- The ambient roof endpoint equals `δ_MV` of the enlarged overlap class, sign `+1`. -/
theorem roof_endpoint (y : AmbientClass 3 11) :
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        ((curveSupportExcision 12).symm (ambientMVConnecting y)) =
      δ_MV (QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge y) := by
  obtain ⟨b, rfl⟩ := overlapSupport_exists_boundary y
  exact endpoint_of_boundary b

end Assembly

end AssemblyPart

section Endpoint

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] sAmbientP5L supportedDivisorGysinNine
attribute [local irreducible] H_dR_support_to_H_dR H_dR_support_equiv H_dR_equiv
attribute [local irreducible] KComplex.fib KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement
attribute [local irreducible] ambientToProjective
attribute [local irreducible] curveSupportExcision monicSupportEnlarge
attribute [local irreducible] Core.Cube.ambientMVConnecting ambientMVConnecting

/-- The supported overlap class at the right vertex of the fixed divisor roof. -/
def roofOverlapGysin (x : CurveOverlapSupport hOff) :=
  supportedDivisorGysinNine fixedCube.d.hom
    ⟨fixedCube.whole.D.data.covM⟩ ⟨fixedCube.off.D.data.covM⟩
    ⟨fixedCube.whole.D.data.covZ⟩ ⟨fixedCube.off.D.data.covZ⟩
    (curveOverlapToRoof x)

attribute [local irreducible] roofOverlapGysin

/-- The global curve-supported class obtained from the roof boundary by excision. -/
def roofCurveBoundary (x : CurveOverlapSupport hOff) :=
  (curveSupportExcision 12).symm (ambientMVConnecting (roofOverlapGysin x))

attribute [local irreducible] roofCurveBoundary

/-- The ambient image of the right endpoint of the fixed divisor roof. -/
def roofAmbientBoundary (x : CurveOverlapSupport hOff) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  forgetSupport_monicComplementEquiv (monicSupportEnlarge (roofCurveBoundary x))

/-- Forgetting enlarged support leaves the curve-supported ambient class. -/
theorem roofAmbientBoundary_eq_forget (x : CurveOverlapSupport hOff) :
    roofAmbientBoundary x =
      H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (roofCurveBoundary x) := by
  rw [roofAmbientBoundary, QcrGysinBTMVConnectingEnd.monicSupportEnlarge_forget]

/-- The actual overlap map is the enlargement of exactly the roof's overlap class. -/
theorem divisorAndEnlarge_eq_enlarge_roofOverlap (x : CurveOverlapSupport hOff) :
    divisorAndEnlarge x =
      QcrGysinBTCoherentEnlarge.curveToMonicSupportEnlarge (roofOverlapGysin x) := by
  unfold roofOverlapGysin
  rfl

/-- The requested ambient comparison is equivalent to the supported MV comparison. -/
theorem ambientEndpoint_iff_supportedEndpoint (x : CurveOverlapSupport hOff) :
    roofAmbientBoundary x = δ_MV (divisorAndEnlarge x) ↔
      monicSupportEnlarge (roofCurveBoundary x) =
        monicMayerVietorisConnecting (divisorAndEnlarge x) := by
  exact forgetSupport_monicComplementEquiv.injective.eq_iff

attribute [local irreducible] δ_MV

/-- **Ambient endpoint.** The ambient image of the roof boundary is the concrete
Mayer–Vietoris boundary of the enlarged overlap class, with sign `+1`. -/
theorem ambientMVConnecting_eq_δ_MV (x : CurveOverlapSupport hOff) :
    roofAmbientBoundary x = δ_MV (divisorAndEnlarge x) := by
  rw [roofAmbientBoundary_eq_forget, divisorAndEnlarge_eq_enlarge_roofOverlap]
  unfold roofCurveBoundary
  exact roof_endpoint (roofOverlapGysin x)

end Endpoint

end QcrGysinBTMVEndpointAmbient
