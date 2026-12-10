import Proposal.QcrGysinBTMVImageEnd

/-!
# Positive excision boundary comparison

Inverse open-complement excision followed by forgetting support agrees with
ordinary Mayer–Vietoris, with sign `+1`. The disjoint six/four/two/eight cover
indices cannot form a strictly commuting excision quadruple.

The explicit Čech suspension comparison with the ordered six-open fraction
is still unproved here. This file does not yet define the final image unit or
prove either final image theorem.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] ExcisionCoverQuad.ofCovers

namespace QcrGysinBTMVImageFinal

/-- The disjoint first-two and last-four inclusions cannot satisfy the strict
index condition of `ExcisionCoverQuad` on a nonempty overlap cover. -/
theorem sixOpen_disjoint_indices_ne
    (ρV : Fin 8 → Fin 2) (πUV : Fin 8 → Fin 4) :
    (Fin.castAdd 4) ∘ ρV ≠ (Fin.natAdd 2) ∘ πUV := by
  intro h
  have h0 := congrArg Fin.val (congrFun h 0)
  have hlt := (ρV 0).isLt
  change (ρV 0).val = 2 + (πUV 0).val at h0
  omega

section CanonicalExcisionBoundary

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]

/-- For the canonical excision quadruple, forgetting inverse excision of the
positive complement boundary is ordinary Mayer–Vietoris, with sign `+1`. -/
theorem H_dR_support_excision_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s)
      (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovUV).H 11) :
    let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
    H_dR_support_to_H_dR (j := U.ι) rfl hX hU 12
      ((H_dR_support_excision s hUV hX hU hV hI 12).symm
        (positiveConnecting (jV := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI 11
          (H_dR_equiv ((U ⊓ V).ι ≫ s) hI Q.CovUV 11 b))) =
      H_dR_equiv s hX Q.CovX 12
        (mayerVietorisConnecting (Q.toChainSquare s)
          (Q.comparison_isQuasiIso s hUV) 11 b) := by
  dsimp only [positiveConnecting, connectingAt]
  erw [← H_dR_support_connecting_equiv _ hV hI
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovV
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovUV
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).ρV
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).hρV 12 b]
  simp only [H_dR_support_excision, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]
  erw [LinearEquiv.symm_apply_apply]
  erw [H_dR_support_to_H_dR_equiv]
  rfl

end CanonicalExcisionBoundary

section OpenComplementBoundary

variable {K : Type} [CommRing K] {X : Scheme}

/-- The complement inside the second open is its intersection with the first. -/
def complementIntersectionIso (U V : X.Opens) :
    (V.ι ⁻¹ᵁ U).toScheme ≅ (U ⊓ V).toScheme :=
  (V.ι.isoImage (V.ι ⁻¹ᵁ U)).trans (X.isoOfEq (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]))

theorem complementIntersectionIso_comp_ι (U V : X.Opens) :
    (complementIntersectionIso U V).hom ≫ (U ⊓ V).ι = (V.ι ⁻¹ᵁ U).ι ≫ V.ι := by
  simp only [complementIntersectionIso, Iso.trans_hom, Category.assoc,
    Scheme.isoOfEq_hom_ι, Scheme.Hom.isoImage_hom_ι]

theorem complementIntersectionIso_comp_structure
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) :
    (complementIntersectionIso U V).hom ≫ (U ⊓ V).ι ≫ s =
      (V.ι ⁻¹ᵁ U).ι ≫ V.ι ≫ s := by
  rw [← Category.assoc, complementIntersectionIso_comp_ι, Category.assoc]

theorem complementIntersectionIso_comp_inclusion (U V : X.Opens) :
    (complementIntersectionIso U V).hom ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) =
      (V.ι ⁻¹ᵁ U).ι := by
  apply (cancel_mono V.ι).mp
  rw [Category.assoc, Scheme.homOfLE_ι, complementIntersectionIso_comp_ι]

variable [X.IsSeparated]

/-- The last geometric identification in `openComplementExcision`. -/
def complementIntersectionSupportEquiv
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens)
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme)) (n : ℤ) :
    H_dR_support (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
      (sX := V.ι ≫ s) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI n ≃ₗ[K]
    H_dR_support (j := (V.ι ⁻¹ᵁ U).ι) (sX := V.ι ≫ s) rfl hV hW n :=
  H_dR_support_iso rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl _) (complementIntersectionIso U V) (Category.id_comp _)
    (complementIntersectionIso_comp_structure s U V)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      complementIntersectionIso_comp_inclusion U V)
    hV hV hW hI n

theorem openComplementExcision_eq
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme)) (n : ℤ) :
    openComplementExcision s U V hUV hX hU hV hI hW n =
      (H_dR_support_excision s hUV hX hU hV hI n).trans
        (complementIntersectionSupportEquiv s U V hV hI hW n) := by
  rfl

/-- Identifying the nested complement preserves the positive boundary. -/
theorem complementIntersectionSupportEquiv_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens)
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme))
    (b : H_dR ((U ⊓ V).ι ≫ s) hI 11) :
    complementIntersectionSupportEquiv s U V hV hI hW 12
      (positiveConnecting (jV := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI 11 b) =
      positiveConnecting (jV := (V.ι ⁻¹ᵁ U).ι) rfl hV hW 11
        (H_dR_pullback (complementIntersectionIso_comp_structure s U V) hW hI 11 b) := by
  exact H_dR_support_iso_connecting rfl
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl _) (complementIntersectionIso U V) (Category.id_comp _)
    (complementIntersectionIso_comp_structure s U V)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      complementIntersectionIso_comp_inclusion U V)
    hV hV hW hI 12 b

/-- Inverse open-complement excision introduces no boundary sign. -/
theorem openComplementExcision_symm_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme))
    (b : H_dR ((U ⊓ V).ι ≫ s) hI 11) :
    (openComplementExcision s U V hUV hX hU hV hI hW 12).symm
      (positiveConnecting (jV := (V.ι ⁻¹ᵁ U).ι) rfl hV hW 11
        (H_dR_pullback (complementIntersectionIso_comp_structure s U V) hW hI 11 b)) =
      (H_dR_support_excision s hUV hX hU hV hI 12).symm
        (positiveConnecting (jV := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI 11 b) := by
  rw [openComplementExcision_eq, ← complementIntersectionSupportEquiv_boundary s U V hV hI hW b]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- Forgetting inverse excision of the positive boundary is the ordinary
Mayer–Vietoris boundary also for the nested-open complement presentation. -/
theorem openComplementExcision_forget_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme))
    (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s)
      (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovUV).H 11) :
    let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
    H_dR_support_to_H_dR (j := U.ι) rfl hX hU 12
      ((openComplementExcision s U V hUV hX hU hV hI hW 12).symm
        (positiveConnecting (jV := (V.ι ⁻¹ᵁ U).ι) rfl hV hW 11
          (H_dR_pullback (complementIntersectionIso_comp_structure s U V) hW hI 11
            (H_dR_equiv ((U ⊓ V).ι ≫ s) hI Q.CovUV 11 b)))) =
      H_dR_equiv s hX Q.CovX 12
        (mayerVietorisConnecting (Q.toChainSquare s)
          (Q.comparison_isQuasiIso s hUV) 11 b) := by
  exact (congrArg (H_dR_support_to_H_dR (j := U.ι) rfl hX hU 12)
    (openComplementExcision_symm_boundary s U V hUV hX hU hV hI hW _)).trans
    (H_dR_support_excision_boundary s hUV hX hU hV hI b)

end OpenComplementBoundary

end QcrGysinBTMVImageFinal
