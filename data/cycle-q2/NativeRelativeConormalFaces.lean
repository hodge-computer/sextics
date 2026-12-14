import Proposal.NativeRelativeConormalExact
import Proposal.GeometricHodgeTwistFaces
import Proposal.GeometricHodgeTwistLocalization

/-!
# The actual conormal presentation on every standard Čech face

SOURCE-ONLY: not yet elaborated or kernel checked.

Every nonempty intersection of the original four projective charts is proved
to be an actual principal subopen of an anchor chart.  The principal exactness
proved in NativeRelativeConormalExact therefore applies to all ordinary native
Čech one-form section modules.  No localization or cohomological exactness
hypothesis is added to the final face declarations.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeRelativeConormalFaces

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeCotangentEulerSheaf (conormalMap)
open CycleQ2HodgeTwistFaces (face face_eq face_inf anchorProduct anchorProduct_mem)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2NativeRelativeCotangentFrames (nativeForm)
open CycleQ2NativeRelativeConormalExact

variable {K : Type} [Field K] (φ : CoeffRing →+* K)

/-- The native principal open of an original homogeneous fraction is the
intersection of the two original projective basic opens. -/
theorem basicOpen_homogeneous_fraction (i : Fin 4) {n : ℕ}
    (g : cone φ) (hg : g ∈ grade φ n) (hn : 0 < n) :
    (threefold φ).basicOpen
        (Proj.awayToSection (grade φ) (coord φ i.castSucc)
          (Away.isLocalizationElem (weightOne_mem_grade φ i) hg)) =
      coordinateOpen φ i ⊓ Proj.basicOpen (grade φ) g := by
  let U : (threefold φ).Opens := coordinateOpen φ i
  let V : (threefold φ).Opens := Proj.basicOpen (grade φ) g
  let a : ChartRing φ i := Away.isLocalizationElem (weightOne_mem_grade φ i) hg
  let r : Γ(threefold φ,U) := Proj.awayToSection (grade φ) (coord φ i.castSucc) a
  let e : U.toScheme ≅ Spec (CommRingCat.of (ChartRing φ i)) :=
    Proj.basicOpenIsoSpec (grade φ) (coord φ i.castSucc)
      (weightOne_mem_grade φ i) (by decide)
  have hchart : e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a =
      U.ι ⁻¹ᵁ (threefold φ).basicOpen r := by
    exact (Scheme.Hom.comp_preimage U.toSpecΓ
      (Spec.map (Proj.awayToSection (grade φ) (coord φ i.castSucc)))
      (PrimeSpectrum.basicOpen a)).trans
        ((congrArg (fun O => U.toSpecΓ ⁻¹ᵁ O)
          (SpecMap_preimage_basicOpen
            (Proj.awayToSection (grade φ) (coord φ i.castSucc)) a)).trans
          (U.toSpecΓ_preimage_basicOpen r))
  have haw : Proj.awayι (grade φ) (coord φ i.castSucc)
      (weightOne_mem_grade φ i) (by decide) ⁻¹ᵁ V = PrimeSpectrum.basicOpen a :=
    Proj.awayι_preimage_basicOpen (𝒜 := grade φ) (f := coord φ i.castSucc)
      (g := g) (weightOne_mem_grade φ i) (by decide) hg hn
  have he : e.hom ≫ Proj.awayι (grade φ) (coord φ i.castSucc)
      (weightOne_mem_grade φ i) (by decide) = U.ι := e.hom_inv_id_assoc U.ι
  have hres : U.ι ⁻¹ᵁ (threefold φ).basicOpen r = U.ι ⁻¹ᵁ V := by
    exact hchart.symm.trans
      ((congrArg (fun O => e.hom ⁻¹ᵁ O) haw.symm).trans
        ((Scheme.Hom.comp_preimage e.hom
          (Proj.awayι (grade φ) (coord φ i.castSucc)
            (weightOne_mem_grade φ i) (by decide)) V).symm.trans
          (congrArg (fun f : U.toScheme ⟶ threefold φ => f ⁻¹ᵁ V) he)))
  have himage := congrArg (fun O => U.ι ''ᵁ O) hres
  have image_eq (O : (threefold φ).Opens) : U.ι ''ᵁ (U.ι ⁻¹ᵁ O) = U ⊓ O :=
    (Scheme.Hom.image_preimage_eq_opensRange_inf U.ι O).trans
      (congrArg (fun W : (threefold φ).Opens => W ⊓ O) U.opensRange_ι)
  exact (inf_eq_right.mpr ((threefold φ).basicOpen_le r)).symm.trans
    ((image_eq _).symm.trans (himage.trans (image_eq _)))

def faceFunction (i : Fin 4) (B : Finset (Fin 3)) :
    Γ(threefold φ,coordinateOpen φ i) :=
  Proj.awayToSection (grade φ) (coord φ i.castSucc)
    (Away.isLocalizationElem (weightOne_mem_grade φ i) (anchorProduct_mem φ i B))

theorem face_le (i : Fin 4) (B : Finset (Fin 3)) : face φ i B ≤ coordinateOpen φ i := by
  rw [face_eq]
  exact inf_le_left

/-- This is equality of actual opens, including the one-chart case B=∅. -/
theorem principal_face (i : Fin 4) (B : Finset (Fin 3)) :
    principal φ i (faceFunction φ i B) = face φ i B := by
  change (threefold φ).basicOpen
      (Proj.awayToSection (grade φ) (coord φ i.castSucc)
        (Away.isLocalizationElem (weightOne_mem_grade φ i) (anchorProduct_mem φ i B))) = _
  rw [basicOpen_homogeneous_fraction φ i (anchorProduct φ i B)
    (anchorProduct_mem φ i B) (by omega)]
  exact inf_eq_right.mpr (face_le φ i B)

private theorem exact_open_transport (i : Fin 4)
    (V W : (threefold φ).Opens) (e : V = W)
    (hV : V ≤ coordinateOpen φ i) (hW : W ≤ coordinateOpen φ i)
    (hx : Function.Exact ((conormalMap φ).app V) (nativeForm φ i V hV)) :
    Function.Exact ((conormalMap φ).app W) (nativeForm φ i W hW) := by
  subst W
  exact hx

private theorem surjective_open_transport (i : Fin 4)
    (V W : (threefold φ).Opens) (e : V = W)
    (hV : V ≤ coordinateOpen φ i) (hW : W ≤ coordinateOpen φ i)
    (hx : Function.Surjective (nativeForm φ i V hV)) :
    Function.Surjective (nativeForm φ i W hW) := by
  subst W
  exact hx

theorem face_exact (i : Fin 4) (B : Finset (Fin 3)) :
    Function.Exact ((conormalMap φ).app (face φ i B))
      (nativeForm φ i (face φ i B) (face_le φ i B)) :=
  exact_open_transport φ i _ _ (principal_face φ i B) _ _
    (principal_exact φ i (faceFunction φ i B))

theorem face_surjective (i : Fin 4) (B : Finset (Fin 3)) :
    Function.Surjective (nativeForm φ i (face φ i B) (face_le φ i B)) :=
  surjective_open_transport φ i _ _ (principal_face φ i B) _ _
    (principal_surjective φ i (faceFunction φ i B))

/-- Exactness on any nonempty native standard Čech face. -/
theorem intersection_exact (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Function.Exact ((conormalMap φ).app (S.inf (coordinateOpen φ)))
      (nativeForm φ i (S.inf (coordinateOpen φ)) (Finset.inf_le hi)) :=
  exact_open_transport φ i _ _ (face_inf φ i S hi) _ _ (face_exact φ i (inverted i S))

theorem intersection_surjective (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Function.Surjective
      (nativeForm φ i (S.inf (coordinateOpen φ)) (Finset.inf_le hi)) :=
  surjective_open_transport φ i _ _ (face_inf φ i S hi) _ _
    (face_surjective φ i (inverted i S))

end CycleQ2NativeRelativeConormalFaces
