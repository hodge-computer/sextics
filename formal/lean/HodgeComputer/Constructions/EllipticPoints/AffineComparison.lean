import HodgeComputer.Constructions.CechDeRham.KunnethScheme
import HodgeComputer.Constructions.EllipticPoints.LocalClass

/-!
# Affine algebraic de Rham comparison and naturality

The identification with the shared cover-independent scheme cohomology
is adapted from cycle-q2, GeometricAffineResidueEvaluation.lean.
Here we also verify compatibility with all affine pullbacks.
-/

noncomputable section
namespace EllipticPoints.Forms

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

variable (K A : Type) [Field K] [CommRing A] [Algebra K A]

abbrev space (A : Type) [CommRing A] := Spec (CommRingCat.of A)

theorem cover (A : Type) [CommRing A] : Nonempty (FinAffineCover (space A)) := ⟨FinAffineCover.ofAffine _⟩

abbrev specBase := Spec.map (CommRingCat.ofHom (algebraMap K A))

/-- The native coordinate algebra of an affine scheme as its global section algebra over the base. -/
def sectionAlg : A →ₐ[K] Sec (specBase K A) ⊤ where
  toRingHom := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  commutes' x := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K A)))) x

@[simp] theorem sectionAlg_apply (a : A) :
    sectionAlg K A a = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a := rfl

def sectionEquiv : A ≃ₐ[K] Sec (specBase K A) ⊤ :=
  AlgEquiv.ofBijective (sectionAlg K A)
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm.bijective

private def deRhamEquivH {B : Type} [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (n : ℤ) :
    (deRhamComplex K A).H n ≃ₗ[K] (deRhamComplex K B).H n := by
  have hinv {P Q : Type} [CommRing P] [CommRing Q] [Algebra K P] [Algebra K Q]
      (f : P ≃ₐ[K] Q) :
      ((deRhamComplexMap f.symm.toAlgHom).mapH n).comp ((deRhamComplexMap f.toAlgHom).mapH n) =
        LinearMap.id := by
    rw [← KChainMap.mapH_comp, ← deRhamComplexMap_comp, AlgEquiv.symm_comp,
      deRhamComplexMap_id, KChainMap.mapH_id]
  exact LinearEquiv.ofLinearMap _ _ (hinv e.symm) (hinv e)

/-- Compute a cover-independent affine class from the ordinary algebraic de Rham complex. -/
def affineClass (n : ℤ) :
    (deRhamComplex K A).H n ≃ₗ[K] H_dR (specBase K A) (cover A) n :=
  ((deRhamEquivH K A (sectionEquiv K A) n).trans
    (LinearEquiv.ofBijective ((cechDeRhamAug (specBase K A) (FinAffineCover.ofAffine _)).mapH n)
      (cechDeRhamAug_isQuasiIso (specBase K A) (FinAffineCover.ofAffine _) n))).trans
    (H_dR_equiv (specBase K A) (cover A) (FinAffineCover.ofAffine _) n)

variable {K A} {B : Type} [CommRing B] [Algebra K B]

abbrev specMap (φ : A →ₐ[K] B) : space B ⟶ space A :=
  Spec.map (CommRingCat.ofHom φ.toRingHom)

theorem specOver (φ : A →ₐ[K] B) : specMap φ ≫ specBase K A = specBase K B := by
  rw [specMap, specBase, ← Spec.map_comp]
  congr 1
  ext x
  exact φ.commutes x

theorem section_comp (φ : A →ₐ[K] B) :
    (secPullback (specOver φ) (le_preimage_top (specMap φ) ⊤)).comp (sectionAlg K A) =
      (sectionAlg K B).comp φ := by
  ext a
  exact congrArg (fun f => f a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm

theorem affine_natural (φ : A →ₐ[K] B) (n : ℤ) (u : (deRhamComplex K A).H n) :
    H_dR_pullback (specOver φ) (cover B) (cover A) n (affineClass K A n u) =
      affineClass K B n ((deRhamComplexMap φ).mapH n u) := by
  let U := FinAffineCover.ofAffine (space B)
  let V := FinAffineCover.ofAffine (space A)
  let ρ : Fin U.m → Fin V.m := id
  have hρ (i : Fin U.m) : U.open_ i ≤ specMap φ ⁻¹ᵁ V.open_ (ρ i) := le_preimage_top _ _
  rw [H_dR_pullback_eq_pullbackChainMap (specOver φ) (cover B) (cover A) U V ρ hρ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change H_dR_equiv (specBase K B) (cover B) U n ((pullbackChainMap (specOver φ) U V ρ hρ).mapH n
    ((H_dR_equiv (specBase K A) (cover A) V n).symm (H_dR_equiv (specBase K A) (cover A) V n
    ((cechDeRhamAug (specBase K A) V).mapH n ((deRhamComplexMap (sectionAlg K A)).mapH n u))))) =
    H_dR_equiv (specBase K B) (cover B) U n ((cechDeRhamAug (specBase K B) U).mapH n
      ((deRhamComplexMap (sectionAlg K B)).mapH n ((deRhamComplexMap φ).mapH n u)))
  rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← KChainMap.mapH_comp,
    cechDeRhamAug_pullback, KChainMap.mapH_comp, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply ((deRhamComplexMap (sectionAlg K B)).mapH n),
    ← KChainMap.mapH_comp, ← deRhamComplexMap_comp, ← section_comp,
    deRhamComplexMap_comp, KChainMap.mapH_comp, LinearMap.comp_apply]

end EllipticPoints.Forms
