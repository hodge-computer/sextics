import HodgeComputer.Constructions.CechDeRham.Complex

/-! # Affine de Rham classes in the shared Čech model -/

noncomputable section

namespace CycleQ2AffineResidueEvaluation

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

universe u
variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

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

private def deRhamEquivH {B : Type u} [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (n : ℤ) :
    (deRhamComplex K A).H n ≃ₗ[K] (deRhamComplex K B).H n := by
  have hinv {P Q : Type u} [CommRing P] [CommRing Q] [Algebra K P] [Algebra K Q]
      (f : P ≃ₐ[K] Q) :
      ((deRhamComplexMap f.symm.toAlgHom).mapH n).comp ((deRhamComplexMap f.toAlgHom).mapH n) =
        LinearMap.id := by
    rw [← KChainMap.mapH_comp, ← deRhamComplexMap_comp, AlgEquiv.symm_comp,
      deRhamComplexMap_id, KChainMap.mapH_id]
  exact LinearEquiv.ofLinearMap _ _ (hinv e.symm) (hinv e)

/-- Compute a cover-independent affine class from the ordinary algebraic de Rham complex. -/
def affineClass (U : FinAffineCover (Spec (CommRingCat.of A)))
    (hX : Nonempty (FinAffineCover (Spec (CommRingCat.of A)))) (n : ℤ) :
    (deRhamComplex K A).H n ≃ₗ[K] H_dR (specBase K A) hX n :=
  ((deRhamEquivH K A (sectionEquiv K A) n).trans
    (LinearEquiv.ofBijective ((cechDeRhamAug (specBase K A) U).mapH n)
      (cechDeRhamAug_isQuasiIso (specBase K A) U n))).trans
    (H_dR_equiv (specBase K A) hX U n)

theorem affineClass_mkH (U : FinAffineCover (Spec (CommRingCat.of A)))
    (hX : Nonempty (FinAffineCover (Spec (CommRingCat.of A)))) (p : ℕ)
    (ω : deRhamModule K A p) (hω : deRhamDiff K A p ω = 0) :
    affineClass K A U hX p ((deRhamComplex K A).mkH p ω hω) =
      H_dR_equiv (specBase K A) hX U p ((cechDeRhamAug (specBase K A) U).mapH p
        ((deRhamComplex K (Sec (specBase K A) ⊤)).mkH p (deRhamMap (sectionAlg K A) p ω)
          (by
            change deRhamDiff K _ p (deRhamMap (sectionAlg K A) p ω) = 0
            rw [← deRhamMap_diff, hω, map_zero]))) := rfl

/-- Vanishing of the affine class of an ordinary three-form is equivalent to
having a primitive in the same coefficient algebra. -/
theorem affineClass_zero_iff_exact (U : FinAffineCover (Spec (CommRingCat.of A)))
    (hX : Nonempty (FinAffineCover (Spec (CommRingCat.of A))))
    (ω : deRhamModule K A 3) (hω : deRhamDiff K A 3 ω = 0) :
    affineClass K A U hX 3 ((deRhamComplex K A).mkH 3 ω hω) = 0 ↔
      ∃ η : deRhamModule K A 2, deRhamDiff K A 2 η = ω := by
  let e := affineClass K A U hX 3
  have exactClass : (deRhamComplex K A).mkH 3 ω hω = 0 ↔
      ∃ η : deRhamModule K A 2, deRhamDiff K A 2 η = ω :=
    ((deRhamComplex K A).mkH_eq_zero_iff 3 ω hω).trans ((deRhamComplex K A).mem_boundaries_iff 3 ω)
  constructor
  · intro h
    exact exactClass.mp (e.injective (h.trans (map_zero e).symm))
  · intro h
    rw [exactClass.mpr h, map_zero]

end CycleQ2AffineResidueEvaluation

#print axioms CycleQ2AffineResidueEvaluation.sectionAlg
#print axioms CycleQ2AffineResidueEvaluation.affineClass_mkH

#print axioms CycleQ2AffineResidueEvaluation.affineClass_zero_iff_exact
