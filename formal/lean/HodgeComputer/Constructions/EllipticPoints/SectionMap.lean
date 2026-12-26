import HodgeComputer.Constructions.EllipticPoints.Fourfold

/-!
# From degree-zero fractions to sections on the fourfold

The compatibility with structure maps uses the affine factorization
argument of cycle-q2, GeometricWeightedChartSectionAlgebra.lean.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

theorem restrictSpec_structure {K : Type} [CommRing K] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (secStrHom f U) : CommRingCat.of K ⟶ Γ(X,U)) =
      U.ι ≫ f := by
  change U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    f.appLE ⊤ U _) = U.ι ≫ f
  rw [Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE,
    Category.assoc, Scheme.Opens.toSpecΓ_top, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id, Scheme.Hom.resLE_comp_ι]

theorem secStrHom_of_specFactor {K : Type} [CommRing K] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) (hU : IsAffineOpen U)
    (ρ : K →+* Γ(X,U)) (hf : U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ) = U.ι ≫ f) :
    ρ = secStrHom f U := by
  have h := hf.trans (restrictSpec_structure f U).symm
  change hU.isoSpec.hom ≫ _ = hU.isoSpec.hom ≫ _ at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_epi hU.isoSpec.hom).mp h))

variable {f : Cone} {d : ℕ} (hf : f ∈ grade d) (hd : 0 < d)

include hf hd in
theorem patch_coeff : (patch f).toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (coeffPart f) ≫ Proj.awayToSection grade f) =
      (patch f).ι ≫ base := by
  rw [Spec.map_comp, ← Category.assoc]
  change (Proj.basicOpenIsoSpec grade f hf hd).hom ≫ Forms.specBase ℂ (Part f) = _
  rw [← incl_over hf hd, incl, Proj.awayι, Category.assoc, Iso.hom_inv_id_assoc]

/-- The degree-zero localization as sections on the basic open. -/
def patchAlg : Part f →ₐ[ℂ] Sec base (patch f) where
  toRingHom := (Proj.awayToSection grade f).hom
  commutes' z := by
    let ρ := (Proj.awayToSection grade f).hom.comp (coeffPart f)
    have e : ρ = secStrHom base (patch f) := secStrHom_of_specFactor base _
      (Proj.isAffineOpen_basicOpen grade f hf hd) ρ (patch_coeff hf hd)
    exact RingHom.congr_fun e z

variable {V W : X.Opens}

def sectionMap (h : V ≤ patch f) : Part f →ₐ[ℂ] Sec base V :=
  (secRes base h).comp (patchAlg hf hd)

theorem section_res (h : V ≤ patch f) (k : W ≤ V) (b : Part f) :
    secRes base k (sectionMap hf hd h b) = sectionMap hf hd (k.trans h) b := by
  rw [sectionMap, AlgHom.comp_apply, ← AlgHom.comp_apply, secRes_comp]
  rfl

/-- The normalized coordinates, in the actual sections of the structure sheaf. -/
def frame {i : Fin 6} (h : V ≤ patch (c i)) (k : Fin 6) : Sec base V :=
  sectionMap (c_mem i) (by decide) h (ratio i k)

theorem frame_self {i : Fin 6} (h : V ≤ patch (c i)) : frame h i = 1 := by
  rw [frame, ratio_self, map_one]

theorem frame_res {i : Fin 6} (h : V ≤ patch (c i)) (k : W ≤ V) :
    secRes base k ∘ frame h = frame (k.trans h) := by
  funext j
  exact section_res _ _ _ _ _

theorem frame_equation {i : Fin 6} (h : V ≤ patch (c i)) : equation (frame h) = 0 := by
  have e := congrArg (sectionMap (c_mem i) (by decide) h) (equation_ratio i)
  simpa only [equation, frame, map_add, map_sub, map_mul, map_pow, AlgHom.commutes, map_zero] using e

end EllipticPoints.Projective
