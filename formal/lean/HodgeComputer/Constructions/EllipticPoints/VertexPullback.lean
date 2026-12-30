import HodgeComputer.Constructions.EllipticPoints.VertexProjection

/-!
# Restricting a total class to an affine open inside one vertex

For arbitrary total cocycles the higher Čech components need not vanish
on repeated indices. Projection to the vertex is nevertheless a left
inverse on cohomology to augmentation, which is an affine quasi-isomorphism.
-/

noncomputable section
namespace EllipticPoints.Poincare
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Forms

namespace Vertex
variable {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of ℂ)}
  (V : FinAffineCover X) (i : Fin V.m)

abbrev single : Tuple (Fin V.m) 0 := fun _ => i

variable {R : Type} [CommRing R] [Algebra ℂ R]
abbrev one (R : Type) [CommRing R] := FinAffineCover.ofAffine (space R)
abbrev topIndex (R : Type) [CommRing R] : Fin (one R).m := (0 : Fin 1)

omit [Algebra ℂ R] in
theorem top_le : (⊤ : (space R).Opens) ≤ (one R).inter (single _ (topIndex R)) :=
  le_iInf fun _ => le_rfl

abbrev sp (R : Type) [CommRing R] [Algebra ℂ R] := specBase ℂ R

/-- From the vertex section ring on an affine scheme back to its coordinates. -/
def back (R : Type) [CommRing R] [Algebra ℂ R] :=
  (sectionEquiv ℂ R).symm.toAlgHom.comp (secRes (sp R) (top_le (R := R)))

def plain (s : X ⟶ Spec (CommRingCat.of ℂ)) (V : FinAffineCover X) (i : Fin V.m) :
    KChainMap (cechDeRhamComplex s V) (deRhamComplex ℂ (Sec s (V.inter (single V i)))) :=
  (RingAtlas.scheme s V).proj (single V i)

def ev (R : Type) [CommRing R] [Algebra ℂ R] :
    KChainMap (cechDeRhamComplex (sp R) (one R)) (deRhamComplex ℂ R) :=
  (deRhamComplexMap (back R)).comp
    (plain (sp R) (one R) (topIndex R))

theorem back_section (R : Type) [CommRing R] [Algebra ℂ R] :
    ((back R).comp (secRes (sp R) le_top)).comp (sectionAlg ℂ R) = AlgHom.id ℂ R := by
  rw [back,AlgHom.comp_assoc _ (secRes (sp R) top_le) (secRes (sp R) le_top),secRes_comp,secRes_id,AlgHom.comp_id]
  exact (sectionEquiv ℂ R).symm_comp

theorem ev_aug (R : Type) [CommRing R] [Algebra ℂ R] :
    (ev R).comp ((cechDeRhamAug (sp R) (one R)).comp (deRhamComplexMap (sectionAlg ℂ R))) =
      KChainMap.id _ := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc m => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun x => ?_
    change Ω R m at x
    change deRhamMap (back R) m (deRhamMap (secRes (sp R) le_top) m
      (deRhamMap (sectionAlg ℂ R) m x)) = x
    rw [← LinearMap.comp_apply,← deRhamMap_comp,← LinearMap.comp_apply,← deRhamMap_comp,
      back_section,deRhamMap_id,LinearMap.id_apply]

theorem ev_inverse (n : ℤ) (z : H_dR (sp R) (cover R) n) :
    (affineClass ℂ R n).symm z = (ev R).mapH n
      ((H_dR_equiv (sp R) (cover R) (one R) n).symm z) := by
  obtain ⟨w,rfl⟩ := (affineClass ℂ R n).surjective z
  rw [LinearEquiv.symm_apply_apply]
  change w = (ev R).mapH n ((H_dR_equiv (sp R) (cover R) (one R) n).symm
    (H_dR_equiv (sp R) (cover R) (one R) n ((cechDeRhamAug (sp R) (one R)).mapH n
      ((deRhamComplexMap (sectionAlg ℂ R)).mapH n w))))
  rw [LinearEquiv.symm_apply_apply,← LinearMap.comp_apply,← LinearMap.comp_apply,
    LinearMap.comp_assoc,← KChainMap.mapH_comp,← KChainMap.mapH_comp,ev_aug,KChainMap.mapH_id]
  rfl

variable {f : space R ⟶ X} (hf : f ≫ s = sp R)
  (hi : (⊤ : (space R).Opens) ≤ f ⁻¹ᵁ V.open_ i)

omit [Algebra ℂ R] in
include hi in
theorem top_inter : (⊤ : (space R).Opens) ≤ f ⁻¹ᵁ V.inter (single V i) := by
  intro z hz
  rw [Scheme.Hom.mem_preimage]
  exact (mem_opensInter _ _ _).mpr fun _ => hi hz

def toRing : Sec s (V.inter (single V i)) →ₐ[ℂ] R :=
  (sectionEquiv ℂ R).symm.toAlgHom.comp (secPullback hf (top_inter V i hi))

def pull : KChainMap (cechDeRhamComplex s V) (cechDeRhamComplex (sp R) (one R)) :=
  pullbackChainMap hf (one R) V (fun _ => i) (fun _ => le_top.trans hi)

theorem back_pull :
    (back R).comp (secPullback hf (show (one R).inter (single _ (topIndex R)) ≤
      f ⁻¹ᵁ V.inter (single V i) from le_top.trans (top_inter V i hi))) = toRing V i hf hi := by
  rw [back,toRing,AlgHom.comp_assoc]
  congr 1

theorem project_pull :
    (ev R).comp (pull V i hf hi) = (deRhamComplexMap (toRing V i hf hi)).comp
      ((RingAtlas.scheme s V).proj (single V i)) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc m => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun x => ?_
    let β := single (one R) (topIndex R)
    have he : (one R).inter β ≤ f ⁻¹ᵁ V.inter (single V i) :=
      le_top.trans (top_inter V i hi)
    change deRhamMap (back R) m (deRhamMap (secPullback hf he) m
      (x m 0 ⟨rfl⟩ (single V i))) = deRhamMap (toRing V i hf hi) m (x m 0 ⟨rfl⟩ (single V i))
    rw [← LinearMap.comp_apply,← deRhamMap_comp,back_pull V i hf hi]

theorem affine_pull [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (n : ℕ)
    (z : ResidueLaw.Coh (RingAtlas.scheme s V).bicomp n) :
    (affineClass ℂ R n).symm
      (H_dR_pullback hf (cover R) hX n (RingAtlas.publish s hX V n z)) =
        (deRhamComplexMap (toRing V i hf hi)).mapH n
          (((RingAtlas.scheme s V).proj (single V i)).mapH n z) := by
  change (cechDeRhamComplex s V).H (n : ℤ) at z
  rw [ev_inverse,H_dR_pullback_eq_pullbackChainMap hf (cover R) hX (one R) V (fun _ => i)
    (fun _ => le_top.trans hi)]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,RingAtlas.publish,LinearEquiv.symm_apply_apply]
  erw [(H_dR_equiv s hX V (n : ℤ)).symm_apply_apply z]
  change (ev R).mapH _ ((pull V i hf hi).mapH _ z) = _
  rw [← LinearMap.comp_apply,← KChainMap.mapH_comp,project_pull]
  exact LinearMap.congr_fun (KChainMap.mapH_comp (deRhamComplexMap (toRing V i hf hi))
    (plain s V i) (n : ℤ)) z

end Vertex
end EllipticPoints.Poincare
