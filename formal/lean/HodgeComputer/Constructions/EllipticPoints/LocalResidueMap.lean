import HodgeComputer.Constructions.EllipticPoints.VertexProjection

/-!
# Naturality of residue along compatible patch maps

Changing the local equation by a unit is permitted. Composing projection
on each vertex with an affine change of coordinates therefore computes
the restricted residue of any global complement class.
-/

noncomputable section
namespace EllipticPoints.Poincare
open HodgeComputer.CechDeRham Forms

namespace Patch
variable {A B C A' B' C' : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C] [CommRing A'] [Algebra ℂ A'] [CommRing B'] [Algebra ℂ B']
  [CommRing C'] [Algebra ℂ C'] (T : Patch A B) (T' : Patch A' B')
  (r : A →ₐ[ℂ] C) (r' : A' →ₐ[ℂ] C') (hr : r T.f = 0) (hr' : r' T'.f = 0)
  (φ : A →ₐ[ℂ] A') (ψ : B →ₐ[ℂ] B') (τ : C →ₐ[ℂ] C')

theorem residue_natural (he : ψ.comp T.j = T'.j.comp φ) (hc : τ.comp r = r'.comp φ)
    {u : A'} (hu : IsUnit u) (hf : φ T.f = u * T'.f) (n : ℕ) (z : H B (n+2)) :
    (deRhamComplexMap τ).mapH (Int.ofNat (n+1)) (T.residue r hr n z) =
      T'.residue r' hr' n ((deRhamComplexMap ψ).mapH (Int.ofNat (n+2)) z) := by
  obtain ⟨ω,a,b,h,hw,ha,hz,hy⟩ := T.residue_spec r hr n z
  have v : T.Coeff r ω (deRhamMap r n.succ a) := ⟨a,b,h,rfl⟩
  obtain ⟨a',b',h',he'⟩ := v.change he hc hu hf
  have hω : d (deRhamMap ψ _ ω) = 0 := by rw [d_map,hw,map_zero]
  rw [hy,hz]
  refine Eq.symm ((T'.residue_log r' hr' h' hω).trans ?_)
  have hη : d (deRhamMap τ _ (deRhamMap r _ a)) = 0 := by rw [d_map,ha,map_zero]
  exact (show ∀ (x y : Ω C' (n+1)) (hx : d x = 0) (hy : d y = 0),
    x = y → classOf x hx = classOf y hy from by rintro _ _ _ _ rfl; rfl) _ _ _ hη he'

end Patch

namespace AtlasLaw
variable {ι : Type} {A B C : RingAtlas ι} (W : AtlasLaw A B C) (a : Tuple ι 0)
    {R : Type} [CommRing R] [Algebra ℂ R]
    (v : ∀ {q} (α : Tuple ι q), R →ₐ[ℂ] B.A α)
    (hv : ∀ {q k} {α : Tuple ι q} {β : Tuple ι k} (h : Subtuple α β),
      (B.res h).comp (v α) = v β)

theorem vertex_image (n : ℕ) (z : H R (n+2)) :
    (C.proj a).mapH (Int.ofNat (n+1))
      (W.law.residue n ((B.augment v hv).mapH (Int.ofNat (n+2)) z)) =
      (W.T a).residue (W.r a) (W.cut a) n
        ((deRhamComplexMap (v a)).mapH (Int.ofNat (n+2)) z) := by
  rw [RingAtlas.proj_residue]
  apply congrArg ((W.T a).residue (W.r a) (W.cut a) n)
  rw [← LinearMap.comp_apply,← KChainMap.mapH_comp,B.proj_aug]

end AtlasLaw
end EllipticPoints.Poincare
