import HodgeComputer.Constructions.EllipticPoints.VertexPullback
import HodgeComputer.Constructions.EllipticPoints.LocalResidueMap

/-!
# Compatibility with affine computation of the residue

A morphism from an affine pair, landing in a single gradient patch,
computes the restriction of the global map by the residue in that pair.
This statement applies to any class of the complement.
-/

noncomputable section
namespace EllipticPoints.Poincare.AtlasLaw
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Forms Vertex

variable {X : Scheme.{0}} [X.IsSeparated] {s : X ⟶ Spec (CommRingCat.of ℂ)}
    {V : FinAffineCover X} {A B : RingAtlas (Fin V.m)}
    (W : AtlasLaw A B (RingAtlas.scheme s V))
    (hX : Nonempty (FinAffineCover X))
    {R : Type} [CommRing R] [Algebra ℂ R]
    (v : ∀ {q} (α : Tuple (Fin V.m) q), R →ₐ[ℂ] B.A α)
    (hv : ∀ {q k} {α : Tuple (Fin V.m) q} {β : Tuple (Fin V.m) k} (h : Subtuple α β),
      (B.res h).comp (v α) = v β)
    {U : Type} [CommRing U] [Algebra ℂ U]
    {f : space U ⟶ X} (hf : f ≫ s = sp U) (i : Fin V.m)
    (hi : (⊤ : (space U).Opens) ≤ f ⁻¹ᵁ V.open_ i)

theorem restricted (n : ℕ) (z : H R (n+2)) :
    (affineClass ℂ U (Int.ofNat (n+1))).symm
      (H_dR_pullback hf (cover U) hX _ (W.global hX v hv n z)) =
      (deRhamComplexMap (toRing V i hf hi)).mapH (Int.ofNat (n+1))
        ((W.T (single V i)).residue (W.r _) (W.cut _) n
          ((deRhamComplexMap (v (single V i))).mapH (Int.ofNat (n+2)) z)) := by
  let t := W.law.residue n ((B.augment v hv).mapH (Int.ofNat (n+2)) z)
  refine (affine_pull V i hf hi hX (n+1) t).trans ?_
  exact congrArg ((deRhamComplexMap (toRing V i hf hi)).mapH (Int.ofNat (n+1)))
    (W.vertex_image (single V i) v hv n z)

variable {A' B' : Type} [CommRing A'] [Algebra ℂ A'] [CommRing B'] [Algebra ℂ B']
    (S : Patch A' B') (r : A' →ₐ[ℂ] U) (hr : r S.f = 0)
    (φ : A.A (single V i) →ₐ[ℂ] A') (ψ : B.A (single V i) →ₐ[ℂ] B')

theorem affine_natural
    (he : ψ.comp (W.T (single V i)).j = S.j.comp φ)
    (hc : (toRing V i hf hi).comp (W.r (single V i)) = r.comp φ)
    {u : A'} (hu : IsUnit u) (hu' : φ (W.T (single V i)).f = u * S.f)
    {g : R →ₐ[ℂ] B'} (hg : ψ.comp (v (single V i)) = g)
    (n : ℕ) (z : H R (n+2)) :
    (affineClass ℂ U (Int.ofNat (n+1))).symm
      (H_dR_pullback hf (cover U) hX _ (W.global hX v hv n z)) =
      S.residue r hr n ((deRhamComplexMap g).mapH (Int.ofNat (n+2)) z) := by
  refine (W.restricted hX v hv hf i hi n z).trans ?_
  refine (Patch.residue_natural (W.T _) S (W.r _) r (W.cut _) hr φ ψ (toRing V i hf hi)
    he hc hu hu' n _).trans ?_
  apply congrArg (S.residue r hr n)
  rw [← LinearMap.comp_apply,← KChainMap.mapH_comp,← deRhamComplexMap_comp,hg]

end EllipticPoints.Poincare.AtlasLaw
