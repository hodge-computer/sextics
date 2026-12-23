import HodgeComputer.Constructions.EllipticPoints.CechRings

/-!
# Augmentation by a compatible family of algebra maps
-/

noncomputable section
namespace EllipticPoints.Poincare.RingAtlas
open HodgeComputer.CechDeRham
variable {ι R : Type} [CommRing R] [Algebra ℂ R] (U : RingAtlas ι)
    (v : ∀ {q} (α : Tuple ι q), R →ₐ[ℂ] U.A α)
    (hv : ∀ {q k} {α : Tuple ι q} {β : Tuple ι k} (h : Subtuple α β),
      (U.res h).comp (v α) = v β)

def onVertices (p : ℕ) : Ω R p →ₗ[ℂ] U.Obj p 0 where
  toFun w α := deRhamMap (v α) _ w
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

include hv

theorem vertices_res (p : ℕ) (w : Ω R p) (β : Tuple ι 1) (i : Fin 2) :
    deRhamMap (U.res (drop β i)) _ (U.onVertices v p w (β ∘ i.succAbove)) =
      deRhamMap (v β) _ w := by
  change deRhamMap (U.res (drop β i)) p (deRhamMap (v _) _ w) = _
  rw [← LinearMap.comp_apply,← deRhamMap_comp,hv]

theorem vertices_dv (p : ℕ) : (U.dv p 0).comp (U.onVertices v p) = 0 := by
  refine LinearMap.ext fun w => ?_
  funext β
  change ∑ i : Fin 2, (-1 : ℤ)^i.val • deRhamMap (U.res (drop β i)) _
    (U.onVertices v p w (β ∘ i.succAbove)) = 0
  simp_rw [U.vertices_res v hv]
  simp [Fin.sum_univ_two]

def augment : KChainMap (deRhamComplex ℂ R) U.bicomp.tot :=
  U.bicomp.augToTot (Ω R) (deRhamDiff ℂ R) (deRhamDiff_comp_eq_zero ℂ R) (U.onVertices v)
    (fun _ => LinearMap.ext fun w => funext fun α => d_map (v α) w)
    (U.vertices_dv v hv)

theorem vertex {n : ℕ} (w : Ω R n) (α : Tuple ι 0) :
    (U.augment v hv).f (Int.ofNat n) w n 0 ⟨rfl⟩ α = deRhamMap (v α) _ w := rfl

end EllipticPoints.Poincare.RingAtlas
