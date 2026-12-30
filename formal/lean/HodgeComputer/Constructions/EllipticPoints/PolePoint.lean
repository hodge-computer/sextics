import HodgeComputer.Constructions.EllipticPoints.PoleChart
import HodgeComputer.Constructions.EllipticPoints.VertexPullback

/-!
# The selected section map equals restriction to the cyclic chart
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace.Local
open HodgeComputer.CechDeRham Poincare Forms AlgebraicGeometry CategoryTheory
open EllipticPoints.Affine (U)

variable (χ : ℂ) (hχ : χ^6 = -1)

def onX : Pole.C selected →ₐ[ℂ] U :=
  Vertex.toRing atlas selectedSlot (embedding_over χ hχ) (in_selected χ hχ)

theorem pull_y {s : Slot} (e : frameIndex s = 0) (V : X.Opens) (hs : V ≤ atlas.open_ s)
    (h : (⊤ : (space U).Opens) ≤ embedding χ hχ ⁻¹ᵁ V) :
    secPullback (embedding_over χ hχ) h ∘ frame (frame_le hs) =
      sectionAlg ℂ U ∘ chartCoord χ := by
  exact (show ∀ (k : Index) (_ : k = 0) (hv : V ≤ patch (c k)),
      secPullback (embedding_over χ hχ) h ∘ frame hv = sectionAlg ℂ U ∘ chartCoord χ
    from by rintro k rfl hv; exact pull_coordinates χ hχ hv h) _ e _

theorem onX_y : onX χ hχ ∘ Pole.y selected = chartCoord χ := by
  have h := Vertex.top_inter atlas selectedSlot (in_selected χ hχ)
  have he : secPullback (embedding_over χ hχ) h ∘ Pole.y selected =
      sectionAlg ℂ U ∘ chartCoord χ :=
    pull_y χ hχ frame_selected _ (Pole.member selected 0) h
  funext i
  change (sectionEquiv ℂ U).symm
    (secPullback (embedding_over χ hχ) h (Pole.y selected i)) = _
  exact (congrArg (sectionEquiv ℂ U).symm (congrFun he i)).trans
    ((sectionEquiv ℂ U).symm_apply_apply (chartCoord χ i))

theorem closed_square : (onX χ hχ).comp (Pole.r selected) = Chart.Ambient.cut.comp (regular χ hχ) := by
  apply Pole.ext_A
  intro i
  have he : onX χ hχ ∘ Pole.r selected ∘ Pole.x selected =
      (Chart.Ambient.cut.comp (regular χ hχ)) ∘ Pole.x selected := by
    rw [Pole.r_x,onX_y,cut_x]
  exact congrFun he i

end EllipticPoints.Projective.AmbientSpace.Local
