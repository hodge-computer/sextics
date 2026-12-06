import Proposal.GeometricWeightedChartSectionAlgebra

/-! # Pullback of normalized weighted coordinates to their dehomogenized affine chart -/

noncomputable section

namespace CycleQ2WeightedChartTransition

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeEuler CycleQ2HodgeEulerChartBinding
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricProjectiveCurve.Twisted (res res_self)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (i : Fin 4)

private theorem app_congr {C D : CommRingCat} {f g : C ⟶ D} (h : f = g) (x : C) :
    f.hom x = g.hom x := h ▸ rfl

theorem chart_top_sections :
    (Scheme.ΓSpecIso (CommRingCat.of (chart φ i))).inv ≫ (affineChart φ i).hom.appTop =
      CommRingCat.ofHom (onChart φ i _ le_rfl) ≫ (coordinateOpen φ i).topIso.inv := by
  let e := CommRingCat.ofHom (chartEquiv φ i).symm.toRingHom
  change _ ≫ ((coordinateChart φ i).hom ≫ Spec.map e).appTop = _
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  have h := Proj.basicOpenToSpec_app_top (grade φ) (coord φ i.castSucc)
  change (coordinateChart φ i).hom.appTop = _ at h
  erw [Category.assoc, h, Iso.inv_hom_id_assoc]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change (coordinateOpen φ i).topIso.inv.hom
      ((Proj.awayToSection (grade φ) (coord φ i.castSucc)).hom ((chartEquiv φ i).symm c)) =
    (coordinateOpen φ i).topIso.inv.hom
      (res (threefold φ).sheaf le_rfl
        ((Proj.awayToSection (grade φ) (coord φ i.castSucc)).hom ((chartEquiv φ i).symm c)))
  exact congrArg (coordinateOpen φ i).topIso.inv.hom
    (res_self (threefold φ).sheaf (coordinateOpen φ i) _).symm

theorem chart_inv_top_sections (c : chart φ i) :
    (affineChart φ i).inv.appTop.hom ((coordinateOpen φ i).topIso.inv.hom
      (onChart φ i _ le_rfl c)) = (Scheme.ΓSpecIso (CommRingCat.of (chart φ i))).inv.hom c := by
  have h := congrArg (fun f => f ≫ (affineChart φ i).inv.appTop) (chart_top_sections φ i)
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop,
    Category.comp_id] at h
  let A := CommRingCat.of (chart φ i)
  change (((CommRingCat.ofHom (onChart φ i _ le_rfl) ≫ (coordinateOpen φ i).topIso.inv) ≫
    (affineChart φ i).inv.appTop).hom) c = ((Scheme.ΓSpecIso A).inv.hom) c
  exact app_congr h.symm c

theorem chart_inv_top_evaluate (p : MvPolynomial (Fin 5) R) :
    (affineChart φ i).inv.appTop.hom ((coordinateOpen φ i).topIso.inv.hom
      (evaluate φ i _ le_rfl p)) =
      (Scheme.ΓSpecIso (CommRingCat.of (chart φ i))).inv.hom (chartMap φ i (dehom i p)) :=
  chart_inv_top_sections φ i _

variable {B : Type} [CommRing B]

/-- The point in the projective hypersurface given by an arbitrary map out of its affine chart. -/
def affinePoint (ρ : chart φ i →+* B) : Spec (CommRingCat.of B) ⟶ threefold φ :=
  (Spec.map (CommRingCat.ofHom ρ) ≫ (affineChart φ i).inv) ≫ (coordinateOpen φ i).ι

theorem affinePoint_le (ρ : chart φ i →+* B) :
    ⊤ ≤ affinePoint φ i ρ ⁻¹ᵁ coordinateOpen φ i :=
  fun x _ => ((Spec.map (CommRingCat.ofHom ρ) ≫ (affineChart φ i).inv) x).property

theorem affinePoint_top_evaluate (ρ : chart φ i →+* B) (p : MvPolynomial (Fin 5) R) :
    ((affinePoint φ i ρ).appLE (coordinateOpen φ i) ⊤ (affinePoint_le φ i ρ)).hom
        (evaluate φ i _ le_rfl p) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (ρ (chartMap φ i (dehom i p))) := by
  let U := coordinateOpen φ i
  let j := Spec.map (CommRingCat.ofHom ρ) ≫ (affineChart φ i).inv
  have hc := Scheme.Hom.appLE_comp_appLE j U.ι U ⊤ ⊤ U.ι_preimage_self.ge
    (HodgeComputer.CechDeRham.le_preimage_top j ⊤)
  have ht : j.appLE ⊤ ⊤ _ = j.appTop := j.appLE_eq_app
  rw [ht] at hc
  have hin : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := rfl
  rw [hin] at hc
  change ((j ≫ U.ι).appLE U ⊤ _).hom _ = _
  rw [← hc, show j.appTop = _ from Scheme.Hom.comp_appTop _ _]
  change (Spec.map (CommRingCat.ofHom ρ)).appTop.hom
    ((affineChart φ i).inv.appTop.hom (U.topIso.inv.hom (evaluate φ i _ le_rfl p))) = _
  rw [chart_inv_top_evaluate]
  exact app_congr (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ)).symm
    (chartMap φ i (dehom i p))

theorem affinePoint_subopen_evaluate (ρ : chart φ i →+* B)
    (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (hρ : ⊤ ≤ affinePoint φ i ρ ⁻¹ᵁ V) (p : MvPolynomial (Fin 5) R) :
    ((affinePoint φ i ρ).appLE V ⊤ hρ).hom (evaluate φ i V hi p) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (ρ (chartMap φ i (dehom i p))) := by
  let X := threefold φ
  let j := affinePoint φ i ρ
  let U := coordinateOpen φ i
  have he := evaluate_restrict φ i U le_rfl V hi p
  have hj := j.map_appLE hρ (homOfLE hi).op
  calc
    _ = (X.presheaf.map (homOfLE hi).op ≫ j.appLE V ⊤ hρ).hom
          (evaluate φ i U le_rfl p) := congrArg (j.appLE V ⊤ hρ).hom he.symm
    _ = _ := by rw [hj]; exact affinePoint_top_evaluate φ i ρ p

/-- A chart-valued point whose indicated affine partial is a unit factors
through that specific element of the gradient cover. -/
theorem affinePoint_le_gradient (ρ : chart φ i →+* B) (k : Fin 4)
    (hu : IsUnit (ρ (chartMap φ i (pderiv k (F φ i))))) :
    ⊤ ≤ affinePoint φ i ρ ⁻¹ᵁ gradientOpen φ i k := by
  let f := affinePoint φ i ρ
  let U := coordinateOpen φ i
  let h := affinePoint_le φ i ρ
  let p := pderiv (i.castSucc.succAbove k) (equation φ)
  have he : evaluate φ i U le_rfl p = normalOn φ i k :=
    congrArg (onChart φ i U le_rfl) (partial_succAbove φ i k)
  have hp : (f.appLE U ⊤ h).hom (normalOn φ i k) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (ρ (chartMap φ i (pderiv k (F φ i)))) := by
    rw [← he]
    exact (affinePoint_top_evaluate φ i ρ p).trans
      (congrArg ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp ρ) (partial_succAbove φ i k))
  have hh : IsUnit ((f.appLE U ⊤ h).hom (normalOn φ i k)) := hp ▸
    hu.map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  have hx := Scheme.basicOpen_appLE f ⊤ U h (normalOn φ i k)
  rw [(Spec (CommRingCat.of B)).basicOpen_of_isUnit hh, top_inf_eq] at hx
  exact hx.le

open HodgeComputer.CechDeRham

theorem affinePoint_overBase [Algebra R B] (ρ : chart φ i →ₐ[R] B) :
    affinePoint φ i ρ.toRingHom ≫ toBase φ =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [affinePoint, Category.assoc, Category.assoc, affineChart_overBase, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ρ.commutes))

theorem affinePoint_secPullback [Algebra R B] (ρ : chart φ i →ₐ[R] B)
    (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (hρ : ⊤ ≤ affinePoint φ i ρ.toRingHom ⁻¹ᵁ V) (p : MvPolynomial (Fin 5) R) :
    secPullback (affinePoint_overBase φ i ρ) hρ (evaluateAlg φ i V hi p) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (ρ (chartMap φ i (dehom i p))) :=
  affinePoint_subopen_evaluate φ i ρ.toRingHom V hi hρ p

end CycleQ2WeightedChartTransition

#print axioms CycleQ2WeightedChartTransition.chart_inv_top_evaluate

#print axioms CycleQ2WeightedChartTransition.affinePoint_top_evaluate

#print axioms CycleQ2WeightedChartTransition.affinePoint_subopen_evaluate
#print axioms CycleQ2WeightedChartTransition.affinePoint_le_gradient

#print axioms CycleQ2WeightedChartTransition.affinePoint_secPullback
