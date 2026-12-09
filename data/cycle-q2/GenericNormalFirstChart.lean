import Proposal.GenericHypersurfaceVolume
import Proposal.GeometricHodgeEulerChartBinding

/-!
# The original normal-first affine hypersurface chart

Exact dependency extraction from the pinned aa6b96f proposal.
The original public declarations and mathematical normalizations are retained.
Verification and any ordinary-option elaboration repairs are recorded separately
in recovery/actual-volume-extraction.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2HodgeNormalFirstChart
open CategoryTheory AlgebraicGeometry MvPolynomial Module
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (coordinateOpen toBase)
open CycleQ2HodgeEuler (F chart chartMap)
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

/-- This only permutes the original four affine variables: w first,
then the three retained weight-one coordinates in their original order. -/
def polynomial (i : Fin 4) : Poly R := rename (finRotate 4) (F φ i)

def chartEquiv (i : Fin 4) : chart φ i ≃ₐ[R] Hyp (polynomial φ i) :=
  Ideal.quotientEquivAlg _ _ (MvPolynomial.renameEquiv R (finRotate 4)) (by
    rw [Ideal.map_span,Set.image_singleton]
    rfl)

theorem chartEquiv_polynomial (i : Fin 4) (p : Poly R) :
    chartEquiv φ i (chartMap φ i p) = mk (polynomial φ i) (rename (finRotate 4) p) := rfl

theorem gradient_entry (i j : Fin 4) :
    gradientEntry (polynomial φ i) (finRotate 4 j) =
      chartEquiv φ i (gradientEntry (F φ i) j) := by
  change mk (polynomial φ i) (pderiv (finRotate 4 j) (rename (finRotate 4) (F φ i))) =
    mk (polynomial φ i) (rename (finRotate 4) (pderiv j (F φ i)))
  rw [pderiv_rename (finRotate 4).injective]

/-- The original Jacobian unit-ideal certificate is transported by the
actual quotient isomorphism, rather than assumed again after reordering. -/
theorem gradient_span (i : Fin 4)
    (hg : Ideal.span (Set.range (gradientEntry (F φ i))) = ⊤) :
    Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤ := by
  have hm := congrArg (Ideal.map (chartEquiv φ i).toRingHom) hg
  rw [Ideal.map_span,Ideal.map_top] at hm
  have he : Set.range (gradientEntry (polynomial φ i)) =
      (chartEquiv φ i) '' Set.range (gradientEntry (F φ i)) := by
    ext a
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨gradientEntry (F φ i) ((finRotate 4).symm j),⟨_,rfl⟩,?_⟩
      simpa only [Equiv.apply_symm_apply] using
        (gradient_entry φ i ((finRotate 4).symm j)).symm
    · rintro ⟨a,⟨j,rfl⟩,rfl⟩
      exact ⟨finRotate 4 j,gradient_entry φ i j⟩
  rw [he]
  exact hm

/-- The same genuine affine chart, with precisely this variable order. -/
def affineChart (i : Fin 4) : (coordinateOpen φ i).toScheme ≅
    Spec (CommRingCat.of (Hyp (polynomial φ i))) :=
  CycleQ2HodgeEulerChartBinding.affineChart φ i ≪≫
    Scheme.Spec.mapIso (chartEquiv φ i).toRingEquiv.toCommRingCatIso.symm.op

theorem affineChart_overBase (i : Fin 4) :
    (affineChart φ i).inv ≫ (coordinateOpen φ i).ι ≫ toBase φ =
      Spec.map (CommRingCat.ofHom (algebraMap R (Hyp (polynomial φ i)))) := by
  change (Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫
    (CycleQ2HodgeEulerChartBinding.affineChart φ i).inv) ≫
      (coordinateOpen φ i).ι ≫ toBase φ = _
  rw [Category.assoc,CycleQ2HodgeEulerChartBinding.affineChart_overBase,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (chartEquiv φ i).commutes))


end CycleQ2HodgeNormalFirstChart

namespace CycleQ2HodgeNormalCoordinateChange
open MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (equation)
open CycleQ2HodgeEuler (dehom)
open CycleQ2HodgeEulerChartDerivations (Poly)
open CycleQ2HodgeNormalFirstChart (polynomial)
variable {K : Type} [CommRing K]

/-- Dehomogenization of the original weighted polynomial, in the
normal-first order used by the actual residue frame. -/
def normalDehom (i : Fin 4) : MvPolynomial (Fin 5) K →ₐ[K] Poly K :=
  (MvPolynomial.renameEquiv K (finRotate 4)).toAlgHom.comp (dehom i)

theorem normalDehom_equation (φ : CoeffRing →+* K) (i : Fin 4) :
    normalDehom i (equation φ) = polynomial φ i := rfl

@[simp] theorem normalDehom_last (i : Fin 4) :
    normalDehom (K := K) i (X (Fin.last 4)) = X 0 := by
  have hj : i.castSucc.succAbove (Fin.last 3) = Fin.last 4 := by fin_cases i <;> decide
  change rename (finRotate 4) (dehom (R := K) i (X (Fin.last 4))) = X 0
  rw [← hj,CycleQ2HodgeEuler.dehom_X_succAbove,rename_X]
  rfl

@[simp] theorem normalDehom_linear (i l : Fin 4) :
    normalDehom (K := K) i (X l.castSucc) =
      Fin.insertNth (α := fun _ => Poly K) i 1
        (fun a : Fin 3 => (X a.succ : Poly K)) l := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · rw [Fin.insertNth_apply_same]
    change rename (finRotate 4) (dehom (R := K) i (X i.castSucc)) = 1
    rw [CycleQ2HodgeEuler.dehom_X_self,map_one]
  · have hj : i.castSucc.succAbove a.castSucc = (i.succAbove a).castSucc := by
      fin_cases i <;> fin_cases a <;> decide
    change rename (finRotate 4) (dehom (R := K) i (X (i.succAbove a).castSucc)) = _
    rw [Fin.insertNth_apply_succAbove,← hj,CycleQ2HodgeEuler.dehom_X_succAbove,rename_X]
    congr 1
    fin_cases a <;> decide


end CycleQ2HodgeNormalCoordinateChange
end
#print axioms CycleQ2HodgeNormalFirstChart.gradient_span
#print axioms CycleQ2HodgeNormalFirstChart.affineChart_overBase
#print axioms CycleQ2HodgeNormalCoordinateChange.normalDehom_linear
