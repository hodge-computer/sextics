import Proposal.GeometricWeightedChartTransition
import HodgeComputer.Constructions.CechDeRham.Local

/-! # Normalized projective coordinates in the native relative de Rham section algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeEuler CycleQ2HodgeEulerChartBinding
open CycleQ2GenericSexticGradient (CoeffRing)
namespace CycleQ2WeightedChartTransition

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

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (i : Fin 4)

theorem coordinateOpen_toSpecΓ_coeff :
    (coordinateOpen φ i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartCoefficient φ i) ≫
        Proj.awayToSection (grade φ) (coord φ i.castSucc)) =
      (coordinateOpen φ i).ι ≫ toBase φ := by
  erw [Spec.map_comp, ← Category.assoc]
  change (coordinateChart φ i).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing φ i))) = _
  rw [← coordinateChart_overBase φ i, Iso.hom_inv_id_assoc]

theorem evaluate_C (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) (c : R) :
    evaluate φ i V hi (C c) =
      CycleQ2HodgeEulerSheaf.sectionMap φ i V hi (chartCoefficient φ i c) := by
  let u := (chartEquiv φ i).symm.toAlgHom.comp ((chartMap φ i).comp (dehom i))
  exact congrArg (CycleQ2HodgeEulerSheaf.sectionMap φ i V hi) (u.commutes c)

theorem evaluate_equation (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) :
    evaluate φ i V hi (equation φ) = 0 := by
  change onChart φ i V hi (chartMap φ i (F φ i)) = 0
  rw [chartMap_F, map_zero]

theorem evaluate_frame (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) :
    evaluate φ i V hi (X i.castSucc) = 1 := by
  change onChart φ i V hi (chartMap φ i (dehom i (X i.castSucc))) = 1
  rw [dehom_X_self, map_one, map_one]

theorem evaluate_C_sec (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) (c : R) :
    evaluate φ i V hi (C c) = algebraMap R (Sec (toBase φ) V) c := by
  let U := coordinateOpen φ i
  let ρ := (Proj.awayToSection (grade φ) (coord φ i.castSucc)).hom.comp (chartCoefficient φ i)
  have he : ρ = secStrHom (toBase φ) U := secStrHom_of_specFactor _ _
    (IsAffine.of_isIso (affineChart φ i).hom) ρ (coordinateOpen_toSpecΓ_coeff φ i)
  rw [evaluate_C φ i V hi]
  change secRes (toBase φ) hi (ρ c) = _
  rw [RingHom.congr_fun he]
  exact (secRes (toBase φ) hi).commutes c

def evaluateAlg (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) :
    MvPolynomial (Fin 5) R →ₐ[R] Sec (toBase φ) V where
  toRingHom := evaluate φ i V hi
  commutes' := evaluate_C_sec φ i V hi

theorem evaluate_eq_aeval (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (p : MvPolynomial (Fin 5) R) :
    evaluate φ i V hi p =
      (aeval (fun k : Fin 5 => evaluate φ i V hi (X k)) :
        MvPolynomial (Fin 5) R →ₐ[R] Sec (toBase φ) V) p :=
  AlgHom.congr_fun (aeval_unique (evaluateAlg φ i V hi)) p

/-- The inverse normal associated to chart `(i,k)`, expressed in the coordinate frame
`a` on any subopen of their intersection. -/
theorem normal_unit_in_frame (a k : Fin 4) (V : (threefold φ).Opens)
    (ha : V ≤ coordinateOpen φ a) (h : V ≤ gradientOpen φ i k) :
    IsUnit (evaluate φ a V ha (pderiv (i.castSucc.succAbove k) (equation φ))) := by
  let hi := h.trans (gradientOpen_le φ i k)
  rw [normal_change φ a i V ha hi]
  exact ((CycleQ2HodgeTwistRatios.transition φ a i V ha hi).isUnit.pow _).mul
    (evaluate_normal_isUnit φ i V k h)

def normalInverse (a k : Fin 4) (V : (threefold φ).Opens)
    (ha : V ≤ coordinateOpen φ a) (h : V ≤ gradientOpen φ i k) : Sec (toBase φ) V :=
  (↑((normal_unit_in_frame φ i a k V ha h).unit⁻¹) : Γ(threefold φ,V))

theorem normalInverse_mul (a k : Fin 4) (V : (threefold φ).Opens)
    (ha : V ≤ coordinateOpen φ a) (h : V ≤ gradientOpen φ i k) :
    normalInverse φ i a k V ha h * evaluateAlg φ a V ha
      (pderiv (i.castSucc.succAbove k) (equation φ)) = 1 :=
  (normal_unit_in_frame φ i a k V ha h).val_inv_mul

theorem normalInverse_restrict (a k : Fin 4) (V W : (threefold φ).Opens)
    (ha : V ≤ coordinateOpen φ a) (h : V ≤ gradientOpen φ i k) (hWV : W ≤ V) :
    secRes (toBase φ) hWV (normalInverse φ i a k V ha h) =
      normalInverse φ i a k W (hWV.trans ha) (hWV.trans h) := by
  let p := pderiv (i.castSucc.succAbove k) (equation φ)
  let r := secRes (toBase φ) hWV
  have he : r (evaluateAlg φ a V ha p) = evaluateAlg φ a W (hWV.trans ha) p :=
    evaluate_restrict φ a V ha W hWV p
  apply left_inv_eq_right_inv (a := evaluateAlg φ a W (hWV.trans ha) p)
  · rw [← he]
    exact (r.map_mul _ _).symm.trans ((congrArg r (normalInverse_mul φ i a k V ha h)).trans r.map_one)
  · rw [mul_comm]
    exact normalInverse_mul φ i a k W (hWV.trans ha) (hWV.trans h)

end CycleQ2WeightedChartTransition

#print axioms CycleQ2WeightedChartTransition.evaluate_eq_aeval
#print axioms CycleQ2WeightedChartTransition.evaluate_equation
#print axioms CycleQ2WeightedChartTransition.evaluate_frame

#print axioms CycleQ2WeightedChartTransition.normalInverse_restrict
