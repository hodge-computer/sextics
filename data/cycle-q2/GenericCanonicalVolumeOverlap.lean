import Proposal.GenericWeightedChartJacobian
import Proposal.GenericTopExteriorCoordinates
import Mathlib.RingTheory.Kaehler.Basic
import Proposal.GenericBezoutResidueChange
import Proposal.GenericNormalChartSectionMap
import Proposal.GenericWeightedHomogeneousScale

/-!
# The canonical residue volume on overlapping weighted charts

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Actual differential volume of a weighted chart transition

The published weighted coordinate substitution and its determinant induce
this equality of ordinary universal Kahler four-forms over any base ring.
This is an exact dependency extraction; no geometric transition premise
is added beyond the actual inverse-coordinate identity.
-/
noncomputable section
namespace CycleQ2HodgeNormalCoordinateChange
open Module
open CycleQ2LiteralThreefoldResidueCoordinates
  (linearValues linearDirections jacobianColumns jacobianColumns_det changedCoordinate)
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

private def realization (x : Option (Fin 3) → R) :
    (Fin 4 → R) →ₗ[R] KaehlerDifferential K R :=
  (Pi.basisFun R (Fin 4)).constr R
    (fun l => KaehlerDifferential.D K R (x (finSuccEquiv 3 l)))

private theorem realization_basis (x : Option (Fin 3) → R) (l : Fin 4) :
    realization (K := K) x (Pi.basisFun R (Fin 4) l) =
      KaehlerDifferential.D K R (x (finSuccEquiv 3 l)) :=
  Basis.constr_basis _ _ _ _

private theorem realization_direction (i : Fin 4) (x : Option (Fin 3) → R) (l : Fin 4) :
    realization (K := K) x (linearDirections (R := R) i l) =
      KaehlerDifferential.D K R (linearValues i x l) := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · simp [linearDirections,linearValues]
  · simp only [linearDirections,linearValues,Fin.insertNth_apply_succAbove,
      realization_basis,finSuccEquiv_succ]

private theorem realizedColumn (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R)
    (ht : t * x (some k) = 1) (l : Fin 4) :
    realization (K := K) x (jacobianColumns i k x t l) =
      KaehlerDifferential.D K R (changedCoordinate i (i.succAbove k) x t (finSuccEquiv 3 l)) := by
  have hinv := (KaehlerDifferential.D K R).leibniz_of_mul_eq_one ht
  induction l using Fin.cases with
  | zero =>
    simp only [jacobianColumns,Fin.cons_zero,map_sub,map_smul,realization_basis,
      finSuccEquiv_zero,finSuccEquiv_succ,changedCoordinate,Derivation.leibniz,
      Derivation.leibniz_pow,hinv,Nat.reduceSub,pow_one]
    rw [← Nat.cast_smul_eq_nsmul R]
    simp only [Nat.cast_ofNat,smul_smul]
    module
  | succ l =>
    simp only [jacobianColumns,Fin.cons_succ,map_sub,map_smul,realization_direction,
      realization_basis,finSuccEquiv_succ,changedCoordinate,Derivation.leibniz,hinv,
      linearValues,smul_smul]
    module

def coordinateVolume (x : Option (Fin 3) → R) : ⋀[R]^4 (KaehlerDifferential K R) :=
  exteriorPower.ιMulti R 4 (fun l => KaehlerDifferential.D K R (x (finSuccEquiv 3 l)))

theorem coordinateVolume_change (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → R) (t : R)
    (ht : t * x (some k) = 1) :
    coordinateVolume (K := K) (changedCoordinate i (i.succAbove k) x t) =
      ((-1 : R)^(i.val+(i.succAbove k).val)*t^6) • coordinateVolume (K := K) x := by
  have he := congrArg (exteriorPower.map 4 (realization (K := K) x))
    (CycleQ2ResidueWedgeLinear.topWedge_eq_det_smul
      (Pi.basisFun R (Fin 4)) (jacobianColumns i k x t))
  simpa only [exteriorPower.map_apply_ιMulti,map_smul,Function.comp_def,
    realizedColumn i k x t ht,realization_basis,coordinateVolume,jacobianColumns_det] using he

end CycleQ2HodgeNormalCoordinateChange

end

/-!
## Canonical residue overlap on the actual generic projective charts

Exact declaration extraction from the pinned aa6b96f proposal.
Original public names, source maps, and mathematical statements are retained.
Elaboration status and any subsequent proof repairs are recorded separately.
-/

section

noncomputable section
namespace CycleQ2HodgeNormalCoordinateChange

open MvPolynomial Module
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceDehomogenizedChart (weight_last weight_castSucc)
open CycleQ2GeometricHodgeThreefold (equation equation_homogeneous)
open CycleQ2HodgeEuler (dehom)
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2LiteralThreefoldResidueCoordinates
  (linearValues linearDirections jacobianColumns jacobianColumns_det changedCoordinate)
open scoped TensorProduct

variable {K : Type} [CommRing K]

variable {R : Type} [CommRing R] [Algebra K R]

theorem eval_linear (i l : Fin 4) (x : Option (Fin 3) → R) :
    aeval (x ∘ finSuccEquiv 3) (normalDehom (K := K) i (X l.castSucc)) =
      linearValues i x l := by
  rw [normalDehom_linear]
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · simp [linearValues]
  · simp [linearValues,Function.comp_def]

theorem changed_linear (i j l : Fin 4) (x : Option (Fin 3) → R) (t : R)
    (ht : t * linearValues i x j = 1) :
    linearValues j (changedCoordinate i j x t) l = t * linearValues i x l := by
  refine Fin.succAboveCases j ?_ (fun a => ?_) l
  · simpa only [linearValues,Fin.insertNth_apply_same] using ht.symm
  · simp only [linearValues,Fin.insertNth_apply_succAbove,changedCoordinate]
    exact mul_comm _ _

/-- The weighted homogeneity of the original equation gives its exact
change in the actual normal-first affine variables over any coefficient
algebra. -/
theorem homogeneous_change (i j : Fin 4) (x : Option (Fin 3) → R) (t : R)
    (ht : t * linearValues i x j = 1) (p : MvPolynomial (Fin 5) K)
    {n : ℕ} (hp : p.IsWeightedHomogeneous geometricWeight n) :
    aeval (changedCoordinate i j x t ∘ finSuccEquiv 3) (normalDehom j p) =
      t^n * aeval (x ∘ finSuccEquiv 3) (normalDehom i p) := by
  let f := (aeval (x ∘ finSuccEquiv 3)).comp (normalDehom (K := K) i)
  let y : Fin 5 → R := fun l => f (X l)
  have hf : aeval y = f := by ext l; exact aeval_X y l
  have he : (aeval (changedCoordinate i j x t ∘ finSuccEquiv 3)).comp
      (normalDehom (K := K) j) = aeval (fun l => t^geometricWeight l * y l) := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [aeval_X]
    change aeval (changedCoordinate i j x t ∘ finSuccEquiv 3)
      (normalDehom (K := K) j (X l)) =
        t^geometricWeight l * aeval (x ∘ finSuccEquiv 3) (normalDehom (K := K) i (X l))
    refine Fin.lastCases ?_ (fun a => ?_) l
    · rw [normalDehom_last,normalDehom_last,aeval_X,aeval_X,weight_last]
      change x none * t^2 = t^2 * x none
      exact mul_comm _ _
    · rw [eval_linear,eval_linear,weight_castSucc,pow_one,changed_linear i j a x t ht]
  change ((aeval (changedCoordinate i j x t ∘ finSuccEquiv 3)).comp
      (normalDehom (K := K) j)) p = t^n * f p
  rw [he,← hf]
  exact CycleQ2IncidenceDehomogenizedChart.weighted_homogeneous_eval_scale
    (algebraMap K R) y t p n hp

theorem equation_change (φ : CoeffRing →+* K) (i j : Fin 4)
    (x : Option (Fin 3) → R) (t : R) (ht : t * linearValues i x j = 1) :
    aeval (changedCoordinate i j x t ∘ finSuccEquiv 3) (polynomial φ j) =
      t^6 * aeval (x ∘ finSuccEquiv 3) (polynomial φ i) :=
  homogeneous_change i j x t ht (equation φ) (equation_homogeneous φ)

end CycleQ2HodgeNormalCoordinateChange
end

noncomputable section
namespace CycleQ2HodgeNormalCoordinateChange

open MvPolynomial Module
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry dx gradient_relation)
open CycleQ2HodgeHypersurfaceVolume (volume bezout gradient_smul_volume)
open CycleQ2LiteralThreefoldResidueCoordinates (linearValues changedCoordinate)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2ExteriorTopBaseChange
open scoped TensorProduct KaehlerDifferential

variable {K R S : Type} [CommRing K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra R S] [Algebra K S] [IsScalarTower K R S]

private theorem tensor_scale (a : R) (m : Ω[R⁄K]) :
    (1 : S) ⊗ₜ[R] (a • m) = algebraMap R S a • ((1 : S) ⊗ₜ[R] m) := by
  rw [TensorProduct.tmul_smul]
  exact (IsScalarTower.algebraMap_smul S a _).symm

def chartMap (q : Poly K) (x : Option (Fin 3) → R)
    (hz : algebraMap R S (aeval (x ∘ finSuccEquiv 3) q) = 0) : Hyp q →ₐ[K] S :=
  Ideal.Quotient.liftₐ _
    ((IsScalarTower.toAlgHom K R S).comp (aeval (x ∘ finSuccEquiv 3)))
    (fun _ hx => (Ideal.span_singleton_le_iff_mem
      (RingHom.ker ((IsScalarTower.toAlgHom K R S).comp
        (aeval (x ∘ finSuccEquiv 3))).toRingHom)).mpr hz hx)

@[simp] theorem chartMap_mk (q : Poly K) (x : Option (Fin 3) → R)
    (hz : algebraMap R S (aeval (x ∘ finSuccEquiv 3) q) = 0) (p : Poly K) :
    chartMap q x hz (mk q p) = algebraMap R S (aeval (x ∘ finSuccEquiv 3) p) := rfl

def restrictedDifferentials (x : Option (Fin 3) → R) (l : Fin 4) : S ⊗[R] Ω[R⁄K] :=
  (1 : S) ⊗ₜ[R] KaehlerDifferential.D K R (x (finSuccEquiv 3 l))

theorem map_restrictedDifferentials (q : Poly K) (x : Option (Fin 3) → R)
    (hz : algebraMap R S (aeval (x ∘ finSuccEquiv 3) q) = 0) (l : Fin 4) :
    KaehlerDifferential.mapBaseChange K R S (restrictedDifferentials (K := K) (S := S) x l) =
      dx q (chartMap q x hz) l := by
  rw [restrictedDifferentials,KaehlerDifferential.mapBaseChange_tmul,one_smul,
    KaehlerDifferential.map_D]
  change KaehlerDifferential.D K S _ = KaehlerDifferential.D K S _
  rw [chartMap_mk,aeval_X] <;> rfl

theorem conormal_gradient (q : Poly K) (x : Option (Fin 3) → R)
    (hz : algebraMap R S (aeval (x ∘ finSuccEquiv 3) q) = 0) :
    (1 : S) ⊗ₜ[R] KaehlerDifferential.D K R (aeval (x ∘ finSuccEquiv 3) q) =
      ∑ l : Fin 4, chartMap q x hz (gradientEntry q l) •
        restrictedDifferentials (K := K) (S := S) x l := by
  rw [CycleQ2PolynomialChainRule.apply (aeval (x ∘ finSuccEquiv 3))
    (KaehlerDifferential.D K R),TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [tensor_scale]
  simp only [gradientEntry,chartMap_mk,restrictedDifferentials,aeval_X,Function.comp_apply]

theorem targetEquation_zero (φ : CoeffRing →+* K) (i j : Fin 4)
    (x : Option (Fin 3) → R) (t : R) (ht : t * linearValues i x j = 1)
    (hz : algebraMap R S (aeval (x ∘ finSuccEquiv 3) (polynomial φ i)) = 0) :
    algebraMap R S
      (aeval (changedCoordinate i j x t ∘ finSuccEquiv 3) (polynomial φ j)) = 0 := by
  rw [equation_change φ i j x t ht,map_mul,hz,mul_zero]

theorem conormal_change (φ : CoeffRing →+* K) (i j : Fin 4)
    (x : Option (Fin 3) → R) (t : R) (ht : t * linearValues i x j = 1)
    (hz : algebraMap R S (aeval (x ∘ finSuccEquiv 3) (polynomial φ i)) = 0) :
    (1 : S) ⊗ₜ[R] KaehlerDifferential.D K R
      (aeval (changedCoordinate i j x t ∘ finSuccEquiv 3) (polynomial φ j)) =
      (algebraMap R S t)^6 • ((1 : S) ⊗ₜ[R] KaehlerDifferential.D K R
        (aeval (x ∘ finSuccEquiv 3) (polynomial φ i))) := by
  rw [equation_change φ i j x t ht,Derivation.leibniz,TensorProduct.tmul_add,
    tensor_scale,tensor_scale,hz,zero_smul,add_zero,map_pow]

abbrev Ambient (K : Type) [CommRing K] (k : Fin 3) :=
  Localization.Away (X k.succ : Poly K)

def overlapCoordinates (k : Fin 3) (a : Option (Fin 3)) : Ambient K k :=
  algebraMap (Poly K) (Ambient K k) (X ((finSuccEquiv 3).symm a))

def overlapInverse (k : Fin 3) : Ambient K k :=
  IsLocalization.Away.invSelf (X k.succ : Poly K)

theorem overlapInverse_mul (k : Fin 3) :
    overlapInverse (K := K) k * overlapCoordinates k (some k) = 1 := by
  rw [mul_comm]
  have hk : (finSuccEquiv 3).symm (some k) = k.succ := by
    apply (finSuccEquiv 3).injective
    simp only [Equiv.apply_symm_apply, finSuccEquiv_succ]
  change algebraMap (Poly K) (Ambient K k) (X ((finSuccEquiv 3).symm (some k))) *
    overlapInverse (K := K) k = 1
  rw [hk]
  exact IsLocalization.Away.mul_invSelf (X k.succ : Poly K)

def overlapBasis (k : Fin 3) : Basis (Fin 4) (Ambient K k) Ω[Ambient K k⁄K] := by
  letI : Algebra.FormallyEtale (Poly K) (Ambient K k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Ambient K k)
      (Submonoid.powers (X k.succ : Poly K))
  exact ((KaehlerDifferential.mvPolynomialBasis K (Fin 4)).baseChange (Ambient K k)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Poly K) (Ambient K k))

@[simp] theorem overlapBasis_apply (k : Fin 3) (l : Fin 4) :
    overlapBasis (K := K) k l = KaehlerDifferential.D K (Ambient K k)
      (overlapCoordinates k (finSuccEquiv 3 l)) := by
  simp only [overlapBasis,Basis.map_apply,Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]
  change KaehlerDifferential.mapBaseChange K (Poly K) (Ambient K k) _ = _
  rw [KaehlerDifferential.mapBaseChange_tmul,one_smul,KaehlerDifferential.map_D]
  simp only [overlapCoordinates,Equiv.symm_apply_apply]

variable (φ : CoeffRing →+* K) (i : Fin 4) (k : Fin 3)
  (B : Type) [CommRing B] [Algebra (Ambient K k) B]
  [Algebra K B] [IsScalarTower K (Ambient K k) B]

private theorem overlap_linear_inverse :
    overlapInverse (K := K) k * linearValues i (overlapCoordinates k) (i.succAbove k) = 1 := by
  simpa only [linearValues,Fin.insertNth_apply_succAbove] using overlapInverse_mul (K := K) k

private theorem overlap_factor_unit :
    IsUnit ((algebraMap (Ambient K k) B (overlapInverse k))^6) := by
  have hu : IsUnit (overlapInverse (K := K) k) :=
    isUnit_of_dvd_one ⟨overlapCoordinates k (some k),(overlapInverse_mul k).symm⟩
  exact (hu.map (algebraMap (Ambient K k) B)).pow 6

private theorem restricted_volume_change :
    exteriorPower.ιMulti B 4
      (restrictedDifferentials (K := K) (R := Ambient K k) (S := B)
        (changedCoordinate i (i.succAbove k) (overlapCoordinates (K := K) k)
          (overlapInverse (K := K) k))) =
      ((-1 : B)^(i.val+(i.succAbove k).val) *
        (algebraMap (Ambient K k) B (overlapInverse k))^6) •
      exteriorPower.ιMulti B 4
        (restrictedDifferentials (K := K) (R := Ambient K k) (S := B)
          (overlapCoordinates (K := K) k)) := by
  unfold restrictedDifferentials
  have he := congrArg (topBaseChange (S := B) (overlapBasis (K := K) k))
    (coordinateVolume_change (K := K) i k (overlapCoordinates k) (overlapInverse k)
      (overlapInverse_mul k))
  simpa only [coordinateVolume,restrictedDifferentials,topBaseChange_wedge,
    map_smulₛₗ,map_mul,map_pow,map_neg,map_one] using he

/-- The two actual regular quotient residues agree after their projective
orientation signs. Both conormals and both ambient volumes have been
computed from the same original weighted equation over the coefficient
ring; no choice of a Jacobian pivot enters this equality. -/
theorem volume_overlap
    (hgi : Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (hgj : Ideal.span (Set.range (gradientEntry (polynomial φ (i.succAbove k)))) = ⊤)
    (hf : algebraMap (Ambient K k) B
      (aeval (overlapCoordinates k ∘ finSuccEquiv 3) (polynomial φ i)) = 0) :
    (-1 : B)^(i.succAbove k).val • exteriorPullback
      (chartMap (polynomial φ (i.succAbove k))
        (changedCoordinate i (i.succAbove k) (overlapCoordinates k) (overlapInverse k))
        (targetEquation_zero φ i (i.succAbove k) (overlapCoordinates k) (overlapInverse k)
          (overlap_linear_inverse i k) hf)) 3 (volume (polynomial φ (i.succAbove k)) hgj) =
      (-1 : B)^i.val • exteriorPullback
        (chartMap (polynomial φ i) (overlapCoordinates k) hf) 3 (volume (polynomial φ i) hgi) := by
  let j := i.succAbove k
  let x := overlapCoordinates (K := K) k
  let y := changedCoordinate i j x (overlapInverse k)
  let fx := chartMap (polynomial φ i) x hf
  let fy := chartMap (polynomial φ j) y
    (targetEquation_zero φ i j x (overlapInverse k) (overlap_linear_inverse i k) hf)
  let b := (overlapBasis (K := K) k).baseChange B
  let v := restrictedDifferentials (K := K) (S := B) y
  let q := KaehlerDifferential.mapBaseChange K (Ambient K k) B
  let g := (algebraMap (Ambient K k) B (overlapInverse k))^6
  let a : Fin 4 → B := fun l => fx (gradientEntry (polynomial φ i) l)
  let a' : Fin 4 → B := fun l => fy (gradientEntry (polynomial φ j) l)
  have hb : ⇑b = restrictedDifferentials (K := K) (S := B) x := by
    funext l
    simp only [b,Basis.baseChange_apply,overlapBasis_apply] <;> rfl
  have hx : q ∘ b = dx (polynomial φ i) fx := by
    rw [hb]
    exact funext (map_restrictedDifferentials (polynomial φ i) x hf)
  have hy : q ∘ v = dx (polynomial φ j) fy :=
    funext (map_restrictedDifferentials (polynomial φ j) y _)
  have hz : ∑ l, a l • q (b l) = 0 := by
    change ∑ l, a l • (q ∘ b) l = 0
    rw [hx]
    exact gradient_relation (polynomial φ i) fx
  have hn : ∑ l, a' l • v l = g • ∑ l, a l • b l := by
    rw [hb]
    change (∑ l, fy (gradientEntry (polynomial φ j) l) •
      restrictedDifferentials (K := K) (S := B) y l) = _
    rw [← conormal_gradient,← conormal_gradient]
    exact conormal_change φ i j x (overlapInverse k) (overlap_linear_inverse i k) hf
  have hv0 : b.det v = (-1 : B)^(i.val+j.val) * g := by
    have hw := restricted_volume_change (K := K) i k B
    rw [← hb] at hw
    have he := congrArg (topCoordinate b) hw
    rw [map_smul,topCoordinate_basis,smul_eq_mul,mul_one,topCoordinate_wedge] at he
    simpa only [Basis.det_apply] using he
  have hv : (-1 : B)^j.val * b.det v = g * (-1 : B)^i.val := by
    rw [hv0,pow_add]
    have hs : (-1 : B)^j.val * (-1 : B)^j.val = 1 := by rw [← mul_pow]; simp
    calc
      _ = ((-1 : B)^j.val * (-1 : B)^j.val) * (g * (-1 : B)^i.val) := by ring
      _ = _ := by rw [hs,one_mul]
  obtain ⟨c,hc⟩ := bezout (polynomial φ i) hgi
  obtain ⟨c',hc'⟩ := bezout (polynomial φ j) hgj
  have hcx : ∑ l, fx (c l) * a l = 1 := by
    simpa only [a,map_sum,map_mul,map_one] using congrArg fx hc
  have hcy : ∑ l, fy (c' l) * a' l = 1 := by
    simpa only [a',map_sum,map_mul,map_one] using congrArg fy hc'
  apply CycleQ2LiteralThreefoldResidueGluing.bezout_residue_change
    b q a a' _ _ hcx hcy v g _ _ (overlap_factor_unit k B) hv hn hz
  · intro l
    rw [hx]
    exact gradient_smul_volume (polynomial φ i) hgi fx l
  · intro l
    rw [hy]
    exact gradient_smul_volume (polynomial φ j) hgj fy l

end CycleQ2HodgeNormalCoordinateChange
end

noncomputable section
namespace CycleQ2HodgeCanonicalChartVolumes

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceDehomogenizedChart (weight_last weight_castSucc)
open CycleQ2GeometricHodgeThreefold
  (threefold toBase coordinateOpen coord grade quotient quotient_mem_grade
    coord_mem_grade weightOne_mem_grade)
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk mk_equation)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial affineChart affineChart_overBase)
open CycleQ2HodgeNormalCoordinateChange
  (normalDehom normalDehom_last normalDehom_linear Ambient overlapCoordinates overlapInverse)
open CycleQ2LiteralThreefoldResidueCoordinates (linearValues changedCoordinate)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2HodgeTwistRatios (normalized ratio ratio_self ratio_comp normalized_change transition)
open CycleQ2RelativeAffineChartSections (chartAlgHom)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open scoped KaehlerDifferential

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

attribute [local instance] sectionAlgebra

theorem sectionMap_normal (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) :
    sectionMap φ i W hi (mk (polynomial φ i) (X 0)) =
      normalized φ i (coord φ (Fin.last 4))
        (show coord φ (Fin.last 4) ∈ grade φ 2 from coord_mem_grade φ (Fin.last 4)) W hi := by
  simpa only [normalDehom_last,weight_last,coord] using sectionMap_normalized φ i W hi 2
    (X (Fin.last 4)) (by simpa only [weight_last] using
      isWeightedHomogeneous_X K geometricWeight (Fin.last 4))

theorem sectionMap_base (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (a : Fin 3) :
    sectionMap φ i W hi (mk (polynomial φ i) (X a.succ)) = ratio φ i (i.succAbove a) W hi := by
  simpa only [normalDehom_linear,Fin.insertNth_apply_succAbove,weight_castSucc,
    ratio,CycleQ2HodgeTwistRatios.x,coord] using
    sectionMap_normalized φ i W hi 1 (X (i.succAbove a).castSucc)
      (by simpa only [weight_castSucc] using
        isWeightedHomogeneous_X K geometricWeight (i.succAbove a).castSucc)

def coordinateValues (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (a : Option (Fin 3)) : Γ(threefold φ,W) :=
  sectionMap φ i W hi (mk (polynomial φ i) (X ((finSuccEquiv 3).symm a)))

theorem linearValues_eq_ratio (i : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (l : Fin 4) :
    linearValues i (coordinateValues φ i W hi) l = ratio φ i l W hi := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · rw [linearValues,Fin.insertNth_apply_same,ratio_self]
  · rw [linearValues,Fin.insertNth_apply_succAbove]
    have ha : (finSuccEquiv 3).symm (some a) = a.succ := by
      apply (finSuccEquiv 3).injective
      simp only [Equiv.apply_symm_apply,finSuccEquiv_succ]
    rw [coordinateValues,ha]
    exact sectionMap_base φ i W hi a

/-- The scheme-theoretic fractions give exactly the weighted coordinate
change used by the ambient conormal calculation. -/
theorem coordinateValues_change (i j : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ j) :
    coordinateValues φ j W hj =
      changedCoordinate i j (coordinateValues φ i W hi) (ratio φ j i W hj) := by
  funext a
  cases a with
  | none =>
    change sectionMap φ j W hj (mk (polynomial φ j) (X 0)) =
      sectionMap φ i W hi (mk (polynomial φ i) (X 0)) * ratio φ j i W hj ^ 2
    rw [sectionMap_normal,sectionMap_normal,
      normalized_change φ j i _ _ W hj hi,mul_comm]
  | some a =>
    change sectionMap φ j W hj (mk (polynomial φ j) (X a.succ)) =
      linearValues i (coordinateValues φ i W hi) (j.succAbove a) * ratio φ j i W hj
    rw [sectionMap_base,linearValues_eq_ratio,mul_comm,ratio_comp]

variable (i : Fin 4) (k : Fin 3) (W : (threefold φ).Opens)
  (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ (i.succAbove k))

include hj in
private theorem overlap_coordinate_unit :
    IsUnit (sectionMap φ i W hi (mk (polynomial φ i) (X k.succ))) := by
  rw [sectionMap_base]
  exact (transition φ i (i.succAbove k) W hi hj).isUnit

include hj in
private theorem overlap_comp_unit :
    IsUnit (((sectionMap φ i W hi).comp (mk (polynomial φ i))).toRingHom
      (X k.succ)) := by
  change IsUnit (sectionMap φ i W hi (mk (polynomial φ i) (X k.succ)))
  exact overlap_coordinate_unit φ i k W hi hj

def overlapMap : Ambient K k →ₐ[K] Γ(threefold φ,W) where
  toRingHom := IsLocalization.Away.lift (X k.succ : Poly K)
    (g := ((sectionMap φ i W hi).comp (mk (polynomial φ i))).toRingHom)
    (overlap_comp_unit φ i k W hi hj)
  commutes' a := by
    change IsLocalization.Away.lift (X k.succ : Poly K)
      (overlap_comp_unit φ i k W hi hj) (algebraMap K (Ambient K k) a) = _
    rw [IsScalarTower.algebraMap_apply K (Poly K) (Ambient K k)]
    exact (IsLocalization.Away.lift_eq (X k.succ : Poly K)
      (overlap_comp_unit φ i k W hi hj) (algebraMap K (Poly K) a)).trans
      (((sectionMap φ i W hi).comp (mk (polynomial φ i))).commutes a)

theorem overlapMap_polynomial (p : Poly K) :
    overlapMap φ i k W hi hj (algebraMap (Poly K) (Ambient K k) p) =
      sectionMap φ i W hi (mk (polynomial φ i) p) :=
  IsLocalization.Away.lift_eq (X k.succ : Poly K)
    (overlap_comp_unit φ i k W hi hj) p

theorem overlapMap_coordinate (a : Option (Fin 3)) :
    overlapMap φ i k W hi hj (overlapCoordinates k a) = coordinateValues φ i W hi a :=
  overlapMap_polynomial φ i k W hi hj _

theorem overlapMap_inverse :
    overlapMap φ i k W hi hj (overlapInverse k) = ratio φ (i.succAbove k) i W hj := by
  apply (overlap_coordinate_unit φ i k W hi hj).mul_left_cancel
  have he := congrArg (overlapMap φ i k W hi hj)
    (CycleQ2HodgeNormalCoordinateChange.overlapInverse_mul (K := K) k)
  rw [map_mul,overlapMap_coordinate,map_one] at he
  change overlapMap φ i k W hi hj (overlapInverse k) *
    sectionMap φ i W hi (mk (polynomial φ i) (X k.succ)) = 1 at he
  rw [sectionMap_base]
  rw [sectionMap_base] at he
  rw [mul_comm,he,ratio_comp,ratio_self]

private theorem overlap_evaluation (p : Poly K) :
    overlapMap φ i k W hi hj (aeval (overlapCoordinates k ∘ finSuccEquiv 3) p) =
      sectionMap φ i W hi (mk (polynomial φ i) p) := by
  have he : aeval (overlapCoordinates (K := K) k ∘ finSuccEquiv 3) =
      IsScalarTower.toAlgHom K (Poly K) (Ambient K k) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [aeval_X,Function.comp_apply,overlapCoordinates,Equiv.symm_apply_apply] <;> rfl
  rw [he]
  exact overlapMap_polynomial φ i k W hi hj p

/-- The actual affine residue volumes on every common subopen obey the
same projective orientation identity. The comparison ring map is the
original scheme chart-section map, proved on the homogeneous fractions. -/
theorem volume_overlap
    (hgi : Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (hgj : Ideal.span (Set.range (gradientEntry (polynomial φ (i.succAbove k)))) = ⊤) :
    (-1 : Γ(threefold φ,W))^(i.succAbove k).val •
      exteriorPullback (sectionMap φ (i.succAbove k) W hj) 3
        (volume (polynomial φ (i.succAbove k)) hgj) =
    (-1 : Γ(threefold φ,W))^i.val • exteriorPullback (sectionMap φ i W hi) 3
      (volume (polynomial φ i) hgi) := by
  letI : Algebra (Ambient K k) Γ(threefold φ,W) := (overlapMap φ i k W hi hj).toRingHom.toAlgebra
  letI : IsScalarTower K (Ambient K k) Γ(threefold φ,W) :=
    IsScalarTower.of_algHom (overlapMap φ i k W hi hj)
  have hf : algebraMap (Ambient K k) Γ(threefold φ,W)
      (aeval (overlapCoordinates k ∘ finSuccEquiv 3) (polynomial φ i)) = 0 := by
    change overlapMap φ i k W hi hj
      (aeval (overlapCoordinates k ∘ finSuccEquiv 3) (polynomial φ i)) = 0
    rw [overlap_evaluation,mk_equation,map_zero]
  let x := overlapCoordinates (K := K) k
  let y := changedCoordinate i (i.succAbove k) x (overlapInverse k)
  have htarget : algebraMap (Ambient K k) Γ(threefold φ,W)
      (aeval (y ∘ finSuccEquiv 3) (polynomial φ (i.succAbove k))) = 0 :=
    CycleQ2HodgeNormalCoordinateChange.targetEquation_zero φ i (i.succAbove k) x
      (overlapInverse k) (by
        simpa only [linearValues,Fin.insertNth_apply_succAbove] using
          CycleQ2HodgeNormalCoordinateChange.overlapInverse_mul (K := K) k) hf
  have hs : CycleQ2HodgeNormalCoordinateChange.chartMap (polynomial φ i) x hf =
      sectionMap φ i W hi := by
    ext a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact overlap_evaluation φ i k W hi hj p
  have he : (IsScalarTower.toAlgHom K (Ambient K k) Γ(threefold φ,W)).comp
      (aeval (y ∘ finSuccEquiv 3)) =
        (sectionMap φ (i.succAbove k) W hj).comp (mk (polynomial φ (i.succAbove k))) := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [AlgHom.comp_apply,aeval_X,AlgHom.comp_apply]
    have hc := congrFun (coordinateValues_change φ i (i.succAbove k) W hi hj) (finSuccEquiv 3 l)
    have hv : coordinateValues φ (i.succAbove k) W hj (finSuccEquiv 3 l) =
        sectionMap φ (i.succAbove k) W hj (mk (polynomial φ (i.succAbove k)) (X l)) := by
      simp only [coordinateValues,Equiv.symm_apply_apply]
    rw [← hv,hc]
    cases l using Fin.cases with
    | zero =>
      change overlapMap φ i k W hi hj (x none * overlapInverse k^2) = _
      rw [map_mul,map_pow,overlapMap_coordinate,overlapMap_inverse]
      simp only [finSuccEquiv_zero,changedCoordinate]
    | succ l =>
      change overlapMap φ i k W hi hj
        (linearValues i x ((i.succAbove k).succAbove l) * overlapInverse k) = _
      rw [map_mul,overlapMap_inverse]
      congr 1
      refine Fin.succAboveCases i ?_ (fun a => ?_) ((i.succAbove k).succAbove l)
      · simp [linearValues]
      · simp only [linearValues,Fin.insertNth_apply_succAbove]
        exact overlapMap_coordinate φ i k W hi hj (some a)
  have ht : CycleQ2HodgeNormalCoordinateChange.chartMap
      (polynomial φ (i.succAbove k)) y htarget = sectionMap φ (i.succAbove k) W hj := by
    ext a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun he p
  have hv := CycleQ2HodgeNormalCoordinateChange.volume_overlap φ i k Γ(threefold φ,W) hgi hgj hf
  rw [hs,ht] at hv
  exact hv

end CycleQ2HodgeCanonicalChartVolumes
end

end
