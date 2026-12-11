import Proposal.QcrCartierNonexactComplete
import Proposal.QcrSeedTraceTheorem

/-!
# QcrCartierTraceEq

Consolidated module combining: `QcrCartierTraceEq`, `QcrCartierTraceEqFinal`, `QcrCartierTraceEqClose`.
-/

set_option autoImplicit false

section

/-!
# Base change comparisons for the geometric trace

The geometric trace can be computed from any two-open lift of the original
Griffiths cocycle. Thus a lift constructed over an integral base can be used
directly after specialization, independently of the chosen closed lift.

The unconditional comparison still requires the common integral overlap and
its trace coordinate. The final theorem below states those remaining inputs
explicitly and handles coefficient uniqueness and uniform prime avoidance.
-/

noncomputable section

namespace QcrCartierTraceEq

open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory TopologicalSpace
open QcrCartierTheorem QcrCartierSealed QcrCartierFinal QcrCartierCurveModP
open QcrCartierNonexact QcrCartierNonexactFinal QcrCartierNonexactSealed
open QcrTraceFormInstance QcrTraceForm QcrPfaffianSeed
open QcrCurveIncidence
open scoped TensorProduct

section SemilinearCechTrace

variable {K K' : Type} [CommRing K] [CommRing K']
variable {X X' : Scheme.{0}} [X'.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)}
variable {sX' : X' ⟶ Spec (CommRingCat.of K')} {g : X' ⟶ X}
variable (ψ : K →+* K') (hg : g ≫ sX = sX' ≫ Spec.map (CommRingCat.ofHom ψ))
variable {U₀ Uinf : X.Opens} {U₀' Uinf' : X'.Opens}
variable (hU₀' : IsAffineOpen U₀') (hUinf' : IsAffineOpen Uinf')
variable (V' : FinAffineCover X') {W : Fin V'.m → X.Opens}
variable (h₀ : U₀' ≤ g ⁻¹ᵁ U₀) (hinf : Uinf' ≤ g ⁻¹ᵁ Uinf)
variable (hVW : ∀ i, V'.open_ i ≤ g ⁻¹ᵁ W i)

/-- A specialized lift computes the target trace as soon as its cocycle is
identified. No compatibility of the chosen affine splittings is required. -/
theorem mapH_specialization_of_lift {r : ℕ} {c : cechObj sX W r 1}
    (L : TwoOpenLift sX U₀ Uinf W r c)
    (c' : cechObj sX' V'.open_ r 1)
    (hc' : cechDiff sX' V'.open_ r 1 c' = 0)
    (hbc : cechBaseChange ψ hg hVW r 1 c = c')
    {T' : Type} [AddCommGroup T'] [Module K' T']
    (R' : TwoOpenResidue sX' U₀' Uinf' r T') :
    R'.mapH hU₀' hUinf' V'
        ((cechFormComplex sX' V' r).mkH 1 c' hc') =
      R'.residue (deRhamSecBaseChange ψ hg (inf_le_inf h₀ hinf) r L.θ₀inf) := by
  subst c'
  exact R'.mapH_mkH hU₀' hUinf' V' _ hc'
    (twoOpenLiftBaseChange ψ hg h₀ hinf hVW L)

end SemilinearCechTrace

section LaurentResidue

variable {R K L : Type} [CommRing R] [CommRing K] [Field L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))
variable (f : R →+* L) (h : Polynomial R)
variable (h0 : IsUnit (h.coeff h.natTrailingDegree))
variable (g : Localization.Away (Polynomial.X * h) →+* RatFunc L)
variable (hg : ∀ P : Polynomial R, g (algebraMap (Polynomial R) _ P) =
  algebraMap (Polynomial L) (RatFunc L) (Polynomial.map f P))

include hg in
/-- Specializing an integral top coordinate commutes with taking its residue,
including the orientation fixed by `projectionResidue`. -/
theorem projectionResidue_eq_specialized_coefficient
    (x : Localization.Away (Polynomial.X * h))
    (ω : deRhamModule K (RatFunc L) 3)
    (hω : projectionRatFuncTopCoord K L b ω = g x) :
    projectionResidue K L b ω =
      f ((localizedPolyToLaurent h h0 x).coeff (-1)) •
        (b.exteriorPower 2) pfaffianTopIdx := by
  change (projectionRatFuncToLaurent L (projectionRatFuncTopCoord K L b ω)).coeff (-1) •
    (b.exteriorPower 2) pfaffianTopIdx = _
  rw [hω, ← map_localizedPolyToLaurent_coeff f h h0 g hg]

end LaurentResidue

section FiniteTraceResidue

variable {K K' R L A A' : Type}
variable [CommRing K] [CommRing K'] [CommRing R] [Field L]
variable [CommRing A] [CommRing A'] [Algebra K R] [Algebra K' L]
variable (h : Polynomial R)

variable [Algebra K A] [Algebra (Localization.Away (Polynomial.X * h)) A]
variable [IsScalarTower K (Localization.Away (Polynomial.X * h)) A]
variable [Algebra K' A'] [Algebra (RatFunc L) A'] [IsScalarTower K' (RatFunc L) A']
variable [Algebra.FormallyEtale (Localization.Away (Polynomial.X * h)) A]
variable [Module.Free (Localization.Away (Polynomial.X * h)) A]
variable [Module.Finite (Localization.Away (Polynomial.X * h)) A]
variable [Algebra.FormallyEtale (RatFunc L) A']
variable [Module.Free (RatFunc L) A'] [Module.Finite (RatFunc L) A']
variable (ψK : K →+* K') (f : R →+* L)
variable (ψS : Localization.Away (Polynomial.X * h) →+* RatFunc L) (ψA : A →+* A')
variable (hKS : ∀ k, ψS (algebraMap K (Localization.Away (Polynomial.X * h)) k) =
  algebraMap K' (RatFunc L) (ψK k))
variable (hKA : ∀ k, ψA (algebraMap K A k) = algebraMap K' A' (ψK k))
variable (hSA : ∀ s, ψA (algebraMap (Localization.Away (Polynomial.X * h)) A s) =
  algebraMap (RatFunc L) A' (ψS s))
variable (e : letI := ψS.toAlgebra
  RatFunc L ⊗[Localization.Away (Polynomial.X * h)] A ≃ₐ[RatFunc L] A')
variable (he : letI := ψS.toAlgebra
  ∀ a, e ((1 : RatFunc L) ⊗ₜ[Localization.Away (Polynomial.X * h)] a) = ψA a)
variable (hpoly : ∀ P : Polynomial R,
  ψS (algebraMap (Polynomial R) (Localization.Away (Polynomial.X * h)) P) =
  algebraMap (Polynomial L) (RatFunc L) (Polynomial.map f P))

include hSA he hpoly in
/-- Differential trace and Laurent specialization combined. The integral trace
is expressed in a top form whose specialized coordinate is one. -/
theorem finiteAlgebraDiffTrace_specialization_residue
    (b : Module.Basis (Fin 2) L (KaehlerDifferential K' L))
    (h0 : IsUnit (h.coeff h.natTrailingDegree))
    (ω : deRhamModule K A 3)
    (Ω : deRhamModule K (Localization.Away (Polynomial.X * h)) 3)
    (x : Localization.Away (Polynomial.X * h))
    (htr : finiteAlgebraDiffTrace K (Localization.Away (Polynomial.X * h)) A 3 ω = x • Ω)
    (htop : projectionRatFuncTopCoord K' L b
      (QcrCartierLift.deRhamBaseChange ψK ψS hKS 3 Ω) = 1) :
    projectionResidue K' L b
        (finiteAlgebraDiffTrace K' (RatFunc L) A' 3
          (QcrCartierLift.deRhamBaseChange ψK ψA hKA 3 ω)) =
      f ((localizedPolyToLaurent h h0 x).coeff (-1)) •
        (b.exteriorPower 2) pfaffianTopIdx := by
  apply projectionResidue_eq_specialized_coefficient b f h h0 ψS hpoly x
  rw [finiteAlgebraDiffTrace_semilinear_baseChange ψK ψS ψA hKS hKA hSA e he,
    htr, QcrCartierLift.deRhamBaseChange_smul, map_smul, htop, smul_eq_mul, mul_one]

end FiniteTraceResidue

section GeometricTrace

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
variable (h6 : (6 : ZMod p) ≠ 0) (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)

/-- Any two-open lift of the original cocycle computes the geometric trace. -/
theorem geometricTraceModP_eq_residue_of_lift (a : Fin 33)
    (L : TwoOpenLift (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0)
      (Family.chartOpen (parametersModP p) 1)
      (curveJacobianCoverModP p h6).open_ 3 (pullbackGammaModP p h6 a)) :
    geometricTraceModP p h6 hres a = overlapResidueModP p L.θ₀inf := by
  exact (ordinaryTwoOpenResidueModP p hres).mapH_mkH
    (Family.chartOpen_isAffine (parametersModP p) 0)
    (Family.chartOpen_isAffine (parametersModP p) 1)
    (curveJacobianCoverModP p h6) (pullbackGammaModP p h6 a)
    (pullbackGammaModP_closed p h6 a) L

/-- A lift over any integral base can be evaluated on the reduced curve
without identifying its affine splittings with the frozen choices. -/
theorem geometricTraceModP_eq_specialized_residue
    {K : Type} [CommRing K] {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {g : Family.curveScheme (parametersModP p) ⟶ X}
    (ψ : K →+* GenericFieldModP p)
    (hg : g ≫ sX = curveToKModP p ≫ Spec.map (CommRingCat.ofHom ψ))
    {U₀ Uinf : X.Opens} {W : Fin 60 → X.Opens}
    (h₀ : Family.chartOpen (parametersModP p) 0 ≤ g ⁻¹ᵁ U₀)
    (hinf : Family.chartOpen (parametersModP p) 1 ≤ g ⁻¹ᵁ Uinf)
    (hVW : ∀ i, (curveJacobianCoverModP p h6).open_ i ≤ g ⁻¹ᵁ W i)
    {c : cechObj sX W 3 1} (L : TwoOpenLift sX U₀ Uinf W 3 c)
    (a : Fin 33) (hbc : cechBaseChange ψ hg hVW 3 1 c = pullbackGammaModP p h6 a) :
    geometricTraceModP p h6 hres a =
      overlapResidueModP p
        (deRhamSecBaseChange ψ hg (inf_le_inf h₀ hinf) 3 L.θ₀inf) := by
  exact mapH_specialization_of_lift ψ hg
    (Family.chartOpen_isAffine (parametersModP p) 0)
    (Family.chartOpen_isAffine (parametersModP p) 1)
    (curveJacobianCoverModP p h6) h₀ hinf hVW L
    (pullbackGammaModP p h6 a) (pullbackGammaModP_closed p h6 a) hbc
    (ordinaryTwoOpenResidueModP p hres)

end GeometricTrace

/-- Once an integral overlap residue is identified on both fibers, coefficient
uniqueness and one denominator-avoidance integer give the uniform comparison. -/
theorem exists_geometricTraceModP_eq_traceFormModP_of_integral_comparison
    (M : ConcreteSpreadModel) (D : MvPolynomial (Fin 42) ℤ) (hD : D ≠ 0)
    (c : Fin 33 → SpreadTraceRing (M.Δ * D))
    (hc : ∀ a, spreadTraceToField (M.Δ * D) (mul_ne_zero M.Δ_ne_zero hD) (c a) =
      concreteTraceCoeff a)
    (hgeom : ∀ (p : ℕ) [Fact p.Prime]
      [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
      [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
      (h6 : (6 : ZMod p) ≠ 0) (_hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
      (_hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
      (hΔDp : MvPolynomial.map (Int.castRingHom (ZMod p)) (M.Δ * D) ≠ 0),
      ∀ a : Fin 33,
        ∃ L : TwoOpenLift (curveToKModP p)
          (Family.chartOpen (parametersModP p) 0)
          (Family.chartOpen (parametersModP p) 1)
          (curveJacobianCoverModP p h6).open_ 3 (pullbackGammaModP p h6 a),
          overlapResidueModP p L.θ₀inf =
            spreadTraceToModP (M.Δ * D) p Fact.out hΔDp (c a) •
              pfaffianTopFormModP p) :
    ∃ N₁ : ℤ, N₁ ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime]
        [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
        [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
        (h6 : (6 : ZMod p) ≠ 0) (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
        (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0),
        ¬ (p : ℤ) ∣ N₁ → ∀ a : Fin 33,
          geometricTraceModP p h6 hres a = M.traceFormModP p hΔp a := by
  obtain ⟨N₁, hN₁, hgood⟩ := exists_avoidance_int D hD
  refine ⟨N₁, hN₁, fun p _ _ _ h6 hres hΔp hp a ↦ ?_⟩
  have hΔDp : MvPolynomial.map (Int.castRingHom (ZMod p)) (M.Δ * D) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hΔp (hgood p hp)
  obtain ⟨L, hL⟩ := hgeom p h6 hres hΔp hΔDp a
  exact (geometricTraceModP_eq_residue_of_lift p h6 hres a L).trans
    (hL.trans (traceFormModP_eq_of_integral_comparison M D hD c hc p hΔp hΔDp a))

end QcrCartierTraceEq

end

end

section

/-!
# Integral two-open representatives for the trace comparison

This module constructs common integral lifts and specializes their cocycles to
the reduced curve. Identifying their integral Laurent residue coefficients with
the concrete generic trace coefficients remains to be proved.
-/

noncomputable section

namespace QcrCartierTraceEqFinal

open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory TopologicalSpace
open QcrCartierTheorem QcrCartierSealed QcrCartierFinal QcrCartierCurveModP
open QcrCartierNonexact QcrCartierNonexactFinal QcrCartierNonexactSealed
open QcrTraceFormInstance QcrTraceForm QcrPfaffianSeed QcrPfaffianFamily
open QcrCurveIncidence QcrEtaleCharts QcrSeedTraceComplete
open QcrSymbols QcrMonomials QcrHodgeFrame
open scoped TensorProduct BigOperators

section IntegralLift

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
variable (t : Fin 42 → R) (F : MvPolynomial (Fin 6) K)
variable (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
variable (hcurve : MvPolynomial.map (algebraMap K R) F ∈ incidenceIdeal t)

/-- Affine descent constructs the representative before either specialization. -/
def integralTwoOpenLift (P : MvPolynomial (Fin 6) K) (hP : P.IsHomogeneous 6) :
    TwoOpenLift (curveStructure (K := K) t)
      (Family.chartOpen t 0) (Family.chartOpen t 1)
      (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).open_ 3
      (QcrCartierTheorem.pullbackGammaOf t F hF hs hcurve P) :=
  Classical.choice (exists_twoOpen_overlap_form (curveStructure (K := K) t)
    (Family.chartOpen_isAffine t 0) (Family.chartOpen_isAffine t 1)
    (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).open_
    (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).isAffine
    (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).covers 3
    (QcrCartierTheorem.pullbackGammaOf t F hF hs hcurve P)
    (QcrCartierTheorem.pullbackGammaOf_closed t F hF hs hcurve P hP))

end IntegralLift

section IntegralTopCoordinate

variable {K₀ K R S : Type} [CommRing K₀] [CommRing K] [CommRing R] [CommRing S]
variable [Algebra K₀ K] [Algebra K₀ R] [Algebra K R] [IsScalarTower K₀ K R]
variable [Algebra K₀ S] [Algebra K S] [Algebra R S]
variable [IsScalarTower K₀ K S] [IsScalarTower K₀ R S] [IsScalarTower K R S]
variable (b : Module.Basis (Set.powersetCard (Fin 3) 3) S (deRhamModule K₀ S 3))

/-- Changing the differential base preserves the single top-form generator. -/
theorem exists_top_coordinate (ω : deRhamModule K S 3) :
    ∃ x : S, ω = x •
      QcrSeedTraceSealed.differentialBaseProjection (R := K₀) (S := K) S 3
        (b polyTopIdx) := by
  obtain ⟨η, rfl⟩ := exteriorPower.map_surjective (n := 3)
    (KaehlerDifferential.map_surjective K₀ K S) ω
  refine ⟨b.repr η polyTopIdx, ?_⟩
  have hη := congrArg (exteriorPower.map 3 (KaehlerDifferential.map K₀ K S S))
    (b.sum_repr η)
  rw [Finset.sum_eq_single polyTopIdx] at hη
  · exact hη.symm.trans (map_smul _ _ _)
  · intro i _ hi
    exact (hi (polyTopIdx_eq i)).elim
  · simp

end IntegralTopCoordinate

section CommonUnits

/-- A finite list of nonzero rational coefficients becomes a list of units on
one principal refinement of the prescribed trace model. -/
theorem exists_common_spread_units {ι : Type} [Finite ι]
    (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0)
    (f : ι → RationalPfaffianField) (hf : ∀ i, f i ≠ 0) :
    ∃ (D : MvPolynomial (Fin 42) ℤ) (hD : D ≠ 0)
      (g : ι → SpreadTraceRing (Δ * D)),
      ∀ i, spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD) (g i) = f i ∧
        IsUnit (g i) := by
  obtain ⟨D, hD, g, hg⟩ := exists_common_rational_spread Δ hΔ
    (fun i : ι × Bool ↦ if i.2 then (f i.1)⁻¹ else f i.1)
  refine ⟨D, hD, fun i ↦ g (i, false), fun i ↦ ⟨by simpa using hg (i, false), ?_⟩⟩
  exact isUnit_iff_exists_inv.mpr ⟨g (i, true),
    spreadTraceToRationalField_injective (Δ * D) (mul_ne_zero hΔ hD)
      (by simp only [map_mul, hg, Bool.false_eq_true, ↓reduceIte, map_one,
        mul_inv_cancel₀ (hf i)])⟩

end CommonUnits

section SpreadDifferentials

variable (Δ : MvPolynomial (Fin 42) ℤ)

def spreadBaseHom : SpreadU ℤ →+* SpreadTraceRing Δ :=
  IsLocalization.Away.lift (jacDet40 ℤ)
    (g := algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ))
    (IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * Δ) (dvd_mul_right _ _))

instance spreadBaseAlgebra : Algebra (SpreadU ℤ) (SpreadTraceRing Δ) :=
  (spreadBaseHom Δ).toAlgebra

instance spreadBaseTower :
    IsScalarTower (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ) :=
  IsScalarTower.of_algebraMap_eq fun P ↦
    (IsLocalization.Away.lift_eq (jacDet40 ℤ)
      (IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * Δ) (dvd_mul_right _ _)) P).symm

instance spreadCoefficientAlgebra :
    Algebra (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ) :=
  ((algebraMap (SpreadU ℤ) (SpreadTraceRing Δ)).comp
    (algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ))).toAlgebra

instance spreadCoefficientTower :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance spreadBaseFormallyEtale : Algebra.FormallyEtale (SpreadU ℤ) (SpreadTraceRing Δ) := by
  let : Algebra.FormallyEtale (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) :=
    Algebra.FormallyEtale.of_isLocalization (.powers (jacDet40 ℤ))
  let : Algebra.FormallyEtale (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ) :=
    Algebra.FormallyEtale.of_isLocalization (.powers (jacDet40 ℤ * Δ))
  exact Algebra.FormallyEtale.of_restrictScalars (R := MvPolynomial (Fin 42) ℤ)

/-- The two horizontal directions persist over each integral refinement. -/
def integralParameterBasis : Module.Basis (Fin 2) (SpreadTraceRing Δ)
    (KaehlerDifferential (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ)) :=
  ((spreadKaehlerBasis ℤ).baseChange (SpreadTraceRing Δ)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ))

theorem integralParameterBasis_apply (j : Fin 2) :
    integralParameterBasis Δ j =
      KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ)
        (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ)
          (MvPolynomial.X (Fin.natAdd 40 j))) := by
  simp only [integralParameterBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    spreadKaehlerBasis_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

theorem spreadCoefficient_algebraMap (P : MvPolynomial (Fin 40) ℤ) :
    algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ) P =
      algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ) (PhiAlgHom ℤ P) := by
  change spreadBaseHom Δ
    (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (PhiAlgHom ℤ P)) = _
  exact IsLocalization.Away.lift_eq (jacDet40 ℤ) _ _

end SpreadDifferentials

section IntegralSmoothDenominator

theorem integerPhiAlgHom_natural (S : Type) [CommRing S] :
    (MvPolynomial.map (Int.castRingHom S)).comp (PhiAlgHom ℤ).toRingHom =
      (PhiAlgHom S).toRingHom.comp (MvPolynomial.map (Int.castRingHom S)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro i
      change MvPolynomial.map (Int.castRingHom S) (PhiAlgHom ℤ (MvPolynomial.X i)) =
        PhiAlgHom S (MvPolynomial.map (Int.castRingHom S) (MvPolynomial.X i))
      simpa only [PhiAlgHom, MvPolynomial.aeval_X, MvPolynomial.map_X] using
        QcrSeedTraceSealed.integerPhi_map S i

theorem integerPhiAlgHom_injective : Function.Injective (PhiAlgHom ℤ) := by
  intro P Q h
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply PhiAlgHom_injective ℂ
  have he := congrArg (MvPolynomial.map (Int.castRingHom ℂ)) h
  change ((MvPolynomial.map (Int.castRingHom ℂ)).comp (PhiAlgHom ℤ).toRingHom) P =
    ((MvPolynomial.map (Int.castRingHom ℂ)).comp (PhiAlgHom ℤ).toRingHom) Q at he
  rw [integerPhiAlgHom_natural ℂ] at he
  exact he

def smoothDenominator : MvPolynomial (Fin 42) ℤ :=
  PhiAlgHom ℤ (universalSmoothFrameFactor ℤ)

theorem smoothDenominator_ne_zero : smoothDenominator ≠ 0 := by
  have hs : universalSmoothFrameFactor ℤ ≠ 0 := by
    intro hz
    have he := congrArg (MvPolynomial.eval (fermatPoint ℤ)) hz
    rw [universalSmoothFrameFactor_fermat, map_zero] at he
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) he
  exact fun hz ↦ hs (integerPhiAlgHom_injective (hz.trans (map_zero _).symm))

end IntegralSmoothDenominator

section CommonIntegralCurve

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)

def curveDenominator : MvPolynomial (Fin 42) ℤ :=
  smoothDenominator * (MvPolynomial.X 0 * (projectionDiscriminantZ * E))

theorem curveDenominator_ne_zero (hE : E ≠ 0) : curveDenominator E ≠ 0 :=
  mul_ne_zero smoothDenominator_ne_zero
    (mul_ne_zero (MvPolynomial.X_ne_zero 0) (mul_ne_zero projectionDiscriminantZ_ne_zero hE))

abbrev CommonTraceRing := SpreadTraceRing (M.Δ * curveDenominator E)

def integralParameters : Fin 42 → CommonTraceRing M E :=
  fun j ↦ algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M E) (MvPolynomial.X j)

theorem integralParameters_zero_isUnit : IsUnit (integralParameters M E 0) :=
  IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * (M.Δ * curveDenominator E))
    ⟨jacDet40 ℤ * M.Δ * smoothDenominator * (projectionDiscriminantZ * E), by
      dsimp [curveDenominator]
      ring⟩

theorem integralSmoothFactor_isUnit :
    IsUnit (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E)
      (universalSmoothFrameFactor ℤ)) := by
  rw [spreadCoefficient_algebraMap]
  exact IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * (M.Δ * curveDenominator E))
    ⟨jacDet40 ℤ * M.Δ * (MvPolynomial.X 0 * (projectionDiscriminantZ * E)), by
      dsimp [curveDenominator, smoothDenominator]
      ring⟩

def smoothCoefficientHom : Rloc ℤ →+* CommonTraceRing M E :=
  IsLocalization.Away.lift (universalSmoothFrameFactor ℤ) (integralSmoothFactor_isUnit M E)

local instance smoothCoefficientAlgebra : Algebra (Rloc ℤ) (CommonTraceRing M E) :=
  (smoothCoefficientHom M E).toAlgebra

local instance smoothCoefficientTower :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) (CommonTraceRing M E) :=
  IsScalarTower.of_algebraMap_eq fun P ↦
    (IsLocalization.Away.lift_eq (universalSmoothFrameFactor ℤ)
      (integralSmoothFactor_isUnit M E) P).symm

theorem integralEquation_map :
    MvPolynomial.map (algebraMap (Rloc ℤ) (CommonTraceRing M E)) (localizedF ℤ) =
      phiMap (integralParameters M E 0) (paramN (integralParameters M E))
        (paramR (integralParameters M E)) (integralParameters M E 41) := by
  have hm : (algebraMap (Rloc ℤ) (CommonTraceRing M E)).comp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ)) =
      (algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M E)).comp
        (PhiAlgHom ℤ : MvPolynomial (Fin 40) ℤ →+* MvPolynomial (Fin 42) ℤ) := by
    apply RingHom.ext
    intro P
    exact (IsScalarTower.algebraMap_apply (MvPolynomial (Fin 40) ℤ)
      (Rloc ℤ) (CommonTraceRing M E) P).symm.trans
        (spreadCoefficient_algebraMap _ P)
  rw [localizedF, MvPolynomial.map_map, hm, ← MvPolynomial.map_map, map_universalF]
  exact map_family_sextic (algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M E))
    (MvPolynomial.X : Fin 42 → MvPolynomial (Fin 42) ℤ)

theorem integralEquation_mem :
    MvPolynomial.map (algebraMap (Rloc ℤ) (CommonTraceRing M E)) (localizedF ℤ) ∈
      incidenceIdeal (integralParameters M E) := by
  rw [integralEquation_map]
  exact sextic_mem_incidenceIdeal _ (integralParameters_zero_isUnit M E)

/-- All thirty-three cocycles have representatives on this common integral base. -/
def commonIntegralLift (a : Fin 33) :
    TwoOpenLift (curveStructure (K := Rloc ℤ) (integralParameters M E))
      (Family.chartOpen (integralParameters M E) 0)
      (Family.chartOpen (integralParameters M E) 1)
      (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
        localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ 3
      (QcrCartierTheorem.pullbackGammaOf (integralParameters M E) (localizedF ℤ)
        localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
        (orbitPoly (Rloc ℤ) (B6 a))) :=
  integralTwoOpenLift (integralParameters M E) (localizedF ℤ)
    localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
    (orbitPoly (Rloc ℤ) (B6 a))
    (numeratorSector_homogeneous _ (frameNumerator_sector a))

end CommonIntegralCurve

section IntegralSpecialization

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
variable {k L : Type} [Field k] [CommRing L] [Nontrivial L] [Algebra k L]
variable (f : CommonTraceRing M E →+* L)
variable (φ : MvPolynomial (Fin 40) ℤ →+* k)
variable (hφ : ∀ P, f (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E) P) =
  algebraMap k L (φ P))

/-- The smooth coefficient localization specializes whenever the chosen common
integral base specializes. Its units need no additional prime exclusions. -/
def coefficientSpecialization : Rloc ℤ →+* k :=
  IsLocalization.Away.lift (universalSmoothFrameFactor ℤ) (g := φ)
    (isUnit_iff_ne_zero.mpr fun hz ↦
      ((integralSmoothFactor_isUnit M E).map f).ne_zero
        ((hφ _).trans (by rw [hz, map_zero])))

theorem coefficientSpecialization_algebraMap (P : MvPolynomial (Fin 40) ℤ) :
    coefficientSpecialization M E f φ hφ
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) P) = φ P :=
  IsLocalization.Away.lift_eq _ _ P

theorem coefficientSpecialization_compat (u : Rloc ℤ) :
    f (smoothCoefficientHom M E u) =
      algebraMap k L (coefficientSpecialization M E f φ hφ u) := by
  have he : f.comp (smoothCoefficientHom M E) =
      (algebraMap k L).comp (coefficientSpecialization M E f φ hφ) := by
    apply IsLocalization.ringHom_ext (.powers (universalSmoothFrameFactor ℤ))
    apply RingHom.ext
    intro P
    change f (smoothCoefficientHom M E
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) P)) = _
    rw [smoothCoefficientHom, IsLocalization.Away.lift_eq]
    exact (hφ P).trans (congrArg (algebraMap k L)
      (coefficientSpecialization_algebraMap M E f φ hφ P).symm)
  exact RingHom.congr_fun he u

end IntegralSpecialization

section ModPSpecialization

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p))
  (M.Δ * curveDenominator E) ≠ 0)

def integralCoefficientToModP : MvPolynomial (Fin 40) ℤ →+* GenericFieldModP p :=
  (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)).comp
    (MvPolynomial.map (Int.castRingHom (ZMod p)))

theorem commonTraceToModP_coefficient (P : MvPolynomial (Fin 40) ℤ) :
    spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp
        (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E) P) =
      algebraMap (GenericFieldModP p) (PfaffianFieldModP p) (integralCoefficientToModP p P) := by
  rw [spreadCoefficient_algebraMap, spreadTraceToModP, IsLocalization.Away.lift_eq]
  change algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (PhiAlgHom ℤ P)) =
    algebraMap (GenericFieldModP p) (PfaffianFieldModP p)
      (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)
        (MvPolynomial.map (Int.castRingHom (ZMod p)) P))
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 40) (ZMod p))
    (GenericFieldModP p) (PfaffianFieldModP p)]
  exact congrArg (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
    (RingHom.congr_fun (integerPhiAlgHom_natural (ZMod p)) P)

def smoothCoefficientToModP : Rloc ℤ →+* GenericFieldModP p :=
  coefficientSpecialization M E
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (integralCoefficientToModP p) (commonTraceToModP_coefficient M E p hΔp)

theorem smoothCoefficientToModP_algebraMap (P : MvPolynomial (Fin 40) ℤ) :
    smoothCoefficientToModP M E p hΔp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) P) = integralCoefficientToModP p P :=
  coefficientSpecialization_algebraMap M E _ _ _ P

theorem smoothCoefficientToModP_localizedF :
    MvPolynomial.map (smoothCoefficientToModP M E p hΔp) (localizedF ℤ) = genericFModP p := by
  have hU : MvPolynomial.map (MvPolynomial.map (Int.castRingHom (ZMod p))) (universalF ℤ) =
      universalF (ZMod p) := by
    simp only [universalF, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      orbitPoly_map]
  have he : (smoothCoefficientToModP M E p hΔp).comp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ)) = integralCoefficientToModP p :=
    RingHom.ext (smoothCoefficientToModP_algebraMap M E p hΔp)
  rw [localizedF, MvPolynomial.map_map, he]
  change MvPolynomial.map
    ((algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)).comp
      (MvPolynomial.map (Int.castRingHom (ZMod p)))) (universalF ℤ) = _
  rw [← MvPolynomial.map_map, hU]
  rfl

theorem commonTraceToModP_parameter (j : Fin 42) :
    spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp (integralParameters M E j) =
      parametersModP p j := by
  rw [integralParameters, spreadTraceToModP, IsLocalization.Away.lift_eq]
  exact congrArg (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
    (MvPolynomial.map_X (Int.castRingHom (ZMod p)) j)

local instance modPIntegralAlgebra : Algebra (Rloc ℤ) (CommonTraceRing M E) :=
  smoothCoefficientAlgebra M E

def commonCurveToIntegralModP : Family.curveScheme (parametersModP p) ⟶
    Family.curveScheme (integralParameters M E) :=
  familyCurveMapTo (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp)

theorem commonCurveToIntegralModP_structure :
    commonCurveToIntegralModP M E p hΔp ≫
        curveStructure (K := Rloc ℤ) (integralParameters M E) =
      curveToKModP p ≫ Spec.map (CommRingCat.ofHom (smoothCoefficientToModP M E p hΔp)) :=
  familyCurveMapTo_curveStructure (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp)
    (smoothCoefficientToModP M E p hΔp)
    (coefficientSpecialization_compat M E _ _ (commonTraceToModP_coefficient M E p hΔp))

theorem commonCurveToIntegralModP_chart (i : Fin 2) :
    Family.chartOpen (parametersModP p) i ≤
      (commonCurveToIntegralModP M E p hΔp) ⁻¹ᵁ Family.chartOpen (integralParameters M E) i :=
  familyCurveMapTo_chartOpen_le (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp) i

theorem commonCurveToIntegralModP_cover (h6 : (6 : ZMod p) ≠ 0) (j : Fin 60) :
    (curveJacobianCoverModP p h6).open_ j ≤
      (commonCurveToIntegralModP M E p hΔp) ⁻¹ᵁ
        (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
          localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ j := by
  change QcrCartierTheorem.curveJacobianOpen (parametersModP p) (genericFModP p)
    (curveCoverEquiv j).1 (curveCoverEquiv j).2 ≤ _
  rw [← smoothCoefficientToModP_localizedF M E p hΔp]
  exact familyCurveMapTo_jacobianOpen_le (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp)
    (smoothCoefficientToModP M E p hΔp)
    (coefficientSpecialization_compat M E _ _ (commonTraceToModP_coefficient M E p hΔp))
    (localizedF ℤ) _ _

theorem commonIntegralCocycle_baseChange (h6 : (6 : ZMod p) ≠ 0) (a : Fin 33) :
    cechBaseChange (smoothCoefficientToModP M E p hΔp)
      (commonCurveToIntegralModP_structure M E p hΔp)
      (commonCurveToIntegralModP_cover M E p hΔp h6) 3 1
      (QcrCartierTheorem.pullbackGammaOf (integralParameters M E) (localizedF ℤ)
        localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
        (orbitPoly (Rloc ℤ) (B6 a))) = pullbackGammaModP p h6 a := by
  have hgen (F' : MvPolynomial (Fin 6) (GenericFieldModP p))
      (hF' : F'.IsHomogeneous 6) (hs' : SmoothWitness F')
      (hc' : MvPolynomial.map (algebraMap (GenericFieldModP p) (PfaffianFieldModP p)) F' ∈
        incidenceIdeal (parametersModP p))
      (P' : MvPolynomial (Fin 6) (GenericFieldModP p))
      (hFF' : MvPolynomial.map (smoothCoefficientToModP M E p hΔp) (localizedF ℤ) = F')
      (hPP' : MvPolynomial.map (smoothCoefficientToModP M E p hΔp)
        (orbitPoly (Rloc ℤ) (B6 a)) = P')
      (hVW : ∀ j : Fin 60,
        (QcrCartierTheorem.curveJacobianCover (parametersModP p) F' hF' hs' hc').open_ j ≤
          (commonCurveToIntegralModP M E p hΔp) ⁻¹ᵁ
            (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
              localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ j) :
      cechBaseChange (smoothCoefficientToModP M E p hΔp)
        (commonCurveToIntegralModP_structure M E p hΔp) hVW 3 1
        (QcrCartierTheorem.pullbackGammaOf (integralParameters M E) (localizedF ℤ)
          localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
          (orbitPoly (Rloc ℤ) (B6 a))) =
        QcrCartierTheorem.pullbackGammaOf (parametersModP p) F' hF' hs' hc' P' := by
    subst F'
    subst P'
    exact cechBaseChange_pullbackGammaOf (integralParameters M E)
      (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
      (parametersModP p) (commonTraceToModP_parameter M E p hΔp)
      (smoothCoefficientToModP M E p hΔp)
      (coefficientSpecialization_compat M E _ _ (commonTraceToModP_coefficient M E p hΔp))
      (localizedF ℤ) (orbitPoly (Rloc ℤ) (B6 a)) localizedF_homogeneous localizedF_smooth
      (integralEquation_mem M E) hF' hs' hc'
  exact hgen (genericFModP p) (genericFModP_homogeneous p) (genericFModP_smooth p h6)
    (genericFModP_mem_incidence p) (orbitPoly (GenericFieldModP p) (B6 a))
    (smoothCoefficientToModP_localizedF M E p hΔp) (by rw [orbitPoly_map])
    (commonCurveToIntegralModP_cover M E p hΔp h6)

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

/-- The concrete common integral lift computes the actual geometric trace after
reduction, without any comparison of the choices of affine primitives. -/
theorem geometricTraceModP_eq_commonIntegral_residue
    (h6 : (6 : ZMod p) ≠ 0) (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) (a : Fin 33) :
    geometricTraceModP p h6 hres a =
      overlapResidueModP p
        (deRhamSecBaseChange (smoothCoefficientToModP M E p hΔp)
          (commonCurveToIntegralModP_structure M E p hΔp)
          (inf_le_inf (commonCurveToIntegralModP_chart M E p hΔp 0)
            (commonCurveToIntegralModP_chart M E p hΔp 1)) 3
          (commonIntegralLift M E a).θ₀inf) :=
  QcrCartierTraceEq.geometricTraceModP_eq_specialized_residue p h6 hres
    (smoothCoefficientToModP M E p hΔp) (commonCurveToIntegralModP_structure M E p hΔp)
    (commonCurveToIntegralModP_chart M E p hΔp 0)
    (commonCurveToIntegralModP_chart M E p hΔp 1)
    (commonCurveToIntegralModP_cover M E p hΔp h6) (commonIntegralLift M E a) a
    (commonIntegralCocycle_baseChange M E p hΔp h6 a)

end ModPSpecialization

section LocalizedProjection

variable {R : Type} [CommRing R] (t : Fin 42 → R) (h : Polynomial R)

abbrev ProjectionLine := Localization.Away (Polynomial.X * h)
abbrev ProjectionAlgebra := ProjectionLine h ⊗[Polynomial R] Family.AffineRing t 0

local instance projectionAlgebraCommRing : CommRing (ProjectionAlgebra t h) :=
  Algebra.TensorProduct.instCommRing

local instance overlapCommRing : CommRing (Family.OverlapRing t 0) :=
  inferInstanceAs (CommRing (Localization.Away (Family.coordinate t 0)))

def projectionAffineHom : Family.AffineRing t 0 →ₐ[R] ProjectionAlgebra t h :=
  (Algebra.TensorProduct.includeRight : Family.AffineRing t 0 →ₐ[Polynomial R]
    ProjectionAlgebra t h).restrictScalars R

theorem projectionAffineHom_coordinate_isUnit :
    IsUnit (projectionAffineHom t h (Family.coordinate t 0)) := by
  have hc : Family.coordinate t 0 =
      algebraMap (Polynomial R) (Family.AffineRing t 0) Polynomial.X :=
    (Polynomial.aeval_X _).symm
  rw [hc]
  change IsUnit ((Algebra.TensorProduct.includeRight :
    Family.AffineRing t 0 →ₐ[Polynomial R] ProjectionAlgebra t h)
    (algebraMap (Polynomial R) (Family.AffineRing t 0) Polynomial.X))
  rw [AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply (Polynomial R) (ProjectionLine h) (ProjectionAlgebra t h)]
  have hu : IsUnit (algebraMap (Polynomial R) (ProjectionLine h) Polynomial.X) :=
    IsLocalization.Away.isUnit_of_dvd (Polynomial.X * h) (dvd_mul_right _ _)
  exact hu.map (algebraMap (ProjectionLine h) (ProjectionAlgebra t h))

/-- The integral overlap enters the same localized projection algebra on all fibers. -/
def projectionOverlapHom : Family.OverlapRing t 0 →+* ProjectionAlgebra t h :=
  IsLocalization.Away.lift (S := Family.OverlapRing t 0) (Family.coordinate t 0)
    (g := (projectionAffineHom t h).toRingHom)
    (projectionAffineHom_coordinate_isUnit t h)

theorem projectionOverlapHom_localize (a : Family.AffineRing t 0) :
    projectionOverlapHom t h (Family.localize t 0 a) = projectionAffineHom t h a :=
  IsLocalization.Away.lift_eq (Family.coordinate t 0)
    (g := (projectionAffineHom t h).toRingHom)
    (S := Family.OverlapRing t 0)
    (projectionAffineHom_coordinate_isUnit t h) a

def projectionOverlapAlgHom : Family.OverlapRing t 0 →ₐ[R] ProjectionAlgebra t h where
  __ := projectionOverlapHom t h
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R (Family.AffineRing t 0) (Family.OverlapRing t 0)]
    exact (projectionOverlapHom_localize t h _).trans ((projectionAffineHom t h).commutes r)

local instance projectionLineFormallyEtale :
    Algebra.FormallyEtale (Polynomial R) (ProjectionLine h) :=
  Algebra.FormallyEtale.of_isLocalization (.powers (Polynomial.X * h))

variable {K : Type} [CommRing K] [Algebra K R]

/-- The projection line has an integral top coordinate on the localized chart. -/
def projectionTopBasis (b : Module.Basis (Fin 2) R (KaehlerDifferential K R)) :
    Module.Basis (Set.powersetCard (Fin 3) 3) (ProjectionLine h)
      (deRhamModule K (ProjectionLine h) 3) :=
  (((projectionKaehlerBasis K R b).exteriorPower 3).baseChange (ProjectionLine h)).map
    (deRhamModuleBaseChange K (Polynomial R) (ProjectionLine h) 3)

theorem projectionTopBasis_top (b : Module.Basis (Fin 2) R (KaehlerDifferential K R)) :
    projectionTopBasis h b polyTopIdx =
      deRhamMap (IsScalarTower.toAlgHom K (Polynomial R) (ProjectionLine h)) 3
        ((projectionKaehlerBasis K R b).exteriorPower 3 polyTopIdx) := by
  simp only [projectionTopBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    deRhamModuleBaseChange_tmul, one_smul]

end LocalizedProjection

end QcrCartierTraceEqFinal

end

end

section

/-!
# Integral localization for the uniform trace comparison
-/

noncomputable section

namespace QcrCartierTraceEqClose

open HodgeComputer.CechDeRham QcrCartierCurveModP QcrCartierTraceEqFinal
open AlgebraicGeometry CategoryTheory
open QcrCartierFinal QcrCartierNonexactFinal QcrEtaleCharts
open QcrCartierNonexact QcrCartierNonexactSealed QcrSeedTraceComplete
open QcrTraceFormInstance QcrTraceForm QcrPfaffianSeed QcrCurveIncidence QcrPfaffianFamily
open QcrSymbols QcrMonomials
open QcrHodgeFrame
open scoped TensorProduct AlgebraMonoidAlgebra BigOperators

-- Reuse the concrete field structures during typeclass search.
local instance : Field GenericField := inferInstance
local instance : Field PfaffianField := inferInstance
local instance : CommRing GenericField := inferInstance
local instance : CommRing PfaffianField := inferInstance
local instance : IsDomain PfaffianField := inferInstance
local instance : CommRing curveFiberAlgebra := inferInstance
local instance : CommRing curveOverlapRing := inferInstance

local instance (p : ℕ) [Fact p.Prime] : Field (GenericFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Field (PfaffianFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] : CommRing (GenericFieldModP p) := inferInstance
local instance (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    CommRing (PfaffianFieldModP p) := inferInstance

attribute [local irreducible] commonIntegralLift
attribute [local irreducible] projectionKaehlerBasis projectionKaehlerGens
  projectionTopBasis integralParameterBasis

private theorem frozenCurve_separated : genericCurveScheme.IsSeparated := inferInstance

private theorem familyCurve_separated {R : Type} [CommRing R] (t : Fin 42 → R) :
    (Family.curveScheme t).IsSeparated := inferInstance

-- Keep the scheme and polynomial presentations out of unification.
set_option allowUnsafeReducibility true in
attribute [local irreducible] Family.curveScheme genericCurveScheme
  Family.chartOpen genericCurveOpen localizedF genericF orbitPoly jacDet40
  QcrEtaleCharts.PairPoint.overlapMap

local instance : genericCurveScheme.IsSeparated := frozenCurve_separated
local instance {R : Type} [CommRing R] (t : Fin 42 → R) :
    (Family.curveScheme t).IsSeparated := familyCurve_separated t

private theorem equiv_conjugate_square {A B C D X Y : Type*}
    (e : A ≃ B) (e' : C ≃ D) (g : A → C) (bc : B → D)
    (f : A → X) (f' : C → Y) (h : X → Y)
    (hbc : ∀ a, bc (e a) = e' (g a)) (hf : ∀ a, h (f a) = f' (g a)) (x : B) :
    h (f (e.symm x)) = f' (e'.symm (bc x)) := by
  obtain ⟨a, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply, hbc, e'.symm_apply_apply, hf]

private theorem deRhamBaseChange_conjugate
    {K K' R R' A A' B B' : Type}
    [CommRing K] [CommRing K'] [CommRing R] [CommRing R']
    [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra K R] [Algebra K A] [Algebra K B]
    [Algebra K' R'] [Algebra K' A'] [Algebra K' B']
    (ψ : K →+* K') (bc : B →+* B')
    (hbc : ∀ k, bc (algebraMap K B k) = algebraMap K' B' (ψ k))
    (gA : A →+* A') (hA : ∀ k, gA (algebraMap K A k) = algebraMap K' A' (ψ k))
    (e : R ≃ₐ[K] B) (e' : R' ≃ₐ[K'] B') (g : R →+* R')
    (f : R →ₐ[K] A) (f' : R' →ₐ[K'] A')
    (he : ∀ x, bc (e x) = e' (g x)) (hf : ∀ x, gA (f x) = f' (g x))
    (r : ℕ) (ω : deRhamModule K B r) :
    QcrCartierLift.deRhamBaseChange ψ gA hA r
        (deRhamMap f r (deRhamMap e.symm.toAlgHom r ω)) =
      deRhamMap (f'.comp e'.symm.toAlgHom) r
        (QcrCartierLift.deRhamBaseChange ψ bc hbc r ω) := by
  have hsq := equiv_conjugate_square e.toEquiv e'.toEquiv g bc f f' gA he hf
  have h := QcrCartierLift.deRhamBaseChange_comp_deRhamMap ψ bc hbc gA hA
    (f.comp e.symm.toAlgHom) (f'.comp e'.symm.toAlgHom) hsq r ω
  exact (congrArg (QcrCartierLift.deRhamBaseChange ψ gA hA r)
    (LinearMap.congr_fun (deRhamMap_comp f e.symm.toAlgHom r) ω)).symm.trans h

local instance {R : Type} [CommRing R] (t : Fin 42 → R) (h : Polynomial R) :
    CommRing (ProjectionAlgebra t h) :=
  Algebra.TensorProduct.instCommRing

local instance {R T : Type} [CommRing R] [CommRing T] (t : Fin 42 → R)
    (h : Polynomial R) [Algebra (ProjectionLine h) T] :
    CommRing (T ⊗[ProjectionLine h] ProjectionAlgebra t h) :=
  Algebra.TensorProduct.instCommRing (R := ProjectionLine h) (A := T)
    (B := ProjectionAlgebra t h)

local instance {R T : Type} [CommRing R] [CommRing T] (t : Fin 42 → R)
    (h : Polynomial R) [Algebra (ProjectionLine h) T] :
    Algebra T (T ⊗[ProjectionLine h] ProjectionAlgebra t h) :=
  Algebra.TensorProduct.leftAlgebra (R := ProjectionLine h) (S := T) (A := T)
    (B := ProjectionAlgebra t h)

local instance {L : Type} [Field L] (s : Fin 42 → L) :
    CommRing (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
  Algebra.TensorProduct.instCommRing (R := Polynomial L) (A := RatFunc L)
    (B := Family.AffineRing s 0)

local instance {L : Type} [Field L] (s : Fin 42 → L) :
    Algebra (RatFunc L) (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
  Algebra.TensorProduct.leftAlgebra (R := Polynomial L) (S := RatFunc L) (A := RatFunc L)
    (B := Family.AffineRing s 0)

local instance {K L : Type} [CommRing K] [Field L] [Algebra K L] (s : Fin 42 → L) :
    Algebra K (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
  Algebra.TensorProduct.leftAlgebra (R := Polynomial L) (S := K) (A := RatFunc L)
    (B := Family.AffineRing s 0)

local instance {K L : Type} [CommRing K] [Field L] [Algebra K L] (s : Fin 42 → L) :
    IsScalarTower K (RatFunc L) (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

section ProjectionLocalization

/-- The finite integral projection admits a principal finite étale model. -/
theorem exists_etale_projection_localization :
    ∃ h : Polynomial CurveSpreadRing, h ≠ 0 ∧
      Module.Free (ProjectionLine h) (ProjectionAlgebra curveSpreadParameters h) ∧
      Module.Finite (ProjectionLine h) (ProjectionAlgebra curveSpreadParameters h) ∧
      Algebra.Etale (ProjectionLine h) (ProjectionAlgebra curveSpreadParameters h) := by
  classical
  obtain ⟨f, hf, hfree, hfinite⟩ := exists_free_curve_projection_spread 0
  let B := Localization.Away f
  let A := B ⊗[Polynomial CurveSpreadRing] Family.AffineRing curveSpreadParameters 0
  let : CommRing A := Algebra.TensorProduct.instCommRing
  let b := Module.Free.chooseBasis B A
  let d := (Algebra.traceMatrix B b).det
  have hd : d ≠ 0 := curveFreeTraceMatrix_det_ne_zero f hf b
  let s := IsLocalization.Away.sec f d
  have hs : d * algebraMap (Polynomial CurveSpreadRing) B (f ^ s.2) =
      algebraMap (Polynomial CurveSpreadRing) B s.1 :=
    IsLocalization.Away.sec_spec f d
  have hn : s.1 ≠ 0 := by
    intro hz
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := B) f).pow s.2
    exact hd (hu.mul_left_eq_zero.mp (by simpa only [hz, map_zero, map_pow] using hs))
  let h := f * s.1
  let C := ProjectionLine h
  have hfC : IsUnit (algebraMap (Polynomial CurveSpreadRing) C f) :=
    IsLocalization.Away.isUnit_of_dvd (Polynomial.X * h)
      ⟨Polynomial.X * s.1, by dsimp [h]; ring⟩
  let g : B →+* C := IsLocalization.Away.lift f hfC
  let : Algebra B C := g.toAlgebra
  have : IsScalarTower (Polynomial CurveSpreadRing) B C :=
    IsScalarTower.of_algebraMap_eq fun P ↦ (IsLocalization.Away.lift_eq f hfC P).symm
  have hnC : IsUnit (algebraMap (Polynomial CurveSpreadRing) C s.1) :=
    IsLocalization.Away.isUnit_of_dvd (Polynomial.X * h)
      ⟨Polynomial.X * f, by dsimp [h]; ring⟩
  have hdC : IsUnit (algebraMap B C d) := by
    have he := congrArg g hs
    simp only [map_mul, g, IsLocalization.Away.lift_eq] at he
    exact isUnit_of_mul_isUnit_left (he ▸ hnC)
  let e := Algebra.TensorProduct.cancelBaseChange (Polynomial CurveSpreadRing) B C C
    (Family.AffineRing curveSpreadParameters 0)
  have : IsNoetherianRing C :=
    IsLocalization.isNoetherianRing (.powers (Polynomial.X * h)) C inferInstance
  let : CommRing (C ⊗[B] A) := Algebra.TensorProduct.instCommRing (R := B) (A := C) (B := A)
  let : Algebra C (C ⊗[B] A) := Algebra.TensorProduct.leftAlgebra (R := B) (S := C) (A := C) (B := A)
  have : Algebra.Etale C (C ⊗[B] A) := by
    apply etale_of_isUnit_traceMatrix (b.baseChange C)
    rw [traceMatrix_baseChange_det (R := B) (S := C) (A := A) b]
    exact hdC
  refine ⟨h, mul_ne_zero hf hn, ?_, ?_, ?_⟩
  · exact Module.Free.of_equiv e.toLinearEquiv
  · exact Module.Finite.equiv e.toLinearEquiv
  · exact Algebra.Etale.of_equiv e

end ProjectionLocalization

section ProjectionBaseChange

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable (t : Fin 42 → R) (h : Polynomial R)

def projectionLineBaseChangeHom :
    ProjectionLine h →+* ProjectionLine (Polynomial.map (algebraMap R S) h) :=
  IsLocalization.Away.lift (Polynomial.X * h)
    (g := (algebraMap (Polynomial S) _).comp
      (Polynomial.mapRingHom (algebraMap R S)))
    (by
      change IsUnit (algebraMap (Polynomial S) _
        (Polynomial.map (algebraMap R S) (Polynomial.X * h)))
      simpa only [Polynomial.map_mul, Polynomial.map_X] using
        IsLocalization.Away.algebraMap_isUnit
          (S := ProjectionLine (Polynomial.map (algebraMap R S) h))
          (Polynomial.X * Polynomial.map (algebraMap R S) h))

theorem projectionLineBaseChangeHom_algebraMap (P : Polynomial R) :
    projectionLineBaseChangeHom (S := S) h (algebraMap (Polynomial R) _ P) =
      algebraMap (Polynomial S) _ (Polynomial.map (algebraMap R S) P) :=
  IsLocalization.Away.lift_eq _ _ P

theorem projection_finite_etale_baseChange
    (s : Fin 42 → S) (hs : ∀ j, algebraMap R S (t j) = s j)
    [Module.Free (ProjectionLine h) (ProjectionAlgebra t h)]
    [Module.Finite (ProjectionLine h) (ProjectionAlgebra t h)]
    [Algebra.Etale (ProjectionLine h) (ProjectionAlgebra t h)] :
    let h' := Polynomial.map (algebraMap R S) h
    Module.Free (ProjectionLine h') (ProjectionAlgebra s h') ∧
      Module.Finite (ProjectionLine h') (ProjectionAlgebra s h') ∧
      Algebra.Etale (ProjectionLine h') (ProjectionAlgebra s h') := by
  let h' := Polynomial.map (algebraMap R S) h
  let C := ProjectionLine h
  let C' := ProjectionLine h'
  let A := ProjectionAlgebra t h
  let : Algebra C C' := (projectionLineBaseChangeHom (S := S) h).toAlgebra
  have : IsScalarTower (Polynomial R) C C' :=
    IsScalarTower.of_algebraMap_eq fun P ↦ by
      rw [IsScalarTower.algebraMap_apply (Polynomial R) (Polynomial S) C',
        polynomial_algebraMap_apply]
      exact (projectionLineBaseChangeHom_algebraMap h P).symm
  let : CommRing (C' ⊗[C] A) :=
    Algebra.TensorProduct.instCommRing (R := C) (A := C') (B := A)
  let : Algebra C' (C' ⊗[C] A) :=
    Algebra.TensorProduct.leftAlgebra (R := C) (S := C') (A := C') (B := A)
  let e := (Algebra.TensorProduct.cancelBaseChange (Polynomial R) C C' C'
    (Family.AffineRing t 0)).trans (Family.projectionBaseChangeEquivTo t 0 s hs C')
  exact ⟨Module.Free.of_equiv e.toLinearEquiv,
    Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩

end ProjectionBaseChange

section CommonProjectionBase

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)

def curveSpreadToCommon : CurveSpreadRing →+* CommonTraceRing M E :=
  IsLocalization.Away.lift (jacDet40 ℤ * projectionDiscriminantZ)
    (g := algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M E))
    (IsLocalization.Away.isUnit_of_dvd
      (jacDet40 ℤ * (M.Δ * curveDenominator E))
      ⟨M.Δ * smoothDenominator * (MvPolynomial.X 0 * E), by
        dsimp [curveDenominator]
        ring⟩)

theorem curveSpreadToCommon_algebraMap (P : MvPolynomial (Fin 42) ℤ) :
    curveSpreadToCommon M E (algebraMap _ CurveSpreadRing P) =
      algebraMap _ (CommonTraceRing M E) P :=
  IsLocalization.Away.lift_eq _ _ P

theorem curveSpreadToCommon_parameter (j : Fin 42) :
    curveSpreadToCommon M E (curveSpreadParameters j) = integralParameters M E j :=
  curveSpreadToCommon_algebraMap M E _

/-- Any specified nonzero projection coefficient is a unit on a common refinement. -/
theorem exists_common_projection_unit (r : CurveSpreadRing) (hr : r ≠ 0) :
    ∃ E : MvPolynomial (Fin 42) ℤ, E ≠ 0 ∧
      IsUnit (curveSpreadToCommon M E r) := by
  let s := IsLocalization.Away.sec (jacDet40 ℤ * projectionDiscriminantZ) r
  have hs : r * algebraMap (MvPolynomial (Fin 42) ℤ) CurveSpreadRing
      ((jacDet40 ℤ * projectionDiscriminantZ) ^ s.2) =
      algebraMap (MvPolynomial (Fin 42) ℤ) CurveSpreadRing s.1 :=
    IsLocalization.Away.sec_spec _ r
  have hn : s.1 ≠ 0 := by
    intro hz
    have hu := (IsLocalization.Away.algebraMap_isUnit
      (S := CurveSpreadRing) (jacDet40 ℤ * projectionDiscriminantZ)).pow s.2
    exact hr (hu.mul_left_eq_zero.mp (by simpa only [hz, map_zero, map_pow] using hs))
  refine ⟨s.1, hn, ?_⟩
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M s.1) s.1) :=
    IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * (M.Δ * curveDenominator s.1))
      ⟨jacDet40 ℤ * M.Δ * smoothDenominator *
        (MvPolynomial.X 0 * projectionDiscriminantZ), by
        dsimp [curveDenominator]
        ring⟩
  have he := congrArg (curveSpreadToCommon M s.1) hs
  rw [map_mul, curveSpreadToCommon_algebraMap, curveSpreadToCommon_algebraMap] at he
  exact isUnit_of_mul_isUnit_left (he ▸ hu)

end CommonProjectionBase

section TrailingCoefficient

variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]

theorem mapped_trailing_coefficient_isUnit (f : R →+* S) (h : Polynomial R)
    (hu : IsUnit (f (h.coeff h.natTrailingDegree))) :
    IsUnit ((Polynomial.map f h).coeff (Polynomial.map f h).natTrailingDegree) := by
  have hc : (Polynomial.map f h).coeff h.natTrailingDegree ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact hu.ne_zero
  have hp : Polynomial.map f h ≠ 0 := by
    intro hz
    exact hc (by rw [hz, Polynomial.coeff_zero])
  have he : (Polynomial.map f h).natTrailingDegree = h.natTrailingDegree := by
    apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hc)
    apply Polynomial.le_natTrailingDegree hp
    intro n hn
    rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hn, map_zero]
  rwa [he, Polynomial.coeff_map]

end TrailingCoefficient

/-- One common base supports the integral lifts, a finite étale projection,
and a Laurent expansion whose coefficients remain integral. -/
theorem exists_common_finite_etale_projection (M : ConcreteSpreadModel) :
    ∃ (E : MvPolynomial (Fin 42) ℤ) (_hE : E ≠ 0)
      (h : Polynomial (CommonTraceRing M E)),
      IsUnit (h.coeff h.natTrailingDegree) ∧
      Module.Free (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h) ∧
      Module.Finite (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h) ∧
      Algebra.Etale (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h) := by
  obtain ⟨h, hh, hfree, hfinite, hetale⟩ := exists_etale_projection_localization
  obtain ⟨E, hE, hu⟩ := exists_common_projection_unit M (h.coeff h.natTrailingDegree)
    (Polynomial.trailingCoeff_ne_zero.mpr hh)
  let : Algebra CurveSpreadRing (CommonTraceRing M E) := (curveSpreadToCommon M E).toAlgebra
  have : IsDomain (CommonTraceRing M E) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (CommonTraceRing M E)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr
        (mul_ne_zero jacDet40_int_ne_zero (mul_ne_zero M.Δ_ne_zero
          (curveDenominator_ne_zero E hE)))))
  refine ⟨E, hE, Polynomial.map (curveSpreadToCommon M E) h,
    mapped_trailing_coefficient_isUnit (curveSpreadToCommon M E) h hu, ?_⟩
  exact @projection_finite_etale_baseChange CurveSpreadRing (CommonTraceRing M E)
    inferInstance inferInstance (curveSpreadToCommon M E).toAlgebra curveSpreadParameters h
    (integralParameters M E) (curveSpreadToCommon_parameter M E) hfree hfinite hetale

local instance (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ) :
    Algebra (Rloc ℤ) (CommonTraceRing M E) :=
  QcrCartierTraceEqFinal.smoothCoefficientAlgebra M E

local instance (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ) :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) (CommonTraceRing M E) :=
  QcrCartierTraceEqFinal.smoothCoefficientTower M E

-- Share the coefficient algebra structures between the differential comparisons.
local instance (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
    (h : Polynomial (CommonTraceRing M E)) : Algebra (Rloc ℤ) (ProjectionLine h) :=
  inferInstance

local instance (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
    (h : Polynomial (CommonTraceRing M E)) :
    Algebra (Rloc ℤ) (ProjectionAlgebra (integralParameters M E) h) :=
  inferInstance

local instance (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ) :
    Algebra (Rloc ℤ) (Family.OverlapRing (integralParameters M E) 0) := inferInstance

local instance (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
    (h : Polynomial (CommonTraceRing M E)) :
    IsScalarTower (Rloc ℤ) (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h) :=
  inferInstance

section IntegralTraceCoordinate

private theorem map_vec3 {A B : Type*} (f : A → B) (a b c : A) :
    (fun i : Fin 3 ↦ f (![a, b, c] i)) = ![f a, f b, f c] := by
  funext i
  fin_cases i <;> rfl

private theorem append_vec3 {A : Type*} (f : Fin 2 → A) (a : A) :
    Fin.append f (fun _ : Fin 1 ↦ a) = ![f 0, f 1, a] := by
  funext i
  fin_cases i <;> rfl

private theorem projectionKaehlerBasis_top_eq_iota
    (K R : Type) [CommRing K] [CommRing R] [Algebra K R]
    (b : Module.Basis (Fin 2) R (KaehlerDifferential K R)) :
    (projectionKaehlerBasis K R b).exteriorPower 3 polyTopIdx =
      exteriorPower.ιMulti (Polynomial R) 3
        ![KaehlerDifferential.map K K R (Polynomial R) (b 0),
          KaehlerDifferential.map K K R (Polynomial R) (b 1),
          KaehlerDifferential.D K (Polynomial R) Polynomial.X] := by
  have hi : Set.powersetCard.ofFinEmbEquiv.symm polyTopIdx = OrderEmbedding.id (Fin 3) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hi,
    projectionKaehlerBasis, Module.Basis.coe_mk, projectionKaehlerGens, append_vec3]
  rfl

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)

variable (h : Polynomial (CommonTraceRing M E))

/-- The common overlap form, restricted to the finite projection algebra. -/
def integralProjectionOverlap (a : Fin 33) :
    deRhamModule (Rloc ℤ) (ProjectionAlgebra (integralParameters M E) h) 3 :=
  deRhamMap ((projectionOverlapAlgHom (integralParameters M E) h).restrictScalars (Rloc ℤ)) 3
    (deRhamMap (overlapSecEquiv (K := Rloc ℤ) (integralParameters M E)).symm.toAlgHom 3
      (commonIntegralLift M E a).θ₀inf)

def integralProjectionTopForm : deRhamModule (Rloc ℤ) (ProjectionLine h) 3 :=
  QcrSeedTraceSealed.differentialBaseProjection
    (R := MvPolynomial (Fin 40) ℤ) (S := Rloc ℤ) (ProjectionLine h) 3
    (projectionTopBasis h (integralParameterBasis (M.Δ * curveDenominator E)) polyTopIdx)

theorem integralProjectionTopForm_eq_iota :
    integralProjectionTopForm M E h =
      exteriorPower.ιMulti (ProjectionLine h) 3
        ![KaehlerDifferential.D (Rloc ℤ) (ProjectionLine h)
            (algebraMap (Polynomial (CommonTraceRing M E)) (ProjectionLine h)
              (Polynomial.C (integralParameters M E 40))),
          KaehlerDifferential.D (Rloc ℤ) (ProjectionLine h)
            (algebraMap (Polynomial (CommonTraceRing M E)) (ProjectionLine h)
              (Polynomial.C (integralParameters M E 41))),
          KaehlerDifferential.D (Rloc ℤ) (ProjectionLine h)
            (algebraMap (Polynomial (CommonTraceRing M E)) (ProjectionLine h) Polynomial.X)] := by
  simp only [integralProjectionTopForm, projectionTopBasis_top,
    projectionKaehlerBasis_top_eq_iota, deRhamMap_ιMulti,
    QcrSeedTraceSealed.differentialBaseProjection, exteriorPower.map_apply_ιMulti,
    Function.comp_def, map_vec3, integralParameterBasis_apply, integralParameters,
    KaehlerDifferential.map_D, kaehlerMap_D, Polynomial.algebraMap_eq,
    IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self, RingHomCompTriple.comp_apply]
  rfl

theorem integralProjectionTopForm_specialization
    {K' L : Type} [CommRing K'] [Field L] [Algebra K' L]
    (ψ : Rloc ℤ →+* K') (f : CommonTraceRing M E →+* L)
    (g : ProjectionLine h →+* RatFunc L)
    (hg : ∀ k, g (algebraMap (Rloc ℤ) (ProjectionLine h) k) =
      algebraMap K' (RatFunc L) (ψ k))
    (hpoly : ∀ P : Polynomial (CommonTraceRing M E),
      g (algebraMap (Polynomial (CommonTraceRing M E)) (ProjectionLine h) P) =
        algebraMap (Polynomial L) (RatFunc L) (Polynomial.map f P))
    (b : Module.Basis (Fin 2) L (KaehlerDifferential K' L))
    (hb : ∀ j, b j = KaehlerDifferential.D K' L
      (f (integralParameters M E (Fin.natAdd 40 j)))) :
    projectionRatFuncTopCoord K' L b
      (QcrCartierLift.deRhamBaseChange ψ g hg 3 (integralProjectionTopForm M E h)) = 1 := by
  suffices he : QcrCartierLift.deRhamBaseChange ψ g hg 3 (integralProjectionTopForm M E h) =
      deRhamMap (IsScalarTower.toAlgHom K' (Polynomial L) (RatFunc L)) 3
        ((projectionKaehlerBasis K' L b).exteriorPower 3 polyTopIdx) by
    rw [he, projectionRatFuncTopCoord_map_poly]
    simp [projectionTopCoord]
  simp only [integralProjectionTopForm_eq_iota, QcrCartierLift.deRhamBaseChange_ιMulti,
    projectionKaehlerBasis_top_eq_iota, deRhamMap_ιMulti, map_vec3,
    QcrCartierLift.kaehlerBaseChange_D, hpoly, Polynomial.map_C, Polynomial.map_X,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, hb, KaehlerDifferential.map_D,
    Polynomial.algebraMap_eq, kaehlerMap_D, IsScalarTower.coe_toAlgHom']
  rfl

variable [Algebra.FormallyEtale (ProjectionLine h)
  (ProjectionAlgebra (integralParameters M E) h)]

/-- The integral differential trace has a single top-form coordinate. -/
theorem exists_integral_projection_trace_coordinate (a : Fin 33) :
    ∃ x : ProjectionLine h,
      finiteAlgebraDiffTrace (Rloc ℤ) (ProjectionLine h)
          (ProjectionAlgebra (integralParameters M E) h) 3
          (integralProjectionOverlap M E h a) = x • integralProjectionTopForm M E h :=
  exists_top_coordinate
    (projectionTopBasis h (integralParameterBasis (M.Δ * curveDenominator E))) _

def integralProjectionTraceCoordinate (a : Fin 33) : ProjectionLine h :=
  Classical.choose (exists_integral_projection_trace_coordinate M E h a)

/-- The common integral candidate coefficient is the Laurent residue of the trace. -/
def integralLaurentResidueCoefficient (hu : IsUnit (h.coeff h.natTrailingDegree))
    (a : Fin 33) : CommonTraceRing M E :=
  (localizedPolyToLaurent h hu (integralProjectionTraceCoordinate M E h a)).coeff (-1)

end IntegralTraceCoordinate

attribute [local irreducible] integralProjectionOverlap integralProjectionTopForm
  integralProjectionTraceCoordinate integralLaurentResidueCoefficient

section ProjectionFiber

variable {R L : Type} [CommRing R] [Field L] [Algebra R L]
variable (h : Polynomial R) (hu : IsUnit (h.coeff h.natTrailingDegree))

include hu in
theorem projectionPolynomial_map_ne_zero : Polynomial.map (algebraMap R L) h ≠ 0 := by
  intro hz
  have he := congrArg (fun P : Polynomial L ↦ P.coeff h.natTrailingDegree) hz
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at he
  exact (hu.map (algebraMap R L)).ne_zero he

def projectionLineToRatFunc : ProjectionLine h →+* RatFunc L :=
  IsLocalization.Away.lift (Polynomial.X * h)
    (g := (algebraMap (Polynomial L) (RatFunc L)).comp
      (Polynomial.mapRingHom (algebraMap R L)))
    (isUnit_iff_ne_zero.mpr (by
      change algebraMap (Polynomial L) (RatFunc L)
        (Polynomial.map (algebraMap R L) (Polynomial.X * h)) ≠ 0
      intro hz
      have hp : Polynomial.map (algebraMap R L) (Polynomial.X * h) ≠ 0 := by
        simpa only [Polynomial.map_mul, Polynomial.map_X] using
          mul_ne_zero Polynomial.X_ne_zero (projectionPolynomial_map_ne_zero h hu)
      exact hp (IsFractionRing.injective (Polynomial L) (RatFunc L)
        (hz.trans (map_zero _).symm))))

theorem projectionLineToRatFunc_algebraMap (P : Polynomial R) :
    projectionLineToRatFunc (L := L) h hu (algebraMap (Polynomial R) _ P) =
      algebraMap (Polynomial L) (RatFunc L) (Polynomial.map (algebraMap R L) P) :=
  IsLocalization.Away.lift_eq _ _ P

def projectionFiberBaseChangeEquiv (t : Fin 42 → R) :
    letI := (projectionLineToRatFunc (L := L) h hu).toAlgebra
    RatFunc L ⊗[ProjectionLine h] ProjectionAlgebra t h ≃ₐ[RatFunc L]
      RatFunc L ⊗[Polynomial L] Family.AffineRing (fun j ↦ algebraMap R L (t j)) 0 := by
  let : Algebra (ProjectionLine h) (RatFunc L) :=
    (projectionLineToRatFunc (L := L) h hu).toAlgebra
  have : IsScalarTower (Polynomial R) (ProjectionLine h) (RatFunc L) :=
    IsScalarTower.of_algebraMap_eq fun P ↦ by
      rw [IsScalarTower.algebraMap_apply (Polynomial R) (Polynomial L) (RatFunc L),
        polynomial_algebraMap_apply]
      exact (projectionLineToRatFunc_algebraMap h hu P).symm
  exact (Algebra.TensorProduct.cancelBaseChange (Polynomial R) (ProjectionLine h)
    (RatFunc L) (RatFunc L) (Family.AffineRing t 0)).trans
      (Family.projectionBaseChangeEquiv (S := L) t 0 (RatFunc L))

theorem projectionFiberBaseChangeEquiv_affine (t : Fin 42 → R)
    (a : Family.AffineRing t 0) :
    letI := (projectionLineToRatFunc (L := L) h hu).toAlgebra
    projectionFiberBaseChangeEquiv h hu t
        ((1 : RatFunc L) ⊗ₜ[ProjectionLine h] projectionAffineHom t h a) =
      (1 : RatFunc L) ⊗ₜ[Polynomial L] Family.affineMap t (algebraMap R L) 0 a := by
  let : Algebra (ProjectionLine h) (RatFunc L) :=
    (projectionLineToRatFunc (L := L) h hu).toAlgebra
  simp only [projectionFiberBaseChangeEquiv, projectionAffineHom,
    AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
    AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
    Family.projectionBaseChangeEquiv, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, map_one]
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rfl

def projectionAlgebraToFiber (t : Fin 42 → R) :
    ProjectionAlgebra t h →+*
      (RatFunc L ⊗[Polynomial L] Family.AffineRing (fun j ↦ algebraMap R L (t j)) 0) := by
  let : Algebra (ProjectionLine h) (RatFunc L) :=
    (projectionLineToRatFunc (L := L) h hu).toAlgebra
  exact (projectionFiberBaseChangeEquiv h hu t).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := ProjectionLine h) (A := RatFunc L)
      (B := ProjectionAlgebra t h)).toRingHom

theorem projectionAlgebraToFiber_affine (t : Fin 42 → R) (a : Family.AffineRing t 0) :
    projectionAlgebraToFiber (L := L) h hu t (projectionAffineHom t h a) =
      (1 : RatFunc L) ⊗ₜ[Polynomial L] Family.affineMap t (algebraMap R L) 0 a :=
  projectionFiberBaseChangeEquiv_affine (L := L) h hu t a

theorem projectionAlgebraToFiber_base (t : Fin 42 → R) (s : ProjectionLine h) :
    projectionAlgebraToFiber (L := L) h hu t (algebraMap (ProjectionLine h) (ProjectionAlgebra t h) s) =
      algebraMap (RatFunc L)
        (RatFunc L ⊗[Polynomial L] Family.AffineRing (fun j ↦ algebraMap R L (t j)) 0)
        (projectionLineToRatFunc (L := L) h hu s) := by
  let : Algebra (ProjectionLine h) (RatFunc L) :=
    (projectionLineToRatFunc (L := L) h hu).toAlgebra
  have ht : (1 : RatFunc L) ⊗ₜ[ProjectionLine h]
      (algebraMap (ProjectionLine h) (ProjectionAlgebra t h) s) =
      (projectionLineToRatFunc (L := L) h hu s) ⊗ₜ[ProjectionLine h] (1 : ProjectionAlgebra t h) := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rfl
  change projectionFiberBaseChangeEquiv (L := L) h hu t
    ((1 : RatFunc L) ⊗ₜ[ProjectionLine h]
      (algebraMap (ProjectionLine h) (ProjectionAlgebra t h) s)) = _
  rw [ht]
  exact (projectionFiberBaseChangeEquiv (L := L) h hu t).commutes _

def projectionFiberBaseChangeEquivTo (t : Fin 42 → R) (s : Fin 42 → L)
    (hs : ∀ j, algebraMap R L (t j) = s j) :
    letI := (projectionLineToRatFunc (L := L) h hu).toAlgebra
    RatFunc L ⊗[ProjectionLine h] ProjectionAlgebra t h ≃ₐ[RatFunc L]
      RatFunc L ⊗[Polynomial L] Family.AffineRing s 0 := by
  have he : (fun j ↦ algebraMap R L (t j)) = s := funext hs
  subst s
  exact projectionFiberBaseChangeEquiv h hu t

def projectionAlgebraToFiberTo (t : Fin 42 → R) (s : Fin 42 → L)
    (hs : ∀ j, algebraMap R L (t j) = s j) :
    ProjectionAlgebra t h →+* (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) := by
  have he : (fun j ↦ algebraMap R L (t j)) = s := funext hs
  subst s
  exact projectionAlgebraToFiber h hu t

theorem projectionFiberBaseChangeEquivTo_one_tmul (t : Fin 42 → R) (s : Fin 42 → L)
    (hs : ∀ j, algebraMap R L (t j) = s j) (a : ProjectionAlgebra t h) :
    letI := (projectionLineToRatFunc (L := L) h hu).toAlgebra
    projectionFiberBaseChangeEquivTo h hu t s hs ((1 : RatFunc L) ⊗ₜ[ProjectionLine h] a) =
      projectionAlgebraToFiberTo h hu t s hs a := by
  have he : (fun j ↦ algebraMap R L (t j)) = s := funext hs
  subst s
  rfl

theorem projectionAlgebraToFiberTo_affine (t : Fin 42 → R) (s : Fin 42 → L)
    (hs : ∀ j, algebraMap R L (t j) = s j) (a : Family.AffineRing t 0) :
    projectionAlgebraToFiberTo h hu t s hs (projectionAffineHom t h a) =
      (1 : RatFunc L) ⊗ₜ[Polynomial L] Family.affineMapTo t (algebraMap R L) s hs 0 a := by
  have he : (fun j ↦ algebraMap R L (t j)) = s := funext hs
  subst s
  exact projectionAlgebraToFiber_affine h hu t a

theorem projectionAlgebraToFiberTo_base (t : Fin 42 → R) (s : Fin 42 → L)
    (hs : ∀ j, algebraMap R L (t j) = s j) (r : ProjectionLine h) :
    projectionAlgebraToFiberTo h hu t s hs (algebraMap (ProjectionLine h) (ProjectionAlgebra t h) r) =
      algebraMap (RatFunc L) (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0)
        (projectionLineToRatFunc (L := L) h hu r) := by
  have he : (fun j ↦ algebraMap R L (t j)) = s := funext hs
  subst s
  exact projectionAlgebraToFiber_base h hu t r

end ProjectionFiber

attribute [local irreducible] projectionLineToRatFunc projectionFiberBaseChangeEquiv
  projectionAlgebraToFiber projectionFiberBaseChangeEquivTo projectionAlgebraToFiberTo

section RationalFiberOverlap

variable {L : Type} [Field L] (s : Fin 42 → L)

def familyAffineToRationalFiber : Family.AffineRing s 0 →+*
    (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
  (Algebra.TensorProduct.includeRight (R := Polynomial L) (A := RatFunc L)
    (B := Family.AffineRing s 0)).toRingHom

theorem familyAffineToRationalFiber_coordinate_isUnit :
    IsUnit (familyAffineToRationalFiber s (Family.coordinate s 0)) := by
  have hc : Family.coordinate s 0 =
      algebraMap (Polynomial L) (Family.AffineRing s 0) Polynomial.X :=
    (Polynomial.aeval_X _).symm
  have ht : familyAffineToRationalFiber s (Family.coordinate s 0) =
      algebraMap (RatFunc L) (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0)
        (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) := by
    change (1 : RatFunc L) ⊗ₜ[Polynomial L] (Family.coordinate s 0) = _
    rw [hc]
    change (1 : RatFunc L) ⊗ₜ[Polynomial L]
      (algebraMap (Polynomial L) (Family.AffineRing s 0) Polynomial.X) =
        (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ⊗ₜ[Polynomial L]
          (1 : Family.AffineRing s 0)
    exact (Algebra.TensorProduct.algebraMap_apply' (R := Polynomial L) (A := RatFunc L)
      (B := Family.AffineRing s 0) Polynomial.X).symm
  rw [ht]
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  intro hz
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial L) (RatFunc L)
    (hz.trans (map_zero _).symm))

def familyOverlapToRationalFiber : Family.OverlapRing s 0 →+*
    (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
  IsLocalization.Away.lift (Family.coordinate s 0) (g := familyAffineToRationalFiber s)
    (familyAffineToRationalFiber_coordinate_isUnit s)

theorem familyOverlapToRationalFiber_localize (a : Family.AffineRing s 0) :
    familyOverlapToRationalFiber s (Family.localize s 0 a) = familyAffineToRationalFiber s a :=
  IsLocalization.Away.lift_eq _ _ a

theorem familyOverlapToRationalFiber_scalar {k : Type} [CommRing k] [Algebra k L] (z : k) :
    familyOverlapToRationalFiber s (algebraMap k (Family.OverlapRing s 0) z) =
      algebraMap k (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) z := by
  rw [IsScalarTower.algebraMap_apply k (Family.AffineRing s 0) (Family.OverlapRing s 0)]
  change familyOverlapToRationalFiber s (Family.localize s 0
    (algebraMap k (Family.AffineRing s 0) z)) = _
  rw [familyOverlapToRationalFiber_localize]
  have hc : algebraMap k (Family.AffineRing s 0) z =
      algebraMap (Polynomial L) (Family.AffineRing s 0) (Polynomial.C (algebraMap k L z)) := by
    change _ = Family.projection s 0 (Polynomial.C (algebraMap k L z))
    rw [Family.projection, Polynomial.aeval_C]
    rfl
  have hk : algebraMap k (RatFunc L) z =
      algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (algebraMap k L z)) := by
    rw [IsScalarTower.algebraMap_apply k L (RatFunc L),
      IsScalarTower.algebraMap_apply L (Polynomial L) (RatFunc L), Polynomial.algebraMap_eq]
  change (1 : RatFunc L) ⊗ₜ[Polynomial L] (algebraMap k (Family.AffineRing s 0) z) =
    (algebraMap k (RatFunc L) z) ⊗ₜ[Polynomial L] (1 : Family.AffineRing s 0)
  rw [hc, hk]
  exact (Algebra.TensorProduct.algebraMap_apply' (R := Polynomial L) (A := RatFunc L)
    (B := Family.AffineRing s 0) (Polynomial.C (algebraMap k L z))).symm

def familyOverlapToRationalFiberAlg (k : Type) [CommRing k] [Algebra k L] :
    Family.OverlapRing s 0 →ₐ[k] (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) where
  __ := familyOverlapToRationalFiber s
  commutes' := familyOverlapToRationalFiber_scalar s

def familyRationalFiberMap (k : Type) [CommRing k] [Algebra k L] :
    Sec (curveStructure (K := k) s) (Family.chartOpen s 0 ⊓ Family.chartOpen s 1) →ₐ[k]
      (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
  (familyOverlapToRationalFiberAlg s k).comp (overlapSecEquiv (K := k) s).symm.toAlgHom

end RationalFiberOverlap

theorem projectionAlgebraToFiberTo_overlap
    {R L : Type} [CommRing R] [Field L] [Algebra R L]
    (t : Fin 42 → R) (h : Polynomial R) (hu : IsUnit (h.coeff h.natTrailingDegree))
    (s : Fin 42 → L) (hs : ∀ j, algebraMap R L (t j) = s j)
    (x : Family.OverlapRing t 0) :
    projectionAlgebraToFiberTo h hu t s hs (projectionOverlapHom t h x) =
      familyOverlapToRationalFiber s (familyOverlapMapTo t (algebraMap R L) s hs x) := by
  have he : (projectionAlgebraToFiberTo h hu t s hs).comp (projectionOverlapHom t h) =
      (familyOverlapToRationalFiber s).comp (familyOverlapMapTo t (algebraMap R L) s hs) := by
    apply IsLocalization.ringHom_ext (.powers (Family.coordinate t 0))
    apply RingHom.ext
    intro a
    change projectionAlgebraToFiberTo h hu t s hs
      (projectionOverlapHom t h (Family.localize t 0 a)) =
        familyOverlapToRationalFiber s
          (familyOverlapMapTo t (algebraMap R L) s hs (Family.localize t 0 a))
    rw [projectionOverlapHom_localize, familyOverlapMapTo_localize,
      familyOverlapToRationalFiber_localize]
    exact projectionAlgebraToFiberTo_affine h hu t s hs a
  exact RingHom.congr_fun he x

section CommonFiberScalar

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
variable (h : Polynomial (CommonTraceRing M E)) (hu : IsUnit (h.coeff h.natTrailingDegree))
variable {k L : Type} [CommRing k] [Field L] [Algebra k L]
variable [Algebra (CommonTraceRing M E) L] (ψ : Rloc ℤ →+* k)
variable (hf : ∀ z, (algebraMap (CommonTraceRing M E) L) (algebraMap (Rloc ℤ) (CommonTraceRing M E) z) = algebraMap k L (ψ z))

include hf in
theorem commonProjectionLine_scalar (z : Rloc ℤ) :
    projectionLineToRatFunc (L := L) h hu (algebraMap (Rloc ℤ) (ProjectionLine h) z) =
      algebraMap k (RatFunc L) (ψ z) := by
  change projectionLineToRatFunc (L := L) h hu
    (algebraMap (Polynomial (CommonTraceRing M E)) (ProjectionLine h)
      (Polynomial.C (algebraMap (Rloc ℤ) (CommonTraceRing M E) z))) = _
  rw [projectionLineToRatFunc_algebraMap, Polynomial.map_C, hf]
  rw [← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply L (Polynomial L) (RatFunc L),
    ← IsScalarTower.algebraMap_apply k L (RatFunc L)]

include hf in
theorem commonProjectionAlgebra_scalar (s : Fin 42 → L)
    (hs : ∀ j, (algebraMap (CommonTraceRing M E) L) (integralParameters M E j) = s j) (z : Rloc ℤ) :
    projectionAlgebraToFiberTo h hu (integralParameters M E) s hs
      (algebraMap (Rloc ℤ) (ProjectionAlgebra (integralParameters M E) h) z) =
      algebraMap k (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) (ψ z) := by
  rw [IsScalarTower.algebraMap_apply (Rloc ℤ) (ProjectionLine h)
    (ProjectionAlgebra (integralParameters M E) h), projectionAlgebraToFiberTo_base,
    commonProjectionLine_scalar M E h hu ψ hf,
    ← IsScalarTower.algebraMap_apply k (RatFunc L)
      (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0)]

variable [hfreeSource : Module.Free (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]
variable [hfiniteSource : Module.Finite (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]
variable [hetaleSource : Algebra.Etale (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]

include hf in
private theorem commonProjectionFiber_residue (s : Fin 42 → L)
    (hs : ∀ j, (algebraMap (CommonTraceRing M E) L) (integralParameters M E j) = s j)
    [Algebra.FormallyEtale (RatFunc L) (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0)]
    (b : Module.Basis (Fin 2) L (KaehlerDifferential k L))
    (hb : ∀ j, b j = KaehlerDifferential.D k L
      ((algebraMap (CommonTraceRing M E) L) (integralParameters M E (Fin.natAdd 40 j)))) (a : Fin 33) :
    projectionResidue k L b
      (finiteAlgebraDiffTrace k (RatFunc L)
        (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) 3
        (QcrCartierLift.deRhamBaseChange ψ
          (projectionAlgebraToFiberTo h hu (integralParameters M E) s hs)
          (commonProjectionAlgebra_scalar M E h hu ψ hf s hs) 3
          (integralProjectionOverlap M E h a))) =
      (algebraMap (CommonTraceRing M E) L) (integralLaurentResidueCoefficient M E h hu a) • (b.exteriorPower 2) pfaffianTopIdx := by
  let : Algebra (ProjectionLine h) (RatFunc L) := (projectionLineToRatFunc (L := L) h hu).toAlgebra
  let e := projectionFiberBaseChangeEquivTo h hu (integralParameters M E) s hs
  let : Module.Free (RatFunc L) (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
    Module.Free.of_divisionRing _ _
  let : Module.Finite (RatFunc L) (RatFunc L ⊗[Polynomial L] Family.AffineRing s 0) :=
    Module.Finite.equiv e.toLinearEquiv
  unfold integralLaurentResidueCoefficient
  exact QcrCartierTraceEq.finiteAlgebraDiffTrace_specialization_residue h ψ
    (algebraMap (CommonTraceRing M E) L)
    (projectionLineToRatFunc (L := L) h hu)
    (projectionAlgebraToFiberTo h hu (integralParameters M E) s hs)
    (commonProjectionLine_scalar M E h hu ψ hf)
    (commonProjectionAlgebra_scalar M E h hu ψ hf s hs)
    (projectionAlgebraToFiberTo_base h hu (integralParameters M E) s hs)
    (projectionFiberBaseChangeEquivTo h hu (integralParameters M E) s hs)
    (projectionFiberBaseChangeEquivTo_one_tmul h hu (integralParameters M E) s hs)
    (projectionLineToRatFunc_algebraMap h hu) b hu
    (integralProjectionOverlap M E h a) (integralProjectionTopForm M E h)
    (integralProjectionTraceCoordinate M E h a)
    (by
      unfold integralProjectionTraceCoordinate
      exact Classical.choose_spec (exists_integral_projection_trace_coordinate M E h a))
    (integralProjectionTopForm_specialization M E h ψ (algebraMap (CommonTraceRing M E) L)
      (projectionLineToRatFunc (L := L) h hu) (commonProjectionLine_scalar M E h hu ψ hf)
      (projectionLineToRatFunc_algebraMap h hu) b hb)

omit hfreeSource hfiniteSource hetaleSource
include hf in
theorem commonProjectionOverlap_specialization (s : Fin 42 → L)
    (hs : ∀ j, algebraMap (CommonTraceRing M E) L (integralParameters M E j) = s j)
    (a : Fin 33) :
    QcrCartierLift.deRhamBaseChange ψ
      (projectionAlgebraToFiberTo h hu (integralParameters M E) s hs)
      (commonProjectionAlgebra_scalar M E h hu ψ hf s hs) 3 (integralProjectionOverlap M E h a) =
    deRhamMap (familyRationalFiberMap s k) 3
      (deRhamSecBaseChange ψ
        (familyCurveMapTo_curveStructure (integralParameters M E)
          (algebraMap (CommonTraceRing M E) L) s hs ψ hf)
        (familyCurveMapTo_overlapOpen_le (integralParameters M E)
          (algebraMap (CommonTraceRing M E) L) s hs) 3 (commonIntegralLift M E a).θ₀inf) := by
  let t := integralParameters M E
  let g := algebraMap (CommonTraceRing M E) L
  let hg := familyCurveMapTo_curveStructure t g s hs ψ hf
  let hO := familyCurveMapTo_overlapOpen_le t g s hs
  unfold integralProjectionOverlap
  dsimp only [deRhamSecBaseChange, familyRationalFiberMap]
  exact deRhamBaseChange_conjugate ψ
      (secBaseChange (curveStructure (K := Rloc ℤ) t) (curveStructure (K := k) s) hO)
      (secBaseChange_algebraMap ψ hg hO)
      (projectionAlgebraToFiberTo h hu t s hs)
      (commonProjectionAlgebra_scalar M E h hu ψ hf s hs)
      (overlapSecEquiv (K := Rloc ℤ) t) (overlapSecEquiv (K := k) s)
      (familyOverlapMapTo t g s hs)
      ((projectionOverlapAlgHom t h).restrictScalars (Rloc ℤ))
      (familyOverlapToRationalFiberAlg s k)
      (secBaseChange_overlapSecEquiv t g s hs (K := Rloc ℤ) (K' := k))
      (projectionAlgebraToFiberTo_overlap t h hu s hs) 3 (commonIntegralLift M E a).θ₀inf

end CommonFiberScalar

section GenericCoefficientSpecialization

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ) (hE : E ≠ 0)

def commonTraceToGeneric : CommonTraceRing M E →+* PfaffianField :=
  spreadTraceToField (M.Δ * curveDenominator E)
    (mul_ne_zero M.Δ_ne_zero (curveDenominator_ne_zero E hE))

theorem commonTraceToGeneric_coefficient (P : MvPolynomial (Fin 40) ℤ) :
    commonTraceToGeneric M E hE
        (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E) P) =
      algebraMap GenericField PfaffianField (integerParameterToGeneric P) := by
  rw [commonTraceToGeneric, ← rationalToPfaffianField_comp_spread]
  change rationalToPfaffianField
    (spreadTraceToRationalField (M.Δ * curveDenominator E) _
      (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E) P)) = _
  rw [spreadCoefficient_algebraMap, spreadTraceToRationalField_algebraMap]
  have hx : algebraMap (MvPolynomial (Fin 40) ℤ) RationalPfaffianField P =
      algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (PhiAlgHom ℤ P) := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ)
      RationalPfaffianField]
    exact spreadUToRationalField_algebraMap _
  rw [← hx]
  exact rationalParameter_compat P

def smoothCoefficientToGeneric : Rloc ℤ →+* GenericField :=
  coefficientSpecialization M E (commonTraceToGeneric M E hE) integerParameterToGeneric
    (commonTraceToGeneric_coefficient M E hE)

private theorem smoothCoefficientToGeneric_compat (z : Rloc ℤ) :
    commonTraceToGeneric M E hE (algebraMap (Rloc ℤ) (CommonTraceRing M E) z) =
      algebraMap GenericField PfaffianField (smoothCoefficientToGeneric M E hE z) :=
  coefficientSpecialization_compat M E _ _ (commonTraceToGeneric_coefficient M E hE) z

theorem smoothCoefficientToGeneric_algebraMap (P : MvPolynomial (Fin 40) ℤ) :
    smoothCoefficientToGeneric M E hE
        (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) P) = integerParameterToGeneric P :=
  coefficientSpecialization_algebraMap M E _ _ _ P

theorem smoothCoefficientToGeneric_localizedF :
    MvPolynomial.map (smoothCoefficientToGeneric M E hE) (localizedF ℤ) = genericF := by
  have hU : MvPolynomial.map (MvPolynomial.map (Int.castRingHom ℂ)) (universalF ℤ) =
      universalF ℂ := by
    simp only [universalF, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      QcrMonomials.orbitPoly_map]
  have he : (smoothCoefficientToGeneric M E hE).comp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ)) = integerParameterToGeneric :=
    RingHom.ext (smoothCoefficientToGeneric_algebraMap M E hE)
  rw [localizedF, MvPolynomial.map_map, he]
  change MvPolynomial.map
    ((algebraMap ParamPoly GenericField).comp (MvPolynomial.map (Int.castRingHom ℂ)))
      (universalF ℤ) = _
  rw [← MvPolynomial.map_map, hU]
  unfold genericF
  rfl

theorem commonTraceToGeneric_parameter (j : Fin 42) :
    commonTraceToGeneric M E hE (integralParameters M E j) = genericParameters j := by
  rw [commonTraceToGeneric, integralParameters, spreadTraceToField,
    IsLocalization.Away.lift_eq]
  simp only [RingHom.comp_apply, MvPolynomial.map_X]
  rfl

def commonCurveToIntegralGeneric : Family.curveScheme genericParameters ⟶
    Family.curveScheme (integralParameters M E) :=
  familyCurveMapTo (integralParameters M E) (commonTraceToGeneric M E hE) genericParameters
    (commonTraceToGeneric_parameter M E hE)

theorem commonCurveToIntegralGeneric_structure :
    commonCurveToIntegralGeneric M E hE ≫ curveStructure (K := Rloc ℤ) (integralParameters M E) =
      curveStructure (K := GenericField) genericParameters ≫
        Spec.map (CommRingCat.ofHom (smoothCoefficientToGeneric M E hE)) :=
  familyCurveMapTo_curveStructure (integralParameters M E) (commonTraceToGeneric M E hE)
    genericParameters (commonTraceToGeneric_parameter M E hE) (smoothCoefficientToGeneric M E hE)
    (coefficientSpecialization_compat M E _ _ (commonTraceToGeneric_coefficient M E hE))

theorem commonCurveToIntegralGeneric_chart (i : Fin 2) :
    Family.chartOpen genericParameters i ≤
      (commonCurveToIntegralGeneric M E hE) ⁻¹ᵁ Family.chartOpen (integralParameters M E) i :=
  familyCurveMapTo_chartOpen_le (integralParameters M E) (commonTraceToGeneric M E hE)
    genericParameters (commonTraceToGeneric_parameter M E hE) i

end GenericCoefficientSpecialization

attribute [local irreducible] commonTraceToGeneric smoothCoefficientToGeneric

private theorem secBaseChange_comp_apply
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {X Y Z : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of R)) (sY : Y ⟶ Spec (CommRingCat.of S))
    (sZ : Z ⟶ Spec (CommRingCat.of T)) (f : Y ⟶ X) (g : Z ⟶ Y)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (hUV : V ≤ f ⁻¹ᵁ U) (hVW : W ≤ g ⁻¹ᵁ V) (hUW : W ≤ (g ≫ f) ⁻¹ᵁ U)
    (x : Sec sX U) :
    secBaseChange (g := g ≫ f) sX sZ hUW x =
      secBaseChange (g := g) sY sZ hVW (secBaseChange (g := f) sX sY hUV x) := by
  change ((g ≫ f).appLE U W hUW).hom x =
    ((f.appLE U V hUV ≫ g.appLE V W hVW).hom x)
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem pairPoint_overlapMap_baseChange
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B]
    (ψ : R →+* S) (F : MvPolynomial (Fin 6) R) (G : MvPolynomial (Fin 6) S)
    (hFG : MvPolynomial.map ψ F = G) (ia jb : ChartIdx)
    (pt : PairPoint F ia jb A) (ps : PairPoint G ia jb B)
    (hF : F.IsHomogeneous 6) (hG : G.IsHomogeneous 6) (bc : A →+* B)
    (hbc_alg : ∀ k, bc (algebraMap R A k) = algebraMap S B (ψ k))
    (hcoord : ∀ k, bc (pt.coord k) = ps.coord k) :
    ∀ x, bc (pt.overlapMap hF x) =
      ps.overlapMap hG (QcrCartierLift.overlapBaseChange ψ F G hFG ia jb x) := by
  have hring : bc.comp (pt.overlapMap hF).toRingHom =
      (ps.overlapMap hG).toRingHom.comp
        (QcrCartierLift.overlapBaseChange ψ F G hFG ia jb) := by
    apply IsLocalization.ringHom_ext (.powers (QcrEtaleCharts.overlapDenominator F ia jb))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro k
      change bc (pt.overlapMap hF (algebraMap R (QcrEtaleCharts.overlapRing F ia jb) k)) =
        ps.overlapMap hG (QcrCartierLift.overlapBaseChange ψ F G hFG ia jb
          (algebraMap R (QcrEtaleCharts.overlapRing F ia jb) k))
      rw [AlgHom.commutes, QcrCartierLift.overlapBaseChange_algebraMap, AlgHom.commutes]
      exact hbc_alg k
    · intro k
      have h1 : (algebraMap (QcrEtaleCharts.chartRing F ia.1.2)
          (QcrEtaleCharts.overlapRing F ia jb))
          (Ideal.Quotient.mk (Ideal.span {QcrEtaleCharts.dehomog ia.1.2 F}) (MvPolynomial.X k)) =
          QcrEtaleCharts.overlapCoord F ia jb k.1 := by
        simp [QcrEtaleCharts.overlapCoord, QcrEtaleCharts.chartCoord,
          QcrEtaleCharts.overlapBase, QcrEtaleCharts.chartMap]
        rfl
      change bc (pt.overlapMap hF ((algebraMap (QcrEtaleCharts.chartRing F ia.1.2)
          (QcrEtaleCharts.overlapRing F ia jb))
          (Ideal.Quotient.mk (Ideal.span {QcrEtaleCharts.dehomog ia.1.2 F}) (MvPolynomial.X k)))) =
        ps.overlapMap hG (QcrCartierLift.overlapBaseChange ψ F G hFG ia jb
          ((algebraMap (QcrEtaleCharts.chartRing F ia.1.2) (QcrEtaleCharts.overlapRing F ia jb))
            (Ideal.Quotient.mk (Ideal.span {QcrEtaleCharts.dehomog ia.1.2 F}) (MvPolynomial.X k))))
      rw [h1, QcrCartierLift.overlapBaseChange_coord, pt.overlapMap_coord hF k.1,
        ps.overlapMap_coord hG k.1]
      exact (map_mul bc (pt.leftUnit⁻¹.val) (pt.coord k.1)).trans
        (congrArg₂ (· * ·) (by
          have hu : Units.map bc.toMonoidHom pt.leftUnit = ps.leftUnit := by
            apply Units.ext
            change bc pt.leftUnit.val = ps.leftUnit.val
            rw [← pt.left_spec, ← ps.left_spec, hcoord]
          exact congrArg (fun u : Bˣ ↦ (u⁻¹).val) hu)
          (hcoord k.1))
  exact RingHom.congr_fun hring

section ComplexJacobianComparison

theorem genericFamilySmooth : SmoothWitness genericF :=
  smoothWitness_of_isUnit_smoothFactor genericF QcrTraceForm.genericF_homogeneous
    smoothFactor_genericF_isUnit

def genericFamilyCover : FinAffineCover (Family.curveScheme genericParameters) :=
  QcrCartierTheorem.curveJacobianCover genericParameters genericF QcrTraceForm.genericF_homogeneous
    genericFamilySmooth pfaffianGenericF_mem_curveIdeal

theorem complexCurveToFamily_factorSec (c : Fin 2) (ia : ChartIdx) :
    secPullback complexCurveToFamily_curveToK (complexCurveToFamily_chartOpen_le c)
      (QcrCartierTheorem.curveChartFactorSec genericParameters genericF c ia) =
        QcrTraceForm.curveChartFactorSec c ia := by
  change secPullback complexCurveToFamily_curveToK (complexCurveToFamily_chartOpen_le c)
    (chartSecEquiv (K := GenericField) genericParameters c (QcrTraceForm.curveChartFactor c ia)) = _
  exact complexCurveToFamily_secPullback_chart c (QcrTraceForm.curveChartFactor c ia)

theorem complexCurveToFamily_jacobianOpen (c : Fin 2) (ia : ChartIdx) :
    QcrTraceForm.curveJacobianOpenPair c ia ≤ complexCurveToFamily ⁻¹ᵁ
      QcrCartierTheorem.curveJacobianOpen genericParameters genericF c ia := by
  rw [QcrTraceForm.curveJacobianOpenPair, QcrCartierTheorem.curveJacobianOpen]
  have hpre := Scheme.Hom.preimage_basicOpen complexCurveToFamily
    (U := Family.chartOpen genericParameters c)
    (QcrCartierTheorem.curveChartFactorSec genericParameters genericF c ia)
  rw [hpre]
  have hres := Scheme.basicOpen_res genericCurveScheme
    (complexCurveToFamily.app (Family.chartOpen genericParameters c)
      (QcrCartierTheorem.curveChartFactorSec genericParameters genericF c ia))
    (homOfLE (complexCurveToFamily_chartOpen_le c)).op
  have heq : genericCurveScheme.presheaf.map
      (homOfLE (complexCurveToFamily_chartOpen_le c)).op
      (complexCurveToFamily.app (Family.chartOpen genericParameters c)
        (QcrCartierTheorem.curveChartFactorSec genericParameters genericF c ia)) =
      QcrTraceForm.curveChartFactorSec c ia :=
    complexCurveToFamily_factorSec c ia
  rw [heq] at hres
  intro x hx
  exact (hres.symm ▸ hx).2

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ) (hE : E ≠ 0)

def frozenCurveToIntegral : genericCurveScheme ⟶ Family.curveScheme (integralParameters M E) :=
  complexCurveToFamily ≫ commonCurveToIntegralGeneric M E hE

theorem frozenCurveToIntegral_structure :
    frozenCurveToIntegral M E hE ≫ curveStructure (K := Rloc ℤ) (integralParameters M E) =
      curveToK ≫ Spec.map (CommRingCat.ofHom (smoothCoefficientToGeneric M E hE)) := by
  rw [frozenCurveToIntegral, Category.assoc, commonCurveToIntegralGeneric_structure,
    ← Category.assoc, complexCurveToFamily_curveToK]

theorem frozenCurveToIntegral_chart (i : Fin 2) :
    genericCurveOpen i ≤ (frozenCurveToIntegral M E hE) ⁻¹ᵁ
      Family.chartOpen (integralParameters M E) i := by
  intro x hx
  exact commonCurveToIntegralGeneric_chart M E hE i (complexCurveToFamily_chartOpen_le i hx)

theorem frozenCurveToIntegral_secBaseChange_chart (i : Fin 2)
    (a : Family.AffineRing (integralParameters M E) i) :
    secBaseChange (curveStructure (K := Rloc ℤ) (integralParameters M E)) curveToK
        (frozenCurveToIntegral_chart M E hE i)
        (chartSecEquiv (K := Rloc ℤ) (integralParameters M E) i a) =
      curveChartSecEquiv i
        (Family.affineMapTo (integralParameters M E) (commonTraceToGeneric M E hE)
          genericParameters (commonTraceToGeneric_parameter M E hE) i a) := by
  have he := secBaseChange_comp_apply (curveStructure (K := Rloc ℤ) (integralParameters M E))
    (curveStructure (K := GenericField) genericParameters) curveToK
    (commonCurveToIntegralGeneric M E hE) complexCurveToFamily
    (commonCurveToIntegralGeneric_chart M E hE i) (complexCurveToFamily_chartOpen_le i)
    (frozenCurveToIntegral_chart M E hE i)
    (chartSecEquiv (K := Rloc ℤ) (integralParameters M E) i a)
  have hc := secBaseChange_chartSecEquiv (integralParameters M E) (commonTraceToGeneric M E hE)
    genericParameters (commonTraceToGeneric_parameter M E hE) (K := Rloc ℤ) (K' := GenericField) i a
  exact he.trans ((congrArg
    (secPullback complexCurveToFamily_curveToK (complexCurveToFamily_chartOpen_le i)) hc).trans
    (complexCurveToFamily_secPullback_chart i _))

theorem frozenCurveToIntegral_secBaseChange_overlap (x : Family.OverlapRing (integralParameters M E) 0) :
    secBaseChange (curveStructure (K := Rloc ℤ) (integralParameters M E)) curveToK
      (inf_le_inf (frozenCurveToIntegral_chart M E hE 0) (frozenCurveToIntegral_chart M E hE 1))
      (overlapSecEquiv (K := Rloc ℤ) (integralParameters M E) x) =
    curveOverlapSecEquiv (familyOverlapMapTo (integralParameters M E) (commonTraceToGeneric M E hE)
      genericParameters (commonTraceToGeneric_parameter M E hE) x) := by
  have he := secBaseChange_comp_apply (curveStructure (K := Rloc ℤ) (integralParameters M E))
    (curveStructure (K := GenericField) genericParameters) curveToK
    (commonCurveToIntegralGeneric M E hE) complexCurveToFamily
    (familyCurveMapTo_overlapOpen_le (integralParameters M E) (commonTraceToGeneric M E hE)
      genericParameters (commonTraceToGeneric_parameter M E hE)) complexCurveToFamily_overlapOpen_le
    (inf_le_inf (frozenCurveToIntegral_chart M E hE 0) (frozenCurveToIntegral_chart M E hE 1))
    (overlapSecEquiv (K := Rloc ℤ) (integralParameters M E) x)
  have hc := secBaseChange_overlapSecEquiv (integralParameters M E) (commonTraceToGeneric M E hE)
    genericParameters (commonTraceToGeneric_parameter M E hE) (K := Rloc ℤ) (K' := GenericField) x
  exact he.trans ((congrArg
    (secPullback complexCurveToFamily_curveToK complexCurveToFamily_overlapOpen_le) hc).trans
    (complexCurveToFamily_secPullback_overlap _))

theorem frozenCurveToIntegral_cover (j : Fin 60) :
    QcrTraceForm.curveJacobianCover.open_ j ≤
      (frozenCurveToIntegral M E hE) ⁻¹ᵁ
        (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
          localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ j := by
  have hfam : genericFamilyCover.open_ j ≤
      (commonCurveToIntegralGeneric M E hE) ⁻¹ᵁ
        (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
          localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ j := by
    change QcrCartierTheorem.curveJacobianOpen genericParameters genericF
      (curveCoverEquiv j).1 (curveCoverEquiv j).2 ≤ _
    rw [← smoothCoefficientToGeneric_localizedF M E hE]
    exact familyCurveMapTo_jacobianOpen_le (integralParameters M E) (commonTraceToGeneric M E hE)
      genericParameters (commonTraceToGeneric_parameter M E hE) (smoothCoefficientToGeneric M E hE)
      (smoothCoefficientToGeneric_compat M E hE)
      (localizedF ℤ) _ _
  intro x hx
  exact hfam (complexCurveToFamily_jacobianOpen (curveCoverEquiv j).1 (curveCoverEquiv j).2 hx)

private theorem overlapInter_preimage_le {X Y : Scheme.{0}} (g : Y ⟶ X)
    {m q : ℕ} {V : Fin m → Y.Opens} {W : Fin m → X.Opens}
    (hVW : ∀ i, V i ≤ g ⁻¹ᵁ W i) (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ g ⁻¹ᵁ opensInter W α := by
  intro x hx
  exact (mem_opensInter W α (g.base x)).mpr
    (fun k ↦ hVW (α k) (opensInter_le V α k hx))

theorem commonIntegralCocycle_generic_baseChange (a : Fin 33) :
    cechBaseChange (smoothCoefficientToGeneric M E hE) (frozenCurveToIntegral_structure M E hE)
      (frozenCurveToIntegral_cover M E hE) 3 1
      (QcrCartierTheorem.pullbackGammaOf (integralParameters M E) (localizedF ℤ)
        localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
        (orbitPoly (Rloc ℤ) (B6 a))) = QcrTraceForm.pullbackGamma a := by
  funext α
  let t := integralParameters M E
  let F := localizedF ℤ
  let P := orbitPoly (Rloc ℤ) (B6 a)
  let ψ := smoothCoefficientToGeneric M E hE
  let hF := localizedF_homogeneous (R := ℤ)
  let hF' := QcrTraceForm.genericF_homogeneous
  let hFF := smoothCoefficientToGeneric_localizedF M E hE
  let g := frozenCurveToIntegral M E hE
  let hg := frozenCurveToIntegral_structure M E hE
  let Wt : Fin 60 → (Family.curveScheme t).Opens :=
    (QcrCartierTheorem.curveJacobianCover t F hF localizedF_smooth
    (integralEquation_mem M E)).open_
  let Ws : Fin 60 → genericCurveScheme.Opens := QcrTraceForm.curveJacobianCover.open_
  let hVW : ∀ j : Fin 60, Ws j ≤ g ⁻¹ᵁ Wt j := frozenCurveToIntegral_cover M E hE
  let ia := (curveCoverEquiv (α 0)).2
  let jb := (curveCoverEquiv (α 1)).2
  let pt := QcrCartierTheorem.curvePairPoint t F hF localizedF_smooth (integralEquation_mem M E) α
  let ps := QcrTraceForm.curvePairPoint α
  let bc := secBaseChange (curveStructure (K := Rloc ℤ) t) curveToK
    (overlapInter_preimage_le g hVW α)
  have hbc_alg := secBaseChange_algebraMap ψ hg (overlapInter_preimage_le g hVW α)
  have hcoord (k : Fin 6) : bc (pt.coord k) = ps.coord k := by
    have hres := RingHom.congr_fun (secRes_comp_secBaseChange
      (sX := curveStructure (K := Rloc ℤ) t) (sX' := curveToK)
      ((opensInter_le Wt α 0).trans (QcrCartierTheorem.curveJacobianOpen_le t F _ _))
      ((opensInter_le Ws α 0).trans (curveJacobianOpenPair_le _ _))
      (overlapInter_preimage_le g hVW α)
      (frozenCurveToIntegral_chart M E hE (curveCoverEquiv (α 0)).1))
      (QcrCartierTheorem.curveCoordSec (K := Rloc ℤ) t (curveCoverEquiv (α 0)).1 k)
    change ((secBaseChange (curveStructure (K := Rloc ℤ) t) curveToK
        (overlapInter_preimage_le g hVW α)).comp
      (secRes (curveStructure (K := Rloc ℤ) t)
        ((opensInter_le Wt α 0).trans (QcrCartierTheorem.curveJacobianOpen_le t F _ _))).toRingHom) _ = _
    let c := (curveCoverEquiv (α 0)).1
    have hm := frozenCurveToIntegral_secBaseChange_chart M E hE c
      (Family.quotient t c (MvPolynomial.X k))
    have hq := (Family.affineMapTo_quotient t (commonTraceToGeneric M E hE) genericParameters
      (commonTraceToGeneric_parameter M E hE) c (MvPolynomial.X k)).trans
      (congrArg (Family.quotient genericParameters c)
        (MvPolynomial.map_X (commonTraceToGeneric M E hE) k))
    have hc := hm.trans (congrArg (curveChartSecEquiv c) hq)
    exact hres.symm.trans (congrArg
      (secRes curveToK ((opensInter_le Ws α 0).trans (curveJacobianOpenPair_le _ _))) hc)
  have hsq := pairPoint_overlapMap_baseChange ψ F genericF hFF ia jb pt ps hF hF'
    bc hbc_alg hcoord
  have hcomm := QcrCartierLift.deRhamBaseChange_comp_deRhamMap ψ
    (QcrCartierLift.overlapBaseChange ψ F genericF hFF ia jb)
    (QcrCartierLift.overlapBaseChange_algebraMap ψ F genericF hFF ia jb)
    bc hbc_alg (pt.overlapMap hF) (ps.overlapMap hF') hsq 3 (gamma F P ia jb)
  exact hcomm.trans (congrArg (deRhamMap (ps.overlapMap hF') 3)
    (QcrCartierLift.gamma_baseChange ψ F P genericF (orbitPoly GenericField (B6 a))
      hFF (by rw [orbitPoly_map]) ia jb))

theorem concreteTraceForm_eq_commonIntegral_residue (a : Fin 33) :
    concreteTraceForm a = concreteCurveResidue.residue
      (deRhamSecBaseChange (smoothCoefficientToGeneric M E hE)
        (frozenCurveToIntegral_structure M E hE)
        (inf_le_inf (frozenCurveToIntegral_chart M E hE 0)
          (frozenCurveToIntegral_chart M E hE 1)) 3 (commonIntegralLift M E a).θ₀inf) :=
  QcrCartierTraceEq.mapH_specialization_of_lift (smoothCoefficientToGeneric M E hE)
    (frozenCurveToIntegral_structure M E hE) curveOpen0_isAffine curveOpen1_isAffine
    QcrTraceForm.curveJacobianCover (frozenCurveToIntegral_chart M E hE 0)
    (frozenCurveToIntegral_chart M E hE 1) (frozenCurveToIntegral_cover M E hE)
    (commonIntegralLift M E a) (QcrTraceForm.pullbackGamma a) (pullbackGamma_closed a)
    (commonIntegralCocycle_generic_baseChange M E hE a) concreteCurveResidue

end ComplexJacobianComparison

theorem finiteAlgebraDiffTrace_algEquiv
    {K F A B : Type} [CommRing K] [CommRing F] [CommRing A] [CommRing B]
    [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A]
    [Algebra K B] [Algebra F B] [IsScalarTower K F B]
    [Algebra.FormallyEtale F A] [Algebra.FormallyEtale F B]
    (e : A ≃ₐ[F] B) (r : ℕ) (ω : deRhamModule K A r) :
    finiteAlgebraDiffTrace K F B r (deRhamMap (e.restrictScalars K).toAlgHom r ω) =
      finiteAlgebraDiffTrace K F A r ω := by
  have hmap : (e.restrictScalars K).toAlgHom.comp (IsScalarTower.toAlgHom K F A) =
      IsScalarTower.toAlgHom K F B := by
    ext x
    exact e.commutes x
  have hm (η : deRhamModule K F r) := congrArg (fun f : F →ₐ[K] B ↦ deRhamMap f r η) hmap
  simp only [deRhamMap_comp, LinearMap.comp_apply] at hm
  obtain ⟨z, rfl⟩ := (deRhamModuleBaseChange K F A r).surjective ω
  induction z using TensorProduct.inductionOn with
  | tmul a η =>
    rw [deRhamModuleBaseChange_tmul, deRhamMap_smul, hm,
      finiteAlgebraDiffTrace_smul_map, finiteAlgebraDiffTrace_smul_map]
    change Algebra.trace F B (e a) • η = _
    rw [Algebra.trace_eq_of_algEquiv e]
  | add x y hx hy => simp only [map_add, hx, hy]

section ComplexFiberComparison

abbrev ComplexFiber := RatFunc PfaffianField ⊗[Polynomial PfaffianField]
  Family.AffineRing genericParameters 0

local instance : Algebra GenericField curveFiberAlgebra :=
  ((algebraMap (RatFunc PfaffianField) curveFiberAlgebra).comp
    (algebraMap GenericField (RatFunc PfaffianField))).toAlgebra

local instance : IsScalarTower GenericField (RatFunc PfaffianField) curveFiberAlgebra :=
  IsScalarTower.of_algebraMap_eq (R := GenericField) (S := RatFunc PfaffianField)
    (A := curveFiberAlgebra) fun _ ↦ rfl

local instance : IsReduced curveFiberAlgebra := QcrSeedTraceFinal.curveFiberAlgebra_isReduced

local instance : Algebra.Etale (RatFunc PfaffianField) curveFiberAlgebra :=
  etale_of_finite_reduced_charZero (RatFunc PfaffianField) curveFiberAlgebra

local instance complexOldPushout : Algebra.IsPushout (Polynomial PfaffianField)
    (RatFunc PfaffianField) curveAffineRing0 curveFiberAlgebra := by
  have hloc : IsLocalization (R := curveAffineRing0) curveFiberSubmonoid curveFiberAlgebra := inferInstance
  have hi : Algebra.IsPushout (Polynomial PfaffianField) curveAffineRing0
      (RatFunc PfaffianField) curveFiberAlgebra :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors (Polynomial PfaffianField))
      (RatFunc PfaffianField)).mp hloc
  have : Algebra.IsPushout (Polynomial PfaffianField) (RatFunc PfaffianField)
      curveAffineRing0 curveFiberAlgebra := Algebra.IsPushout.symm hi
  exact Algebra.IsPushout.symm hi

def complexFiberEquivOld : ComplexFiber ≃ₐ[RatFunc PfaffianField] curveFiberAlgebra :=
  Algebra.IsPushout.equiv (Polynomial PfaffianField) (RatFunc PfaffianField)
    curveAffineRing0 curveFiberAlgebra

theorem complexFiberEquivOld_overlap (x : Family.OverlapRing genericParameters 0) :
    complexFiberEquivOld (familyOverlapToRationalFiber genericParameters x) =
      curveOverlapToFiberRing x := by
  have he : complexFiberEquivOld.toRingHom.comp (familyOverlapToRationalFiber genericParameters) =
      curveOverlapToFiberRing := by
    apply IsLocalization.ringHom_ext (.powers (Family.coordinate genericParameters 0))
    apply RingHom.ext
    intro a
    change complexFiberEquivOld (familyOverlapToRationalFiber genericParameters
      (Family.localize genericParameters 0 a)) = curveOverlapToFiberRing (curveOverlapMap0 a)
    have h1 := familyOverlapToRationalFiber_localize genericParameters a
    have h2 := curveOverlapToFiberRing_map0 a
    have h3 : complexFiberEquivOld ((1 : RatFunc PfaffianField) ⊗ₜ[Polynomial PfaffianField] a) =
        curveAffine0ToFiber a := by
      have he0 := Algebra.IsPushout.equiv_tmul (Polynomial PfaffianField) (RatFunc PfaffianField)
        curveAffineRing0 curveFiberAlgebra (1 : RatFunc PfaffianField) a
      simp only [map_one, one_mul] at he0
      exact he0
    exact (congrArg complexFiberEquivOld h1).trans (h3.trans h2.symm)
  exact RingHom.congr_fun he x

def oldComponentMap (m : QcrSeedTraceTheorem.ConcretePrime) :
    curveFiberAlgebra →ₐ[GenericField] QcrSeedTraceTheorem.Component m where
  __ := QcrSeedTraceTheorem.componentQuotient m
  commutes' _ := rfl

theorem oldFiberDiffTrace_eq_component_sum (ω : deRhamModule GenericField curveFiberAlgebra 3) :
    (∑ m : QcrSeedTraceTheorem.ConcretePrime,
      finiteDiffTrace GenericField (RatFunc PfaffianField) (QcrSeedTraceTheorem.Component m) 3
        (deRhamMap (oldComponentMap m) 3 ω)) =
      finiteAlgebraDiffTrace GenericField (RatFunc PfaffianField) curveFiberAlgebra 3 ω := by
  have hmaps (m : QcrSeedTraceTheorem.ConcretePrime)
      (η : deRhamModule GenericField (RatFunc PfaffianField) 3) :
      deRhamMap (oldComponentMap m) 3
        (deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) curveFiberAlgebra) 3 η) =
      deRhamMap (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField)
        (QcrSeedTraceTheorem.Component m)) 3 η := by
    have hm : (oldComponentMap m).comp
        (IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField) curveFiberAlgebra) =
        IsScalarTower.toAlgHom GenericField (RatFunc PfaffianField)
          (QcrSeedTraceTheorem.Component m) := by ext x; rfl
    simpa only [deRhamMap_comp, LinearMap.comp_apply] using
      congrArg (fun f ↦ deRhamMap f 3 η) hm
  obtain ⟨z, rfl⟩ := (deRhamModuleBaseChange GenericField (RatFunc PfaffianField) curveFiberAlgebra 3).surjective ω
  induction z using TensorProduct.inductionOn with
  | tmul a η =>
    simp only [deRhamModuleBaseChange_tmul, deRhamMap_smul, hmaps,
      finiteDiffTrace_smul_map, finiteAlgebraDiffTrace_smul_map]
    rw [← Finset.sum_smul]
    change (∑ m : QcrSeedTraceTheorem.ConcretePrime,
      Algebra.trace (RatFunc PfaffianField) (QcrSeedTraceTheorem.Component m)
        (QcrSeedTraceTheorem.componentQuotient m a)) • η = _
    rw [QcrSeedTraceTheorem.component_trace_sum]
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

local instance : Algebra.Etale (RatFunc PfaffianField) ComplexFiber := complexProjectionFiber_etale

local instance : Algebra GenericField curveOverlapRing := curveOverlapAlgK

def frozenOverlapToRationalFiber : curveOverlapRing →ₐ[GenericField] ComplexFiber where
  __ := familyOverlapToRationalFiber genericParameters
  commutes' z := familyOverlapToRationalFiber_scalar genericParameters z

def frozenRationalFiberMap : Sec curveToK (curveOpen0 ⊓ curveOpen1) →ₐ[GenericField] ComplexFiber :=
  frozenOverlapToRationalFiber.comp curveOverlapSecEquiv.symm.toAlgHom

theorem concreteCurveResidue_eq_finiteTrace (θ : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    concreteCurveResidue.residue θ = projectionResidue GenericField PfaffianField pfaffianKaehlerBasis
      (finiteAlgebraDiffTrace GenericField (RatFunc PfaffianField) ComplexFiber 3
        (deRhamMap (K := GenericField) (B := ComplexFiber) frozenRationalFiberMap 3 θ)) := by
  let fOld := (complexFiberEquivOld.restrictScalars GenericField).toAlgHom.comp frozenRationalFiberMap
  have hm (m : QcrSeedTraceTheorem.ConcretePrime) : (oldComponentMap m).comp fOld =
      (QcrSeedTraceTheorem.componentData m).generic := by
    apply AlgHom.ext
    intro x
    change QcrSeedTraceTheorem.componentQuotient m
        (complexFiberEquivOld (familyOverlapToRationalFiber genericParameters (curveOverlapSecEquiv.symm x))) =
      QcrSeedTraceTheorem.componentQuotient m (curveOverlapToFiberRing (curveOverlapSecEquiv.symm x))
    exact congrArg (QcrSeedTraceTheorem.componentQuotient m) (complexFiberEquivOld_overlap _)
  have hmaps (m : QcrSeedTraceTheorem.ConcretePrime) :
      deRhamMap (oldComponentMap m) 3 (deRhamMap fOld 3 θ) =
      deRhamMap (QcrSeedTraceTheorem.componentData m).generic 3 θ := by
    simpa only [deRhamMap_comp, LinearMap.comp_apply] using
      congrArg (fun f ↦ deRhamMap f 3 θ) (hm m)
  have hs := oldFiberDiffTrace_eq_component_sum (deRhamMap fOld 3 θ)
  simp only [hmaps] at hs
  have ht := finiteAlgebraDiffTrace_algEquiv (K := GenericField) (F := RatFunc PfaffianField)
    (A := ComplexFiber) (B := curveFiberAlgebra) complexFiberEquivOld 3 (deRhamMap (K := GenericField) (B := ComplexFiber) frozenRationalFiberMap 3 θ)
  have hmθ := congrArg (fun l : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3 →ₗ[GenericField]
      deRhamModule GenericField curveFiberAlgebra 3 ↦ l θ)
    (deRhamMap_comp (K := GenericField) (A := Sec curveToK (curveOpen0 ⊓ curveOpen1))
      (B := ComplexFiber) (C := curveFiberAlgebra)
      (complexFiberEquivOld.restrictScalars GenericField).toAlgHom frozenRationalFiberMap 3)
  have heq := hs.trans ((congrArg
    (finiteAlgebraDiffTrace GenericField (RatFunc PfaffianField) curveFiberAlgebra 3) hmθ).trans ht)
  have hp (ω : deRhamModule GenericField (RatFunc PfaffianField) 3) :
      (ratFuncExpand ω).coeff (-1) = projectionResidue GenericField PfaffianField pfaffianKaehlerBasis ω := by
    rw [projectionResidue_eq_coeff, projectionRatFuncExpand_eq_ratFuncExpand]
    rfl
  exact (QcrSeedTraceTheorem.concreteCurveResidue_eq_trace_sum θ).trans
    ((congrArg (fun ω : deRhamModule GenericField (RatFunc PfaffianField) 3 ↦
      (ratFuncExpand ω).coeff (-1)) heq).trans (hp _))

theorem integralLaurentResidueCoefficient_generic
    (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ) (hE : E ≠ 0)
    (h : Polynomial (CommonTraceRing M E)) (hu : IsUnit (h.coeff h.natTrailingDegree))
    [Module.Free (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]
    [Module.Finite (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]
    [Algebra.Etale (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)] (a : Fin 33) :
    commonTraceToGeneric M E hE (integralLaurentResidueCoefficient M E h hu a) = concreteTraceCoeff a := by
  let t := integralParameters M E
  let f := commonTraceToGeneric M E hE
  let : Algebra (CommonTraceRing M E) PfaffianField := f.toAlgebra
  let ψ := smoothCoefficientToGeneric M E hE
  have hf := smoothCoefficientToGeneric_compat M E hE
  let hs := commonTraceToGeneric_parameter M E hE
  let gA := projectionAlgebraToFiberTo h hu t genericParameters hs
  let hA := commonProjectionAlgebra_scalar M E h hu ψ hf genericParameters hs
  let hO : curveOpen0 ⊓ curveOpen1 ≤ (frozenCurveToIntegral M E hE) ⁻¹ᵁ
      (Family.chartOpen t 0 ⊓ Family.chartOpen t 1) :=
    inf_le_inf (frozenCurveToIntegral_chart M E hE 0) (frozenCurveToIntegral_chart M E hE 1)
  let sbc := secBaseChange (g := frozenCurveToIntegral M E hE)
    (curveStructure (K := Rloc ℤ) t) curveToK hO
  have hdiff : QcrCartierLift.deRhamBaseChange ψ gA hA 3 (integralProjectionOverlap M E h a) =
      deRhamMap (K := GenericField) (B := ComplexFiber) frozenRationalFiberMap 3
        (deRhamSecBaseChange ψ (frozenCurveToIntegral_structure M E hE) hO 3
          (commonIntegralLift M E a).θ₀inf) := by
    unfold integralProjectionOverlap
    dsimp only [deRhamSecBaseChange, frozenRationalFiberMap]
    exact deRhamBaseChange_conjugate ψ sbc
        (secBaseChange_algebraMap ψ (frozenCurveToIntegral_structure M E hE) hO) gA hA
        (overlapSecEquiv (K := Rloc ℤ) t) curveOverlapSecEquiv
        (familyOverlapMapTo t f genericParameters hs)
        ((projectionOverlapAlgHom t h).restrictScalars (Rloc ℤ)) frozenOverlapToRationalFiber
        (frozenCurveToIntegral_secBaseChange_overlap M E hE)
        (projectionAlgebraToFiberTo_overlap t h hu genericParameters hs) 3 (commonIntegralLift M E a).θ₀inf
  have hb (j : Fin 2) : pfaffianKaehlerBasis j =
      KaehlerDifferential.D GenericField PfaffianField (f (t (Fin.natAdd 40 j))) := by
    rw [commonTraceToGeneric_parameter]
    exact pfaffianKaehlerBasis_apply j
  have hc := commonProjectionFiber_residue M E h hu ψ hf genericParameters hs pfaffianKaehlerBasis hb a
  have hΩ : concreteTraceForm a = f (integralLaurentResidueCoefficient M E h hu a) • pfaffianTopForm := by
    refine (concreteTraceForm_eq_commonIntegral_residue M E hE a).trans
      ((concreteCurveResidue_eq_finiteTrace _).trans ?_)
    have hp := congrArg (fun w : deRhamModule GenericField ComplexFiber 3 ↦
      projectionResidue GenericField PfaffianField pfaffianKaehlerBasis
        (finiteAlgebraDiffTrace GenericField (RatFunc PfaffianField) ComplexFiber 3 w)) hdiff
    exact hp.symm.trans hc
  have he := congrArg pfaffianTopCoord hΩ
  simp only [map_smul, pfaffianTopCoord_topForm, smul_eq_mul, mul_one] at he
  exact he.symm

end ComplexFiberComparison

section ModPResidueComparison

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
variable (h : Polynomial (CommonTraceRing M E)) (hu : IsUnit (h.coeff h.natTrailingDegree))
variable [Module.Free (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]
variable [Module.Finite (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]
variable [Algebra.Etale (ProjectionLine h) (ProjectionAlgebra (integralParameters M E) h)]

theorem commonIntegralResidue_modP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) (M.Δ * curveDenominator E) ≠ 0)
    (a : Fin 33) :
    overlapResidueModP p
      (deRhamSecBaseChange (smoothCoefficientToModP M E p hΔp)
        (commonCurveToIntegralModP_structure M E p hΔp)
        (inf_le_inf (commonCurveToIntegralModP_chart M E p hΔp 0)
          (commonCurveToIntegralModP_chart M E p hΔp 1)) 3 (commonIntegralLift M E a).θ₀inf) =
      spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp
        (integralLaurentResidueCoefficient M E h hu a) • pfaffianTopFormModP p := by
  let f := spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp
  let : Algebra (CommonTraceRing M E) (PfaffianFieldModP p) := f.toAlgebra
  let ψ := smoothCoefficientToModP M E p hΔp
  have hf := coefficientSpecialization_compat M E f (integralCoefficientToModP p)
    (commonTraceToModP_coefficient M E p hΔp)
  have hb (j : Fin 2) : pfaffianKaehlerBasisModP p j =
      KaehlerDifferential.D (GenericFieldModP p) (PfaffianFieldModP p)
        (f (integralParameters M E (Fin.natAdd 40 j))) := by
    rw [commonTraceToModP_parameter]
    exact pfaffianKaehlerBasisModP_apply p j
  have hc := commonProjectionFiber_residue M E h hu ψ hf (parametersModP p)
    (commonTraceToModP_parameter M E p hΔp) (pfaffianKaehlerBasisModP p) hb a
  have hd := commonProjectionOverlap_specialization M E h hu ψ hf (parametersModP p)
    (commonTraceToModP_parameter M E p hΔp) a
  exact (congrArg (fun ω : deRhamModule (GenericFieldModP p) (CurveFiberModP p) 3 ↦
    projectionResidue (GenericFieldModP p) (PfaffianFieldModP p) (pfaffianKaehlerBasisModP p)
      (finiteAlgebraDiffTrace (GenericFieldModP p) (RatFunc (PfaffianFieldModP p))
        (CurveFiberModP p) 3 ω)) hd).symm.trans hc

end ModPResidueComparison

theorem exists_geometricTraceModP_eq_traceFormModP :
    ∃ N₁ : ℤ, N₁ ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime]
        [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
        [Algebra.Etale (RatFunc (QcrTraceForm.PfaffianFieldModP p))
          (QcrCartierCurveModP.CurveFiberModP p)]
        (h6 : (6 : ZMod p) ≠ 0)
        (hres : ¬ (p : ℤ) ∣ QcrCartierSealed.ordinaryResidueBadInteger)
        (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p))
          QcrSeedTraceTheorem.concreteSpreadModel.Δ ≠ 0),
        ¬ (p : ℤ) ∣ N₁ → ∀ a : Fin 33,
          QcrCartierTheorem.geometricTraceModP p h6 hres a =
            QcrSeedTraceTheorem.concreteSpreadModel.traceFormModP p hΔp a := by
  let M := QcrSeedTraceTheorem.concreteSpreadModel
  obtain ⟨E, hE, h, hu, hfree, hfinite, hetale⟩ := exists_common_finite_etale_projection M
  let D := curveDenominator E
  have hD : D ≠ 0 := curveDenominator_ne_zero E hE
  let c := integralLaurentResidueCoefficient M E h hu
  have hc (a : Fin 33) : spreadTraceToField (M.Δ * D) (mul_ne_zero M.Δ_ne_zero hD) (c a) =
      concreteTraceCoeff a := by
    simpa only [commonTraceToGeneric] using integralLaurentResidueCoefficient_generic M E hE h hu a
  have hresult := QcrCartierTraceEq.exists_geometricTraceModP_eq_traceFormModP_of_integral_comparison
    M D hD c hc (by
      intro p _ _ _ h6 hres _ hΔDp a
      obtain ⟨L⟩ := exists_twoOpen_overlap_form (curveToKModP p)
        (Family.chartOpen_isAffine (parametersModP p) 0)
        (Family.chartOpen_isAffine (parametersModP p) 1)
        (QcrCartierTheorem.curveJacobianCoverModP p h6).open_
        (QcrCartierTheorem.curveJacobianCoverModP p h6).isAffine
        (QcrCartierTheorem.curveJacobianCoverModP p h6).covers 3
        (QcrCartierTheorem.pullbackGammaModP p h6 a) (QcrCartierTheorem.pullbackGammaModP_closed p h6 a)
      refine ⟨L, ?_⟩
      exact (QcrCartierTraceEq.geometricTraceModP_eq_residue_of_lift p h6 hres a L).symm.trans
        ((geometricTraceModP_eq_commonIntegral_residue M E p hΔDp h6 hres a).trans
          (commonIntegralResidue_modP M E h hu p hΔDp a)))
  exact hresult

end QcrCartierTraceEqClose

end

end
