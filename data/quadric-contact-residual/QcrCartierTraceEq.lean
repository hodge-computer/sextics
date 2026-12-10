import Proposal.QcrCartierNonexactComplete
import Proposal.QcrSeedTraceTheorem

/-!
# Base change comparisons for the geometric trace

The geometric trace can be computed from any two-open lift of the original
Griffiths cocycle. Thus a lift constructed over an integral base can be used
directly after specialization, independently of the chosen closed lift.

The unconditional comparison still requires the common integral overlap and
its trace coordinate. The final theorem below states those remaining inputs
explicitly and handles coefficient uniqueness and uniform prime avoidance.
-/

set_option autoImplicit false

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
