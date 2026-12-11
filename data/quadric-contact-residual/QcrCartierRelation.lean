import Proposal.QcrCartierNonexactComplete
import HodgeComputer.Constructions.CechDeRham.CartierTrace

/-!
# Descent, section transport, and local interfaces for the twisted curve Cartier relation

Consolidated Track-D Cartier relation chain combining:
- `QcrCartierRelation`: twisted frame cochains, Frobenius base change, and
  `exists_cartierMatrix_twistedTraceRelation`;
- `QcrCartierRelationFinal`: intrinsic pulled Cartier cochain and
  `cartierMatrix_geometricRelation_of_trace_comparison`;
- `QcrCartierRelationClose`: section transport `curveFrobeniusSectionHomModP` and
  realization of the intrinsic pulled Cartier cochain;
- `QcrCartierRelationSeal`: local inverse Cartier `cartierOfBijective` and
  `trace_comparison_of_overlap_cartier`;
- `QcrCartierRelationFinish`: `cartierOfBijective_eq_etaleCartier` and
  `closedCartierOfBijective` with restriction naturality.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierRelation

open QcrCartierNonexactComplete QcrCartierNonexactGlue QcrCartierNonexactSealed
open QcrCartierNonexactFinal QcrCartierTheorem QcrCartierSealed QcrCartierFinal
open QcrCartierCurveModP QcrCartierLift QcrEtaleCharts QcrHodgeFrame QcrMonomials
open QcrCurveIncidence QcrPfaffianFamily HodgeComputer.CechDeRham
open QcrTraceForm
open AlgebraicGeometry CategoryTheory
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
variable (h6 : (6 : ZMod p) ≠ 0)

local notation "Kp" => GenericFieldModP p
local notation "tf" => parametersFrobModP p
local notation "sF" => curveToKFrobModP p
local notation "VF" => twistedCurveJacobianCoverModP p h6

/-- The actual twisted curve cocycle belonging to one frame numerator. -/
def twistedFrameCochain (a : Fin 33) : cechObj sF (VF).open_ 3 1 :=
  twistedCurveThreeCochainPullbackModP p h6
    (frameCochain (frobPoly p (genericFModP p)) a)

theorem twistedFrameCochain_closed (a : Fin 33) :
    cechDiff sF (VF).open_ 3 1 (twistedFrameCochain p h6 a) = 0 :=
  pullbackGammaOf_closed tf (frobPoly p (genericFModP p))
    (frobPoly_homogeneous p (genericFModP_homogeneous p))
    (frobPoly_smoothWitness p (genericFModP_smooth p h6))
    (twistedGenericFModP_mem_incidence p) (orbitPoly Kp (B6 a))
    (numeratorSector_homogeneous _ (frameNumerator_sector a))

/-- The frame class in coherent Čech cohomology of the actual twisted curve. -/
def twistedFrameClass (a : Fin 33) : H_cech sF (VF) 3 1 :=
  (cechFormComplex sF (VF) 3).mkH 1 (twistedFrameCochain p h6 a)
    (twistedFrameCochain_closed p h6 a)

/-- The matrix coboundary also proves that its Cartier cochain is a cocycle. -/
theorem twistedCochain_closed_of_coboundary
    (C : Matrix (Fin 33) (Fin 33) Kp) (a : Fin 33)
    (c : cechObj sF (VF).open_ 3 1) (ξ : cechObj sF (VF).open_ 3 0)
    (hξ : cechDiff sF (VF).open_ 3 0 ξ =
      c - ∑ b, C b a • twistedFrameCochain p h6 b) :
    cechDiff sF (VF).open_ 3 1 c = 0 := by
  have hs : cechDiff sF (VF).open_ 3 1
      (∑ b, C b a • twistedFrameCochain p h6 b) = 0 := by
    simp only [map_sum, map_smul, twistedFrameCochain_closed, smul_zero,
      Finset.sum_const_zero]
  have h := congrArg (cechDiff sF (VF).open_ 3 1) hξ
  simpa only [map_sub, hs, sub_zero, LinearMap.zero_apply] using
    ((LinearMap.congr_fun (cechDiff_comp_cechDiff sF (VF).open_ 3 0) ξ).symm.trans h).symm

/-- A curve Cartier cochain whose difference from a matrix column is a boundary
has the indicated twisted two-open residue. -/
theorem twistedResidue_matrix_of_coboundary
    [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
    (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
    (C : Matrix (Fin 33) (Fin 33) Kp) (a : Fin 33)
    (c : cechObj sF (VF).open_ 3 1)
    (hc : cechDiff sF (VF).open_ 3 1 c = 0)
    (ξ : cechObj sF (VF).open_ 3 0)
    (hξ : cechDiff sF (VF).open_ 3 0 ξ =
      c - ∑ b, C b a • twistedFrameCochain p h6 b) :
    (twistedTwoOpenResidueModP p hres).mapH
        (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1) (VF)
        ((cechFormComplex sF (VF) 3).mkH 1 c hc) =
      ∑ b, C b a • (twistedTwoOpenResidueModP p hres).mapH
        (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1) (VF)
        (twistedFrameClass p h6 b) := by
  let z : Fin 33 → (cechFormComplex sF (VF) 3).cycles 1 :=
    fun b ↦ ⟨twistedFrameCochain p h6 b, twistedFrameCochain_closed p h6 b⟩
  have hz : (∑ b, C b a • z b).val = ∑ b, C b a • twistedFrameCochain p h6 b := by
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, z]
    rfl
  have hclass : (cechFormComplex sF (VF) 3).mkH 1 c hc =
      ((cechFormComplex sF (VF) 3).boundariesInCycles 1).mkQ (∑ b, C b a • z b) :=
    ((cechFormComplex sF (VF) 3).mkH_eq_mkH_iff 1 _ _ _ _).mpr
      (((cechFormComplex sF (VF) 3).mem_boundaries_succ_iff 0 _).mpr
        ⟨ξ, hξ.trans (congrArg (fun y ↦ c - y) hz.symm)⟩)
  simpa only [map_sum, map_smul, z, twistedFrameClass, KComplex.mkH,
    Submodule.mkQ_apply] using
    congrArg ((twistedTwoOpenResidueModP p hres).mapH
      (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1) (VF)) hclass

local notation "tp" => parametersModP p
local notation "Lp" => PfaffianFieldModP p
local notation "sC" => curveToKModP p
local notation "VC" => curveJacobianCoverModP p h6

theorem parametersFrobModP_spec (j : Fin 42) :
    FrobTwist.includeLeft Kp p Lp (tp j) = tf j := rfl

/-- Projection from the actual Frobenius base change to the ordinary curve. -/
def curveFrobeniusMapModP : Family.curveScheme tf ⟶ Family.curveScheme tp :=
  familyCurveMapTo tp (FrobTwist.includeLeft Kp p Lp) tf (parametersFrobModP_spec p)

theorem curveFrobeniusMapModP_structure :
    curveFrobeniusMapModP p ≫ sC =
      sF ≫ Spec.map (CommRingCat.ofHom (frobenius Kp p)) :=
  familyCurveMapTo_curveStructure tp (FrobTwist.includeLeft Kp p Lp) tf (parametersFrobModP_spec p)
    (frobenius Kp p) (FrobTwist.includeLeft_algebraMap Kp p Lp)

theorem curveFrobeniusMapModP_chartOpen_le (i : Fin 2) :
    Family.chartOpen tf i ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ Family.chartOpen tp i :=
  familyCurveMapTo_chartOpen_le tp (FrobTwist.includeLeft Kp p Lp) tf (parametersFrobModP_spec p) i

theorem curveFrobeniusMapModP_cover_le (i : Fin 60) :
    (VF).open_ i ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ (VC).open_ i :=
  familyCurveMapTo_jacobianOpen_le tp (FrobTwist.includeLeft Kp p Lp) tf (parametersFrobModP_spec p)
    (frobenius Kp p) (FrobTwist.includeLeft_algebraMap Kp p Lp) (genericFModP p) _ _

/-- Scalar Frobenius base change on the chosen curve covers. -/
def curveFrobeniusCochainMapModP (r q : ℕ) :
    cechObj sC (VC).open_ r q →ₛₗ[frobenius Kp p] cechObj sF (VF).open_ r q :=
  cechBaseChange (frobenius Kp p) (curveFrobeniusMapModP_structure p)
    (curveFrobeniusMapModP_cover_le p h6) r q

theorem curveFrobeniusCochainMapModP_gamma (a : Fin 33) :
    curveFrobeniusCochainMapModP p h6 3 1 (pullbackGammaModP p h6 a) =
      twistedFrameCochain p h6 a := by
  have h :=
    cechBaseChange_pullbackGammaOf tp (FrobTwist.includeLeft Kp p Lp) tf (parametersFrobModP_spec p)
      (frobenius Kp p) (FrobTwist.includeLeft_algebraMap Kp p Lp)
      (genericFModP p) (orbitPoly Kp (B6 a)) (genericFModP_homogeneous p)
      (genericFModP_smooth p h6) (genericFModP_mem_incidence p)
      (frobPoly_homogeneous p (genericFModP_homogeneous p))
      (frobPoly_smoothWitness p (genericFModP_smooth p h6))
      (twistedGenericFModP_mem_incidence p)
  rw [QcrCartierLift.map_orbitPoly] at h
  exact h

theorem familyOverlapMapTo_frobenius :
    familyOverlapMapTo tp (FrobTwist.includeLeft Kp p Lp) tf (parametersFrobModP_spec p) =
      (curveOverlapFrobeniusEquiv Kp p Lp tp 0).toRingHom.comp
        (FrobTwist.includeLeft Kp p (Family.OverlapRing tp 0)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Family.coordinate tp 0))
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun P ↦ ?_
  change familyOverlapMapTo tp (FrobTwist.includeLeft Kp p Lp) tf (parametersFrobModP_spec p)
      (Family.localize tp 0 (Family.quotient tp 0 P)) =
    curveOverlapFrobeniusEquiv Kp p Lp tp 0
      (FrobTwist.includeLeft Kp p (Family.OverlapRing tp 0)
        (Family.localize tp 0 (Family.quotient tp 0 P)))
  rw [familyOverlapMapTo_localize, Family.affineMapTo_quotient,
    curveOverlapFrobeniusEquiv_localize, curveAffineFrobeniusEquiv_includeLeft]
  rfl

theorem curveFrobeniusMapModP_overlap (x : Family.OverlapRing tp 0) :
    secBaseChange sC sF
        (inf_le_inf (curveFrobeniusMapModP_chartOpen_le p 0)
          (curveFrobeniusMapModP_chartOpen_le p 1)) (reducedOverlapSecEquiv p x) =
      frobeniusOverlapRingSecEquiv p
        (FrobTwist.includeLeft Kp p (Family.OverlapRing tp 0) x) :=
  (secBaseChange_overlapSecEquiv tp (FrobTwist.includeLeft Kp p Lp) tf
    (parametersFrobModP_spec p) x).trans
      (congrArg (overlapSecEquiv (K := Kp) tf)
        (RingHom.congr_fun (familyOverlapMapTo_frobenius p) x))

theorem curveFrobeniusOverlapFormMapModP (r : ℕ)
    (ω : deRhamSec sC (Family.chartOpen tp 0 ⊓ Family.chartOpen tp 1) r) :
    deRhamSecBaseChange (frobenius Kp p) (curveFrobeniusMapModP_structure p)
        (inf_le_inf (curveFrobeniusMapModP_chartOpen_le p 0)
          (curveFrobeniusMapModP_chartOpen_le p 1)) r ω =
      frobeniusOverlapFormMap p r ω := by
  have h := deRhamBaseChange_comp_deRhamMap (frobenius Kp p)
    (FrobTwist.includeLeft Kp p (Family.OverlapRing tp 0))
    (FrobTwist.includeLeft_algebraMap Kp p (Family.OverlapRing tp 0))
    (secBaseChange sC sF
      (inf_le_inf (curveFrobeniusMapModP_chartOpen_le p 0)
        (curveFrobeniusMapModP_chartOpen_le p 1)))
    (secBaseChange_algebraMap (frobenius Kp p) (curveFrobeniusMapModP_structure p) _)
    (reducedOverlapSecEquiv p).toAlgHom (frobeniusOverlapRingSecEquiv p).toAlgHom
    (curveFrobeniusMapModP_overlap p) r
    (deRhamMap (reducedOverlapSecEquiv p).symm.toAlgHom r ω)
  have he : deRhamMap (reducedOverlapSecEquiv p).toAlgHom r
      (deRhamMap (reducedOverlapSecEquiv p).symm.toAlgHom r ω) = ω :=
    (deRhamFormEquiv Kp _ (reducedOverlapSecEquiv p) r).apply_symm_apply ω
  exact (congrArg (deRhamSecBaseChange (frobenius Kp p)
    (curveFrobeniusMapModP_structure p)
    (inf_le_inf (curveFrobeniusMapModP_chartOpen_le p 0)
      (curveFrobeniusMapModP_chartOpen_le p 1)) r) he).symm.trans h

/-- Frobenius base change preserves the chosen two-open splitting. -/
def frobeniusTwoOpenRepresentativeModP (a : Fin 33) :
    TwoOpenLift sF (Family.chartOpen tf 0) (Family.chartOpen tf 1) (VF).open_ 3
      (curveFrobeniusCochainMapModP p h6 3 1 (closedPullbackGammaModP p h6 a).val) :=
  twoOpenLiftBaseChange (frobenius Kp p) (curveFrobeniusMapModP_structure p)
    (curveFrobeniusMapModP_chartOpen_le p 0) (curveFrobeniusMapModP_chartOpen_le p 1)
    (curveFrobeniusMapModP_cover_le p h6) (twoOpenRepresentativeModP p h6 a)

theorem frobeniusTwoOpenRepresentativeModP_overlap (a : Fin 33) :
    (frobeniusTwoOpenRepresentativeModP p h6 a).θ₀inf =
      frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 a).θ₀inf :=
  curveFrobeniusOverlapFormMapModP p 3 (twoOpenRepresentativeModP p h6 a).θ₀inf

theorem curveFrobeniusCochainMapModP_diff (r q : ℕ)
    (c : cechObj sC (VC).open_ r q) :
    cechDiff sF (VF).open_ r q (curveFrobeniusCochainMapModP p h6 r q c) =
      curveFrobeniusCochainMapModP p h6 r (q + 1) (cechDiff sC (VC).open_ r q c) :=
  cechDiff_cechBaseChange (frobenius Kp p) (curveFrobeniusMapModP_structure p)
    (curveFrobeniusMapModP_cover_le p h6) r q c

def pulledPrimitiveModP (a : Fin 33) : cechObj sC (VC).open_ 3 0 :=
  curveCechZeroPullback tp (genericFModP p) (genericFModP_homogeneous p)
    (genericFModP_smooth p h6) (genericFModP_mem_incidence p) 3
    (ambientLiftModP p h6 a).primitive

theorem curveFrobeniusCochainMapModP_closedLift (a : Fin 33) :
    curveFrobeniusCochainMapModP p h6 3 1 (closedPullbackGammaModP p h6 a).val =
      twistedFrameCochain p h6 a - cechDiff sF (VF).open_ 3 0
        (curveFrobeniusCochainMapModP p h6 3 0 (pulledPrimitiveModP p h6 a)) := by
  have h : (closedPullbackGammaModP p h6 a).val = pullbackGammaModP p h6 a -
      cechDiff sC (VC).open_ 3 0 (pulledPrimitiveModP p h6 a) :=
    curveCechOnePullback_lift tp (genericFModP p) (genericFModP_homogeneous p)
      (genericFModP_smooth p h6) (genericFModP_mem_incidence p) (ambientLiftModP p h6 a)
  rw [h, map_sub, curveFrobeniusCochainMapModP_gamma,
    ← curveFrobeniusCochainMapModP_diff]

theorem curveFrobeniusCochainMapModP_closed (a : Fin 33) :
    cechDiff sF (VF).open_ 3 1
      (curveFrobeniusCochainMapModP p h6 3 1 (closedPullbackGammaModP p h6 a).val) = 0 :=
  (curveFrobeniusCochainMapModP_diff p h6 3 1 _).trans
    ((congrArg (curveFrobeniusCochainMapModP p h6 3 2)
      (closedPullbackGammaModP p h6 a).cech_closed).trans (map_zero _))

/-- The base-changed corrected lift and the twisted Griffiths frame have the
same coherent Čech class; their primitives give the boundary explicitly. -/
theorem frobeniusCorrectedClass_eq_twistedFrameClass (a : Fin 33) :
    (cechFormComplex sF (VF) 3).mkH 1
        (curveFrobeniusCochainMapModP p h6 3 1 (closedPullbackGammaModP p h6 a).val)
        (curveFrobeniusCochainMapModP_closed p h6 a) =
      twistedFrameClass p h6 a := by
  apply ((cechFormComplex sF (VF) 3).mkH_eq_mkH_iff 1 _ _ _ _).mpr
  apply ((cechFormComplex sF (VF) 3).mem_boundaries_succ_iff 0 _).mpr
  refine ⟨-curveFrobeniusCochainMapModP p h6 3 0 (pulledPrimitiveModP p h6 a), ?_⟩
  change cechDiff sF (VF).open_ 3 0
    (-curveFrobeniusCochainMapModP p h6 3 0 (pulledPrimitiveModP p h6 a)) =
      curveFrobeniusCochainMapModP p h6 3 1 (closedPullbackGammaModP p h6 a).val -
        twistedFrameCochain p h6 a
  rw [map_neg, curveFrobeniusCochainMapModP_closedLift, sub_right_comm, sub_self, zero_sub]

/-- The twisted frame trace is exactly the overlap residue in the requested
geometric matrix relation, including its chosen ordinary representative. -/
theorem twistedFrameClass_residue
    [Algebra.Etale (RatFunc Lp) (CurveFiberModP p)]
    (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) (a : Fin 33) :
    (twistedTwoOpenResidueModP p hres).mapH
        (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1) (VF)
        (twistedFrameClass p h6 a) =
      twistedOverlapResidueModP p
        (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 a).θ₀inf) :=
  (congrArg ((twistedTwoOpenResidueModP p hres).mapH
    (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1) (VF))
      (frobeniusCorrectedClass_eq_twistedFrameClass p h6 a).symm).trans
    (((twistedTwoOpenResidueModP p hres).mapH_mkH
      (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1) (VF) _
      (curveFrobeniusCochainMapModP_closed p h6 a)
      (frobeniusTwoOpenRepresentativeModP p h6 a)).trans
        (congrArg (twistedOverlapResidueModP p)
          (frobeniusTwoOpenRepresentativeModP_overlap p h6 a)))

/-- The actual pulled-back ambient Cartier cocycle before passing to its class. -/
def pulledAmbientCartierCochainModP (a : Fin 33) : cechObj sF (VF).open_ 3 1 :=
  twistedCurveThreeCochainPullbackModP p h6
    (ambientCartierCochain p (genericFModP p) (genericFModP_homogeneous p) a
      (ambientLiftModP p h6 a))

/-- The descended trace on the specified twisted Jacobian cover. -/
def twistedCurveTraceModP [Algebra.Etale (RatFunc Lp) (CurveFiberModP p)]
    (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) :
    H_cech sF (VF) 3 1 →ₗ[Kp] deRhamModule Kp (FrobTwist Kp p Lp) 2 :=
  (twistedTwoOpenResidueModP p hres).mapH
    (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1) (VF)

/-- The geometric matrix relation with its left side represented by the twisted
trace of the actual ambient Cartier cocycle. Identifying this left side with
Cartier of `geometricTraceModP` is the remaining comparison. -/
theorem exists_cartierMatrix_twistedTraceRelation
    [Algebra.Etale (RatFunc Lp) (CurveFiberModP p)]
    (q : ℕ) (hq : p = 6 * q + 1)
    (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) :
    ∃ C : Matrix (Fin 33) (Fin 33) Kp, IsUnit C.det ∧
      ∀ a : Fin 33,
        ∃ hc : cechDiff sF (VF).open_ 3 1 (pulledAmbientCartierCochainModP p h6 a) = 0,
          twistedCurveTraceModP p h6 hres
              ((cechFormComplex sF (VF) 3).mkH 1 (pulledAmbientCartierCochainModP p h6 a) hc) =
            ∑ b, C b a • twistedOverlapResidueModP p
              (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 b).θ₀inf) := by
  obtain ⟨C, hC, hcol⟩ := exists_twistedCurve_cartierMatrix_coboundary p h6 q hq
  refine ⟨C, hC, fun a ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hcol a
  have hc := twistedCochain_closed_of_coboundary p h6 C a _ ξ hξ
  exact ⟨hc, (twistedResidue_matrix_of_coboundary p h6 hres C a _ hc ξ hξ).trans
    (Finset.sum_congr rfl fun b _ ↦
      congrArg (fun ω ↦ C b a • ω) (twistedFrameClass_residue p h6 hres b))⟩

end QcrCartierRelation

namespace QcrCartierRelationFinal

open QcrCartierRelation QcrCartierNonexactComplete QcrCartierNonexactGlue
open QcrCartierNonexactFinal QcrCartierTheorem QcrCartierSealed QcrCartierFinal
open QcrCartierCurveModP QcrCartierLift QcrEtaleCharts QcrHodgeFrame QcrMonomials
open QcrCurveIncidence QcrPfaffianFamily HodgeComputer.CechDeRham
open QcrTraceForm
open AlgebraicGeometry CategoryTheory
open scoped BigOperators

private theorem invCartier_pullback_etaleCartier
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] A)
    [HasEtaleFrobSquare R p φ] (f : A →ₐ[R] B) (r : ℕ)
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    invCartier R p B r
        (deRhamMap (FrobTwist.map f) r (etaleCartier R p n φ r ω)) =
      H_dR_local.map R p A f r
        ((deRhamFrobComplex R p A).mkH (Int.ofNat r) ω.val ω.property) :=
  (invCartier_natural R p A f r (etaleCartier R p n φ r ω)).symm.trans
    (congrArg (H_dR_local.map R p A f r) (invCartier_etaleCartier R p n φ r ω))

variable (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
variable (h6 : (6 : ZMod p) ≠ 0)

local notation "Kp" => GenericFieldModP p
local notation "tp" => parametersModP p
local notation "sC" => curveToKModP p
local notation "VC" => curveJacobianCoverModP p h6
local notation "sF" => curveToKFrobModP p
local notation "VF" => twistedCurveJacobianCoverModP p h6

/-- Pullback of intrinsic ambient Cartier, before realizing the twisted section rings. -/
def intrinsicPulledCartierCochainModP (a : Fin 33) : frobCechObj sC p (VC) 3 1 :=
  fun α ↦ deRhamMap
    (FrobTwist.map ((curvePairPoint tp (genericFModP p) (genericFModP_homogeneous p)
      (genericFModP_smooth p h6) (genericFModP_mem_incidence p) α).overlapMap
        (genericFModP_homogeneous p))) 3
    (etaleCartier Kp p 4
      (overlapCoordMap (genericFModP p) (curveCoverEquiv (α 0)).2
        (curveCoverEquiv (α 1)).2) 3
      ⟨(ambientLiftModP p h6 a).val (curveCoverEquiv (α 0)).2
          (curveCoverEquiv (α 1)).2,
        (ambientLiftModP p h6 a).deRham_closed
          (numeratorSector_homogeneous _ (frameNumerator_sector a)) _ _⟩)

/-- Each pulled ambient Cartier component has the prescribed intrinsic inverse. -/
theorem intrinsicPulledCartierCochainModP_invCartier (a : Fin 33)
    (α : Fin 2 → Fin (VC).m) :
    invCartier Kp p (Sec sC ((VC).inter α)) 3
        (intrinsicPulledCartierCochainModP p h6 a α) =
      (deRhamFrobComplex Kp p (Sec sC ((VC).inter α))).mkH 3
        ((closedPullbackGammaModP p h6 a).val α)
        (congrFun (closedPullbackGammaModP p h6 a).deRham_closed α) := by
  exact invCartier_pullback_etaleCartier p 4 _ _ 3 _

/-- Assembly of the geometric matrix once the comparison with the actual twisted
trace has been established. The comparison is an explicit hypothesis here. -/
theorem cartierMatrix_geometricRelation_of_trace_comparison
    [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
    (q : ℕ) (hq : p = 6 * q + 1)
    (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
    (hcomparison : ∀ (a : Fin 33)
      (hc : cechDiff sF (VF).open_ 3 1 (pulledAmbientCartierCochainModP p h6 a) = 0),
      twistedCurveTraceModP p h6 hres
          ((cechFormComplex sF (VF) 3).mkH 1
            (pulledAmbientCartierCochainModP p h6 a) hc) =
        etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
          ⟨geometricTraceModP p h6 hres a, geometricTraceModP_closed p h6 hres a⟩) :
    ∃ C : Matrix (Fin 33) (Fin 33) Kp, IsUnit C.det ∧
      ∀ a : Fin 33,
        etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
            ⟨geometricTraceModP p h6 hres a, geometricTraceModP_closed p h6 hres a⟩ =
          ∑ b : Fin 33, C b a • twistedOverlapResidueModP p
            (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 b).θ₀inf) := by
  obtain ⟨C, hC, hcol⟩ := exists_cartierMatrix_twistedTraceRelation p h6 q hq hres
  refine ⟨C, hC, fun a ↦ ?_⟩
  obtain ⟨hc, ha⟩ := hcol a
  exact (hcomparison a hc).symm.trans ha

end QcrCartierRelationFinal

namespace QcrCartierRelationClose

open QcrCartierRelationFinal QcrCartierRelation QcrCartierNonexactComplete
open QcrCartierNonexactGlue QcrCartierNonexactFinal QcrCartierTheorem
open QcrCartierSealed QcrCartierFinal QcrCartierCurveModP QcrCartierLift
open QcrEtaleCharts QcrHodgeFrame QcrCurveIncidence QcrPfaffianFamily
open QcrTraceForm
open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory
open scoped BigOperators

private theorem overlap_ringHom_ext
    {R B : Type} [CommRing R] [CommRing B]
    (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    {f g : overlapRing F ia jb →+* B}
    (hc : ∀ a : R, f (algebraMap R (overlapRing F ia jb) a) =
      g (algebraMap R (overlapRing F ia jb) a))
    (hx : ∀ k : Fin 6, f (overlapCoord F ia jb k) = g (overlapCoord F ia jb k)) :
    f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDenominator F ia jb))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hc
  · intro i
    have hi := hx i.val
    simp only [overlapCoord, chartCoord, dehomog_X_ne] at hi
    exact hi

variable (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]

local notation "Kp" => GenericFieldModP p
local notation "tp" => parametersModP p
local notation "tf" => parametersFrobModP p
local notation "sC" => curveToKModP p
local notation "sF" => curveToKFrobModP p

/-- Realization of intrinsic twisted sections on an actual twisted curve open. -/
def curveFrobeniusSectionHomModP
    {U : (Family.curveScheme tp).Opens} {W : (Family.curveScheme tf).Opens}
    (h : W ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ U) :
    FrobTwist Kp p (Sec sC U) →ₐ[Kp] Sec sF W :=
  frobTwistLift (R := Kp) p (secBaseChange sC sF (g := curveFrobeniusMapModP p) h)
    (secBaseChange_algebraMap (frobenius Kp p) (curveFrobeniusMapModP_structure p) h)

/-- The actual section transport commutes with open restriction. -/
theorem curveFrobeniusSectionHomModP_natural
    {U₁ U₂ : (Family.curveScheme tp).Opens}
    {W₁ W₂ : (Family.curveScheme tf).Opens}
    (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂)
    (h₁ : W₁ ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ U₁)
    (h₂ : W₂ ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ U₂) :
    (secRes sF hW).comp (curveFrobeniusSectionHomModP p h₂) =
      (curveFrobeniusSectionHomModP p h₁).comp (FrobTwist.map (secRes sC hU)) :=
  frobTwist_algHom_ext p fun a ↦ by
    change secRes sF hW (secBaseChange sC sF h₂ a * algebraMap Kp (Sec sF W₂) 1) =
      secBaseChange sC sF h₁ ((secRes sC hU) a) * algebraMap Kp (Sec sF W₁) 1
    simp only [map_one, mul_one]
    exact RingHom.congr_fun
      (secRes_comp_secBaseChange (sX := sC) (sX' := sF) hU hW h₁ h₂) a

/-- Naturality of realization on differential forms. -/
theorem curveFrobeniusSectionHomModP_deRham_natural
    {U₁ U₂ : (Family.curveScheme tp).Opens}
    {W₁ W₂ : (Family.curveScheme tf).Opens}
    (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂)
    (h₁ : W₁ ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ U₁)
    (h₂ : W₂ ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ U₂)
    (r : ℕ) (ω : frobDeRhamSec sC p U₂ r) :
    deRhamSecRes sF hW r (deRhamMap (curveFrobeniusSectionHomModP p h₂) r ω) =
      deRhamMap (curveFrobeniusSectionHomModP p h₁) r
        (frobDeRhamSecRes sC p hU r ω) :=
  (LinearMap.congr_fun (deRhamMap_comp (secRes sF hW)
    (curveFrobeniusSectionHomModP p h₂) r) ω).symm.trans
      ((congrArg (fun f ↦ deRhamMap f r ω)
        (curveFrobeniusSectionHomModP_natural p hU hW h₁ h₂)).trans
          (LinearMap.congr_fun (deRhamMap_comp (curveFrobeniusSectionHomModP p h₁)
            (FrobTwist.map (secRes sC hU)) r) ω))

variable (h6 : (6 : ZMod p) ≠ 0)

local notation "VC" => curveJacobianCoverModP p h6
local notation "VF" => twistedCurveJacobianCoverModP p h6

theorem curveFrobeniusInter_leModP {q : ℕ} (α : Fin (q + 1) → Fin 60) :
    (VF).inter α ≤ (curveFrobeniusMapModP p) ⁻¹ᵁ (VC).inter α :=
  fun x hx ↦ (mem_opensInter (VC).open_ α ((curveFrobeniusMapModP p).base x)).mpr
    fun k ↦ curveFrobeniusMapModP_cover_le p h6 (α k) ((opensInter_le (VF).open_ α k) hx)

/-- Linear transport of intrinsic twisted cochains to the actual curve cover. -/
def curveFrobeniusIntrinsicCochainMapModP (r q : ℕ) :
    frobCechObj sC p (VC) r q →ₗ[Kp] cechObj sF (VF).open_ r q where
  toFun c α := deRhamMap (curveFrobeniusSectionHomModP p
    (curveFrobeniusInter_leModP p h6 α)) r (c α)
  map_add' c d := funext fun α ↦
    (deRhamMap (curveFrobeniusSectionHomModP p
      (curveFrobeniusInter_leModP p h6 α)) r).map_add (c α) (d α)
  map_smul' k c := funext fun α ↦
    (deRhamMap (curveFrobeniusSectionHomModP p
      (curveFrobeniusInter_leModP p h6 α)) r).map_smul k (c α)

theorem curveFrobeniusIntrinsicCochainMapModP_diff (r q : ℕ)
    (c : frobCechObj sC p (VC) r q) :
    cechDiff sF (VF).open_ r q (curveFrobeniusIntrinsicCochainMapModP p h6 r q c) =
      curveFrobeniusIntrinsicCochainMapModP p h6 r (q + 1)
        (frobCechDiff sC p (VC) r q c) := by
  funext α
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    deRhamSecRes sF (opensInter_le_face (VF).open_ α k) r
      (deRhamMap (curveFrobeniusSectionHomModP p
        (curveFrobeniusInter_leModP p h6 (α ∘ k.succAbove))) r
        (c (α ∘ k.succAbove)))) =
    deRhamMap (curveFrobeniusSectionHomModP p
      (curveFrobeniusInter_leModP p h6 α)) r
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        frobDeRhamSecRes sC p (opensInter_le_face (VC).open_ α k) r
          (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ) ^ k.val • ·)
    (curveFrobeniusSectionHomModP_deRham_natural p
      (opensInter_le_face (VC).open_ α k) (opensInter_le_face (VF).open_ α k)
      (curveFrobeniusInter_leModP p h6 α)
      (curveFrobeniusInter_leModP p h6 (α ∘ k.succAbove)) r (c (α ∘ k.succAbove)))

private theorem pairPoint_frobenius_natural
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (ia jb : ChartIdx)
    (x : PairPoint F ia jb A) (y : PairPoint (frobPoly p F) ia jb B)
    (φ : FrobTwist R p A →ₐ[R] B)
    (hcoord : ∀ k, φ (FrobTwist.includeLeft R p A (x.coord k)) = y.coord k) :
    φ.toRingHom.comp ((FrobTwist.includeLeft R p A).comp (x.overlapMap hF).toRingHom) =
      (y.overlapMap (frobPoly_homogeneous p hF)).toRingHom.comp
        ((frobTwistOverlapEquiv p F ia jb).toRingHom.comp
          (FrobTwist.includeLeft R p (overlapRing F ia jb))) := by
  apply overlap_ringHom_ext F ia jb
  · intro a
    change φ (FrobTwist.includeLeft R p A
      (x.overlapMap hF (algebraMap R (overlapRing F ia jb) a))) =
      y.overlapMap (frobPoly_homogeneous p hF) (frobTwistOverlapEquiv p F ia jb
        (FrobTwist.includeLeft R p (overlapRing F ia jb)
          (algebraMap R (overlapRing F ia jb) a)))
    simp only [AlgHom.commutes, FrobTwist.includeLeft_algebraMap, AlgEquiv.commutes]
  · intro k
    have hu : Units.map
        (φ.toMonoidHom.comp (FrobTwist.includeLeft R p A).toMonoidHom) x.leftUnit =
        y.leftUnit := Units.ext
      ((congrArg (fun z : A ↦ φ (FrobTwist.includeLeft R p A z)) x.left_spec.symm).trans
        ((hcoord ia.1.2).trans y.left_spec))
    change φ (FrobTwist.includeLeft R p A (x.overlapMap hF (overlapCoord F ia jb k))) =
      y.overlapMap (frobPoly_homogeneous p hF) (frobTwistOverlapEquiv p F ia jb
        (FrobTwist.tmul R p (overlapRing F ia jb) (overlapCoord F ia jb k) 1))
    rw [x.overlapMap_coord, frobTwistOverlapEquiv_coord, y.overlapMap_coord,
      map_mul, map_mul, hcoord]
    exact congrArg (· * y.coord k) (congrArg (fun u : Bˣ ↦ (u⁻¹).val) hu)

private theorem curveFrobeniusMapModP_coord (i : Fin 2) (k : Fin 6) :
    secBaseChange sC sF (curveFrobeniusMapModP_chartOpen_le p i)
        (curveCoordSec (K := Kp) tp i k) =
      curveCoordSec (K := Kp) tf i k := by
  change secBaseChange (curveStructure (K := Kp) tp) (curveStructure (K := Kp) tf)
    (familyCurveMapTo_chartOpen_le tp (FrobTwist.includeLeft Kp p (PfaffianFieldModP p))
      tf (parametersFrobModP_spec p) i) (QcrCartierTheorem.curveCoordSec tp i k) = _
  rw [QcrCartierTheorem.curveCoordSec, secBaseChange_chartSecEquiv,
    Family.affineMapTo_quotient, MvPolynomial.map_X]
  rfl

theorem curveFrobeniusSectionHomModP_coord (α : Fin 2 → Fin 60) (k : Fin 6) :
    curveFrobeniusSectionHomModP p (curveFrobeniusInter_leModP p h6 α)
        (FrobTwist.includeLeft Kp p (Sec sC ((VC).inter α))
          ((curvePairPoint tp (genericFModP p) (genericFModP_homogeneous p)
            (genericFModP_smooth p h6) (genericFModP_mem_incidence p) α).coord k)) =
      (curvePairPoint tf (frobPoly p (genericFModP p))
        (frobPoly_homogeneous p (genericFModP_homogeneous p))
        (frobPoly_smoothWitness p (genericFModP_smooth p h6))
        (twistedGenericFModP_mem_incidence p) α).coord k := by
  change secBaseChange sC sF (curveFrobeniusInter_leModP p h6 α)
      ((curvePairPoint tp (genericFModP p) (genericFModP_homogeneous p)
        (genericFModP_smooth p h6) (genericFModP_mem_incidence p) α).coord k) *
      algebraMap Kp (Sec sF ((VF).inter α)) 1 = _
  rw [map_one, mul_one]
  have hres := RingHom.congr_fun
    (secRes_comp_secBaseChange (sX := sC) (sX' := sF)
      ((opensInter_le (VC).open_ α 0).trans
        (curveJacobianOpen_le tp (genericFModP p) _ _))
      ((opensInter_le (VF).open_ α 0).trans
        (curveJacobianOpen_le tf (frobPoly p (genericFModP p)) _ _))
      (curveFrobeniusInter_leModP p h6 α)
      (curveFrobeniusMapModP_chartOpen_le p (curveCoverEquiv (α 0)).1))
    (QcrCartierTheorem.curveCoordSec (K := Kp) tp (curveCoverEquiv (α 0)).1 k)
  change secRes sF ((opensInter_le (VF).open_ α 0).trans
      (curveJacobianOpen_le tf (frobPoly p (genericFModP p)) _ _))
      (secBaseChange sC sF
        (curveFrobeniusMapModP_chartOpen_le p (curveCoverEquiv (α 0)).1)
        (QcrCartierTheorem.curveCoordSec tp (curveCoverEquiv (α 0)).1 k)) =
    secBaseChange sC sF (curveFrobeniusInter_leModP p h6 α)
      (secRes sC ((opensInter_le (VC).open_ α 0).trans
        (curveJacobianOpen_le tp (genericFModP p) _ _))
        (QcrCartierTheorem.curveCoordSec tp (curveCoverEquiv (α 0)).1 k)) at hres
  rw [curveFrobeniusMapModP_coord] at hres
  exact hres.symm

theorem curveFrobeniusSectionHomModP_overlap (α : Fin 2 → Fin 60) :
    (curveFrobeniusSectionHomModP p (curveFrobeniusInter_leModP p h6 α)).comp
        (FrobTwist.map ((curvePairPoint tp (genericFModP p)
          (genericFModP_homogeneous p) (genericFModP_smooth p h6)
          (genericFModP_mem_incidence p) α).overlapMap (genericFModP_homogeneous p))) =
      ((curvePairPoint tf (frobPoly p (genericFModP p))
        (frobPoly_homogeneous p (genericFModP_homogeneous p))
        (frobPoly_smoothWitness p (genericFModP_smooth p h6))
        (twistedGenericFModP_mem_incidence p) α).overlapMap
          (frobPoly_homogeneous p (genericFModP_homogeneous p))).comp
        (frobTwistOverlapEquiv p (genericFModP p)
          (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2).toAlgHom :=
  frobTwist_algHom_ext p fun a ↦
    RingHom.congr_fun (pairPoint_frobenius_natural p (genericFModP p)
      (genericFModP_homogeneous p) (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2
      (curvePairPoint tp (genericFModP p) (genericFModP_homogeneous p)
        (genericFModP_smooth p h6) (genericFModP_mem_incidence p) α)
      (curvePairPoint tf (frobPoly p (genericFModP p))
        (frobPoly_homogeneous p (genericFModP_homogeneous p))
        (frobPoly_smoothWitness p (genericFModP_smooth p h6))
        (twistedGenericFModP_mem_incidence p) α)
      (curveFrobeniusSectionHomModP p (curveFrobeniusInter_leModP p h6 α))
      (curveFrobeniusSectionHomModP_coord p h6 α)) a

private theorem deRhamMap_comp_congr
    {R A B C D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
    (f : A →ₐ[R] B) (g : B →ₐ[R] D) (f' : A →ₐ[R] C) (g' : C →ₐ[R] D)
    (h : g.comp f = g'.comp f') (r : ℕ) (ω : deRhamModule R A r) :
    deRhamMap g r (deRhamMap f r ω) = deRhamMap g' r (deRhamMap f' r ω) :=
  (LinearMap.congr_fun (deRhamMap_comp g f r) ω).symm.trans
    ((congrArg (fun e ↦ deRhamMap e r ω) h).trans
      (LinearMap.congr_fun (deRhamMap_comp g' f' r) ω))

/-- The intrinsic Cartier cochain realizes as the actual pulled ambient cochain. -/
theorem curveFrobeniusIntrinsicCochainMapModP_cartier (a : Fin 33) :
    curveFrobeniusIntrinsicCochainMapModP p h6 3 1
        (intrinsicPulledCartierCochainModP p h6 a) =
      pulledAmbientCartierCochainModP p h6 a := by
  funext α
  exact deRhamMap_comp_congr _ _ _ _ (curveFrobeniusSectionHomModP_overlap p h6 α) 3 _

end QcrCartierRelationClose

namespace QcrCartierRelationSeal

open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory
open QcrCartierRelationClose QcrCartierRelationFinal QcrCartierRelation
open QcrCartierNonexactFinal QcrCartierTheorem QcrCartierSealed
open QcrCartierNonexact QcrCartierNonexactComplete QcrCartierNonexactGlue
open QcrCartierFinal QcrCartierCurveModP QcrPfaffianFamily
open QcrTraceForm
open scoped BigOperators

section LocalInverse

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Cartier on closed forms needs only bijectivity of intrinsic inverse Cartier. -/
def cartierOfBijective (r : ℕ) (h : Function.Bijective (invCartier R p A r))
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    deRhamModule R (FrobTwist R p A) r :=
  (LinearEquiv.ofBijective (invCartier R p A r) h).symm
    ((deRhamFrobComplex R p A).mkH (Int.ofNat r) ω.val ω.property)

theorem invCartier_cartierOfBijective (r : ℕ)
    (h : Function.Bijective (invCartier R p A r))
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    invCartier R p A r (cartierOfBijective p r h ω) =
      (deRhamFrobComplex R p A).mkH (Int.ofNat r) ω.val ω.property := by
  exact (LinearEquiv.ofBijective (invCartier R p A r) h).apply_symm_apply _

theorem cartierOfBijective_natural (f : A →ₐ[R] B) (r : ℕ)
    (hA : Function.Bijective (invCartier R p A r))
    (hB : Function.Bijective (invCartier R p B r))
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    deRhamMap (FrobTwist.map f) r (cartierOfBijective p r hA ω) =
      cartierOfBijective p r hB (closedFrobMap R p A f r ω) := by
  apply hB.injective
  rw [← invCartier_natural, invCartier_cartierOfBijective,
    invCartier_cartierOfBijective]
  rfl

end LocalInverse

section CurveComparison

variable (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
variable (h6 : (6 : ZMod p) ≠ 0)

local notation "Kp" => GenericFieldModP p
local notation "tp" => parametersModP p
local notation "tf" => parametersFrobModP p
local notation "sC" => curveToKModP p
local notation "sF" => curveToKFrobModP p
local notation "VC" => curveJacobianCoverModP p h6
local notation "VF" => twistedCurveJacobianCoverModP p h6

/-- The ambient pullback already is the unique local Cartier preimage wherever
intrinsic inverse Cartier is injective. -/
theorem intrinsicPulledCartier_eq_cartierOfBijective (a : Fin 33)
    (α : Fin 2 → Fin (VC).m)
    (h : Function.Bijective (invCartier Kp p (Sec sC ((VC).inter α)) 3)) :
    intrinsicPulledCartierCochainModP p h6 a α =
      cartierOfBijective p 3 h
        ⟨(closedPullbackGammaModP p h6 a).val α,
          congrFun (closedPullbackGammaModP p h6 a).deRham_closed α⟩ := by
  apply h.injective
  rw [invCartier_cartierOfBijective]
  exact intrinsicPulledCartierCochainModP_invCartier p h6 a α

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
variable (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)

/-- Evaluation on an actual twisted lift needs no all-open Frobenius section model. -/
theorem twistedCurveTrace_eq_overlapResidue (a : Fin 33)
    (hc : cechDiff sF (VF).open_ 3 1 (pulledAmbientCartierCochainModP p h6 a) = 0)
    (L : TwoOpenLift sF (Family.chartOpen tf 0) (Family.chartOpen tf 1)
      (VF).open_ 3 (pulledAmbientCartierCochainModP p h6 a)) :
    twistedCurveTraceModP p h6 hres
        ((cechFormComplex sF (VF) 3).mkH 1
          (pulledAmbientCartierCochainModP p h6 a) hc) =
      twistedOverlapResidueModP p L.θ₀inf := by
  exact (twistedTwoOpenResidueModP p hres).mapH_mkH
    (Family.chartOpen_isAffine tf 0) (Family.chartOpen_isAffine tf 1)
    (VF) (pulledAmbientCartierCochainModP p h6 a) hc L

/-- The precise local overlap identity suffices for the frozen comparison interface. -/
theorem trace_comparison_of_overlap_cartier
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33)
    (hc : cechDiff sF (VF).open_ 3 1 (pulledAmbientCartierCochainModP p h6 a) = 0)
    (L : TwoOpenLift sF (Family.chartOpen tf 0) (Family.chartOpen tf 1)
      (VF).open_ 3 (pulledAmbientCartierCochainModP p h6 a))
    (hlocal : twistedOverlapResidueModP p L.θ₀inf =
      etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
        ⟨overlapResidueModP p (closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf,
          by
            rw [← geometricTraceModP_eq_closedOverlapResidue p h6 hres hgood a]
            exact geometricTraceModP_closed p h6 hres a⟩) :
    twistedCurveTraceModP p h6 hres
        ((cechFormComplex sF (VF) 3).mkH 1
          (pulledAmbientCartierCochainModP p h6 a) hc) =
      etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
        ⟨geometricTraceModP p h6 hres a, geometricTraceModP_closed p h6 hres a⟩ := by
  exact (twistedCurveTrace_eq_overlapResidue p h6 hres a hc L).trans
    (hlocal.trans (congrArg
      (etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2)
      (Subtype.ext (geometricTraceModP_eq_closedOverlapResidue p h6 hres hgood a).symm)))

end CurveComparison

end QcrCartierRelationSeal

namespace QcrCartierRelationFinish

open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory
open QcrCartierRelationSeal QcrCartierRelationClose QcrCartierRelationFinal
open QcrCartierRelation QcrCartierNonexactFinal QcrCartierTheorem
open QcrCartierSealed QcrCartierFinal QcrCartierCurveModP QcrPfaffianFamily
open QcrTraceForm
open scoped BigOperators

section LocalCartier

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The intrinsic inverse agrees with Cartier in every Frobenius chart. -/
theorem cartierOfBijective_eq_etaleCartier (n : ℕ)
    (φ : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (h : Function.Bijective (invCartier R p A r))
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    cartierOfBijective p r h ω = etaleCartier R p n φ r ω :=
  h.injective ((invCartier_cartierOfBijective p r h ω).trans
    (invCartier_etaleCartier R p n φ r ω).symm)

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of R))

/-- Cartier on closed sections, with only intrinsic bijectivity as input. -/
def closedCartierOfBijective (U : X.Opens) (r : ℕ)
    (h : Function.Bijective (invCartier R p (Sec sX U) r)) :
    closedDeRhamSec sX U r →ₗ[R] frobDeRhamSec sX p U r :=
  ((((LinearEquiv.ofBijective (invCartier R p (Sec sX U) r) h).symm.toLinearMap).comp
    ((deRhamFrobComplex R p (Sec sX U)).boundariesInCycles (Int.ofNat r)).mkQ
    ).restrictScalars R).comp (closedDeRhamSecToFrobCycles sX p U r)

theorem closedCartierOfBijective_natural {U W : X.Opens} (hle : W ≤ U) (r : ℕ)
    (hU : Function.Bijective (invCartier R p (Sec sX U) r))
    (hW : Function.Bijective (invCartier R p (Sec sX W) r))
    (ω : closedDeRhamSec sX U r) :
    frobDeRhamSecRes sX p hle r (closedCartierOfBijective p sX U r hU ω) =
      closedCartierOfBijective p sX W r hW (closedDeRhamSecRes sX hle r ω) :=
  cartierOfBijective_natural p (secRes sX hle) r hU hW ⟨ω.val, ω.property⟩

end LocalCartier

end QcrCartierRelationFinish
