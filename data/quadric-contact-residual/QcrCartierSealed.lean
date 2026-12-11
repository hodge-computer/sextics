import Proposal.QcrCartierComplete

/-!
# Ordinary two-chart residue and Frobenius differential trace

The inverse projection coordinate gives ordinary residue regularity on chart 1.
Together with chart 0 this constructs the ordinary two-open residue outside
finitely many primes. Differential trace commutes with Frobenius base change
in every degree. Twisted residue descent and the ambient Čech Cartier
comparison remain separate obligations.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierSealed

open QcrCartierComplete QcrCartierClosing QcrCartierFinal QcrCartierCurveModP QcrCartierNonexact
open QcrTraceFormInstance QcrTraceForm QcrPfaffianFamily QcrPfaffianSeed QcrCurveIncidence
open HodgeComputer.CechDeRham
open scoped TensorProduct BigOperators AlgebraMonoidAlgebra

-- Share the additive and scalar structures of exterior differential modules.
noncomputable local instance formsAddCommGroup (K A : Type) [CommRing K] [CommRing A]
    [Algebra K A] (r : ℕ) : AddCommGroup (deRhamModule K A r) := inferInstance
noncomputable local instance formsSMul (K A S : Type)
    [CommRing K] [CommRing A] [CommRing S] [Algebra K A] [Algebra S A] (r : ℕ) :
    SMul S (deRhamModule K A r) := inferInstance
noncomputable local instance formsModule (K A S : Type)
    [CommRing K] [CommRing A] [CommRing S] [Algebra K A] [Algebra S A] (r : ℕ) :
    Module S (deRhamModule K A r) := inferInstance

-- Share the concrete ring structures instead of repeatedly elaborating their presentations.
noncomputable local instance genericModPField (p : ℕ) [Fact p.Prime] : Field (GenericFieldModP p) := inferInstance
noncomputable local instance pfaffianModPField (p : ℕ) [Fact p.Prime] : Field (PfaffianFieldModP p) := inferInstance
noncomputable local instance genericModPCommRing (p : ℕ) [Fact p.Prime] : CommRing (GenericFieldModP p) := inferInstance
noncomputable local instance pfaffianModPCommRing (p : ℕ) [Fact p.Prime] : CommRing (PfaffianFieldModP p) := inferInstance

noncomputable local instance projectionPolynomialCommRing (p : ℕ) [Fact p.Prime] : CommRing (Polynomial (PfaffianFieldModP p)) :=
  inferInstance
noncomputable local instance projectionRationalField (p : ℕ) [Fact p.Prime] : Field (RatFunc (PfaffianFieldModP p)) :=
  inferInstance
noncomputable local instance projectionRationalCommRing (p : ℕ) [Fact p.Prime] : CommRing (RatFunc (PfaffianFieldModP p)) :=
  inferInstance
noncomputable local instance affineModPCommRing (p : ℕ) [Fact p.Prime] (i : Fin 2) :
    CommRing (Family.AffineRing (parametersModP p) i) := inferInstance
noncomputable local instance rationalGenericAlgebra (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Algebra (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) := inferInstance
noncomputable local instance affineGenericAlgebra (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (i : Fin 2) :
    Algebra (GenericFieldModP p) (Family.AffineRing (parametersModP p) i) := inferInstance

noncomputable local instance affinePolynomialModule (R : Type) [CommRing R] (t : Fin 42 → R) (i : Fin 2) :
    Module (Polynomial R) (Family.AffineRing t i) :=
  @Algebra.toModule (Polynomial R) (Family.AffineRing t i) _ _
    (Family.projectionAlgebra t i)

noncomputable local instance parameterFractionAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) := inferInstance
noncomputable local instance parameterFractionRing (p : ℕ) [Fact p.Prime] :
    IsFractionRing (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) := inferInstance
noncomputable local instance pfaffianModPCharP (p : ℕ) [Fact p.Prime] : CharP (PfaffianFieldModP p) p := inferInstance
noncomputable local instance pfaffianGenericAlgebra (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Algebra (GenericFieldModP p) (PfaffianFieldModP p) := inferInstance

noncomputable local instance pfaffianGenericSMul (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    SMul (GenericFieldModP p) (PfaffianFieldModP p) :=
  @Algebra.toSMul _ _ _ _ inferInstance
noncomputable local instance rationalGenericSMul (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    SMul (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) :=
  @Algebra.toSMul _ _ _ _ inferInstance
noncomputable local instance affineGenericSMul (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (i : Fin 2) :
    SMul (GenericFieldModP p) (Family.AffineRing (parametersModP p) i) :=
  @Algebra.toSMul _ _ _ _ inferInstance
noncomputable local instance affinePolynomialSMul (R : Type) [CommRing R] (t : Fin 42 → R) (i : Fin 2) :
    SMul (Polynomial R) (Family.AffineRing t i) :=
  @Algebra.toSMul _ _ _ _ inferInstance

-- Reuse the scalar structures on the generic fiber throughout both comparisons.
noncomputable local instance fiberGenericAlgebra (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Algebra (GenericFieldModP p) (CurveFiberModP p) := inferInstance
noncomputable local instance fiberGenericSMul (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    SMul (GenericFieldModP p) (CurveFiberModP p) :=
  @Algebra.toSMul _ _ _ _ inferInstance
noncomputable local instance chartFiberGenericAlgebra (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (i : Fin 2) :
    Algebra (GenericFieldModP p) (ProjectionChartFiber p i) := inferInstance
noncomputable local instance chartFiberGenericSMul (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (i : Fin 2) :
    SMul (GenericFieldModP p) (ProjectionChartFiber p i) :=
  @Algebra.toSMul _ _ _ _ inferInstance

noncomputable local instance genericModPCharP (p : ℕ) [Fact p.Prime] : CharP (GenericFieldModP p) p := inferInstance

noncomputable local instance fiberFree (p : ℕ) [Fact p.Prime] :
    Module.Free (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) :=
  Module.Free.of_divisionRing _ _
noncomputable local instance fiberFinite (p : ℕ) [Fact p.Prime]
    [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)] :
    Module.Finite (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) :=
  Algebra.FormallyUnramified.finite_of_free _ _
noncomputable local instance fiberScalarTower (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    IsScalarTower (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) :=
  IsScalarTower.of_algebraMap_eq (R := GenericFieldModP p) (S := RatFunc (PfaffianFieldModP p))
    (A := CurveFiberModP p) fun _ ↦ rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] Family.curveScheme

-- Use the established transport API without unfolding the curve presentations.
attribute [local irreducible] Family.chartOpen
  Family.affineIdeal genericToPfaffianModP pfaffianKaehlerBasisModP genericToPfaffian
  projectionDiscriminantZ dPhi_sub_Z curveSpreadToComplex curveProjectionToComplex
  Family.changeChart Family.transition Family.projectionBaseChangeEquivTo Family.structureMap
  Family.projection Family.coordinate
  finiteAlgebraDiffTrace finiteDiffTrace projectionRatFuncTopCoord projectionRatFuncExpand
  TameProjection.ratFuncBasis3 TameProjection.ratFuncTopForm
  deRhamMap deRhamAlgMap deRhamModuleBaseChange chartSecEquiv
  projectionInverse

private theorem deRhamMap_comp3_of_eq {K A B C D : Type} [CommRing K]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (h : C →ₐ[K] D) {k : A →ₐ[K] D}
    (hcomp : h.comp (g.comp f) = k) (r : ℕ) (ω : deRhamModule K A r) :
    deRhamMap h r (deRhamMap g r (deRhamMap f r ω)) = deRhamMap k r ω := by
  rw [← deRhamMap_comp_apply g f, ← deRhamMap_comp_apply h (g.comp f), hcomp]

section InfinityChartResidue

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

local notation "Kp" => GenericFieldModP p
local notation "Lp" => PfaffianFieldModP p
local notation "Rp" => Polynomial (PfaffianFieldModP p)
local notation "Fp" => RatFunc (PfaffianFieldModP p)
local notation "tp" => parametersModP p

noncomputable local instance (i : Fin 2) : IsScalarTower Kp Fp (ProjectionChartFiber p i) :=
  IsScalarTower.of_algebraMap_eq (R := Kp) (S := Fp)
    (A := ProjectionChartFiber p i) fun _ ↦ rfl

private noncomputable def reducedChartSecEquiv (i : Fin 2) :
    Family.AffineRing tp i ≃ₐ[Kp] Sec (curveToKModP p) (Family.chartOpen tp i) :=
  chartSecEquiv (K := Kp) tp i

private theorem projectionOverlapToFiber_zero :
    (projectionOverlapToFiber p 0).restrictScalars Kp = overlapToFiberModP p := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Family.coordinate tp 0))
  apply AlgHom.ext
  intro a
  change projectionOverlapToFiber p 0 (Family.localize tp 0 a) =
    overlapToFiberModP p (Family.localize tp 0 a)
  rw [projectionOverlapToFiber_localize, overlapToFiberModP_localize]
  rfl

private theorem genericFiberMapModP_chart1_transition :
    (genericFiberMapModP p).comp
      ((secRes (curveToKModP p) inf_le_right).comp
        (reducedChartSecEquiv p 1).toAlgHom) =
      ((projectionFiberEquiv p).restrictScalars Kp).toAlgHom.comp
        ((projectionChartToFiber p 1).restrictScalars Kp) := by
  apply AlgHom.ext
  intro a
  change genericFiberMapModP p
    (secRes (curveToKModP p) inf_le_right (chartSecEquiv (K := Kp) tp 1 a)) =
      projectionFiberTransition p 0 (projectionChartToFiber p 1 a)
  have hc : projectionFiberTransition p 0 (projectionChartToFiber p 1 a) =
      projectionOtherChartToFiber p 0 a := projectionFiberTransition_chart p 0 a
  rw [genericFiberMapModP_chart1, hc]
  exact (AlgHom.congr_fun (projectionOverlapToFiber_zero p)
    (Family.overlapRight tp a)).symm

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

variable (g : Polynomial CurveSpreadRing)
variable (hg : Algebra.Etale (Localization.Away g)
  ((Localization.Away g) ⊗[Polynomial CurveSpreadRing]
    Family.AffineRing curveSpreadParameters 1))
variable (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
variable (hgp : Polynomial.map (curveSpreadToModP p hP) g ≠ 0)
variable (hgdeg : (Polynomial.map (curveSpreadToModP p hP) g).natDegree < p)
variable (hdeg : Module.finrank (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) < p)

include hg hgp hgdeg hdeg in
/-- The ordinary overlap residue vanishes on the infinity chart. -/
private theorem overlapResidueModP_chart1
    (θ : deRhamSec (curveToKModP p) (Family.chartOpen tp 1) 3) :
    overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_right 3 θ) = 0 := by
  obtain ⟨θ₁, rfl⟩ := (deRhamFormEquiv Kp _ (reducedChartSecEquiv p 1) 3).surjective θ
  let : Algebra.Etale Fp (ProjectionChartFiber p 1) :=
    etale_baseChange_of_isUnit Rp (Family.AffineRing tp 1) Fp
      (Polynomial.map (curveSpreadToModP p hP) g)
      (projectionModP_etale_away_chart 1 g hg p hP)
      (isUnit_iff_ne_zero.mpr fun h ↦ hgp
        (IsFractionRing.injective Rp Fp (h.trans (map_zero _).symm)))
  have hdim : Module.finrank Fp (ProjectionChartFiber p 1) < p := by
    rw [projectionFiber_finrank]
    exact hdeg
  obtain ⟨Q, hQ⟩ := projectionChart_trace_polynomial p 1 g hg hP hgp hgdeg hdim θ₁
  have hmap := deRhamMap_comp3_of_eq (reducedChartSecEquiv p 1).toAlgHom
    (secRes (curveToKModP p) inf_le_right) (genericFiberMapModP p)
    (genericFiberMapModP_chart1_transition p) 3 θ₁
  have htrace := finiteAlgebraDiffTrace_map_equiv Kp Fp Fp
    (ProjectionChartFiber p 1) (CurveFiberModP p)
    ((projectionInverse Lp).restrictScalars Kp) ((projectionFiberEquiv p).restrictScalars Kp)
    (AlgHom.ext (projectionFiberTransition_rat p 0)) 3
    (deRhamMap ((projectionChartToFiber p 1).restrictScalars Kp) 3 θ₁)
  have hform := (congrArg (finiteAlgebraDiffTrace Kp Fp (CurveFiberModP p) 3) hmap).trans
    ((congrArg (finiteAlgebraDiffTrace Kp Fp (CurveFiberModP p) 3)
      (deRhamMap_comp_apply ((projectionFiberEquiv p).restrictScalars Kp).toAlgHom
        ((projectionChartToFiber p 1).restrictScalars Kp) 3 θ₁)).trans htrace)
  rw [overlapResidueModP_eq_coeff]
  change (projectionRatFuncExpand Kp Lp (pfaffianKaehlerBasisModP p)
    (finiteAlgebraDiffTrace Kp Fp (CurveFiberModP p) 3
      (deRhamMap (genericFiberMapModP p) 3
        (deRhamMap (secRes (curveToKModP p) inf_le_right) 3
          (deRhamMap (reducedChartSecEquiv p 1).toAlgHom 3 θ₁))))).coeff (-1) = 0
  exact (congrArg (fun η ↦
    (projectionRatFuncExpand Kp Lp (pfaffianKaehlerBasisModP p) η).coeff (-1)) hform).trans
      (projectionExpand_inverse_polynomial p _ Q hQ (-1) (by decide))

end InfinityChartResidue

section ResidueExistence

attribute [local irreducible] curveToKModP

/-- Infinity-chart regularity holds outside the divisors of one integer. -/
private theorem exists_chart1_residue_good_integer :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
        (he : Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)),
        letI : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
        letI := he
        ∀ θ : deRhamSec (curveToKModP p) (Family.chartOpen (parametersModP p) 1) 3,
          overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_right 3 θ) = 0 := by
  obtain ⟨g, _, hg, Nb, hNb, hb⟩ := exists_branch_polynomial_good_integer_chart 1
  obtain ⟨Nd, hNd, hd⟩ := exists_curveFiber_degree_lt_char_good_integer
  refine ⟨Nb * Nd, mul_ne_zero hNb hNd, fun p _ hpN ↦ ?_⟩
  have hpb : ¬ (p : ℤ) ∣ Nb := fun h ↦ hpN (dvd_mul_of_dvd_left h _)
  have hpd : ¬ (p : ℤ) ∣ Nd := fun h ↦ hpN (dvd_mul_of_dvd_right h _)
  obtain ⟨hp, hP, hgp, hgdeg⟩ := hb p hpb
  obtain ⟨he, hdeg⟩ := hd p hpd
  refine ⟨hp, he, ?_⟩
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
  have := he
  exact overlapResidueModP_chart1 p g hg hP hgp hgdeg hdeg

private theorem combineProofWitnesses {P Q : Prop} {r s : P → Q → Prop}
    (hr : ∃ hp hq, r hp hq) (hs : ∃ hp hq, s hp hq) :
    ∃ hp hq, r hp hq ∧ s hp hq :=
  hr.elim (fun hp h ↦ h.elim fun hq hr ↦
    hs.elim fun _ h ↦ h.elim fun _ hs ↦ ⟨hp, hq, hr, hs⟩)

/-- One integer controls regularity at both ends of the reduced projection. -/
theorem exists_ordinary_residue_good_integer :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
        (he : Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)),
        letI : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
        letI := he
        (∀ θ : deRhamSec (curveToKModP p) (Family.chartOpen (parametersModP p) 0) 3,
          overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_left 3 θ) = 0) ∧
        (∀ θ : deRhamSec (curveToKModP p) (Family.chartOpen (parametersModP p) 1) 3,
          overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_right 3 θ) = 0) := by
  obtain ⟨N₀, hN₀, hzero⟩ := exists_chart0_residue_good_integer
  obtain ⟨N₁, hN₁, hone⟩ := exists_chart1_residue_good_integer
  refine ⟨N₀ * N₁, mul_ne_zero hN₀ hN₁, fun p _ hpN ↦ ?_⟩
  exact combineProofWitnesses
    (hzero p (fun h ↦ hpN (dvd_mul_of_dvd_left h _)))
    (hone p (fun h ↦ hpN (dvd_mul_of_dvd_right h _)))

/-- A fixed denominator integer for both ordinary residue regularity statements. -/
noncomputable def ordinaryResidueBadInteger : ℤ := Classical.choose exists_ordinary_residue_good_integer

theorem ordinaryResidueBadInteger_ne_zero : ordinaryResidueBadInteger ≠ 0 :=
  (Classical.choose_spec exists_ordinary_residue_good_integer).1

private theorem residueRegular (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
    (hgood : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) :
    (∀ θ : deRhamSec (curveToKModP p) (Family.chartOpen (parametersModP p) 0) 3,
      overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_left 3 θ) = 0) ∧
    (∀ θ : deRhamSec (curveToKModP p) (Family.chartOpen (parametersModP p) 1) 3,
      overlapResidueModP p (deRhamSecRes (curveToKModP p) inf_le_right 3 θ) = 0) :=
  ((Classical.choose_spec exists_ordinary_residue_good_integer).2 p hgood).elim
    (fun _ h ↦ h.elim fun _ h ↦ h)

section OrdinaryResidue

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

/-- The actual overlap residue descends across both reduced curve charts. -/
noncomputable def ordinaryTwoOpenResidueModP (hgood : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) :
    TwoOpenResidue (curveToKModP p) (Family.chartOpen (parametersModP p) 0)
      (Family.chartOpen (parametersModP p) 1) 3
      (deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2) where
  residue := overlapResidueModP p
  regular₀ := (residueRegular p hgood).1
  regularInf := (residueRegular p hgood).2

end OrdinaryResidue

end ResidueExistence

section FrobeniusDifferentialTrace

variable (K : Type) [CommRing K] (p : ℕ) [CharP K p] [Fact p.Prime]
variable (A : Type) [CommRing A] [Algebra K A]

/-- Scalar Frobenius base change of differential forms, over an arbitrary base. -/
noncomputable def frobeniusFormMap (r : ℕ) :
    deRhamModule K A r →ₛₗ[frobenius K p] deRhamModule K (FrobTwist K p A) r :=
  QcrCartierLift.deRhamBaseChange (frobenius K p) (FrobTwist.includeLeft K p A)
    (FrobTwist.includeLeft_algebraMap K p A) r

private theorem frobeniusFormMap_smul (r : ℕ) (a : A) (ω : deRhamModule K A r) :
    frobeniusFormMap K p A r (a • ω) =
      FrobTwist.includeLeft K p A a • frobeniusFormMap K p A r ω :=
  QcrCartierLift.deRhamBaseChange_smul (frobenius K p) _ _ r a ω

theorem frobeniusFormMap_natural {B : Type} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (r : ℕ) (ω : deRhamModule K A r) :
    frobeniusFormMap K p B r (deRhamMap f r ω) =
      deRhamMap (FrobTwist.map f) r (frobeniusFormMap K p A r ω) :=
  QcrCartierLift.deRhamBaseChange_comp_deRhamMap (frobenius K p)
    (FrobTwist.includeLeft K p A) (FrobTwist.includeLeft_algebraMap K p A)
    (FrobTwist.includeLeft K p B) (FrobTwist.includeLeft_algebraMap K p B)
    f (FrobTwist.map f) (fun a ↦ (FrobTwist.map_tmul f a 1).symm) r ω

variable (F : Type) [CommRing F] [Algebra K F] [Algebra F A] [IsScalarTower K F A]

private theorem frobeniusFormMap_structure (r : ℕ) (ω : deRhamModule K F r) :
    frobeniusFormMap K p A r (deRhamMap (IsScalarTower.toAlgHom K F A) r ω) =
      deRhamMap (IsScalarTower.toAlgHom K (FrobTwist K p F) (FrobTwist K p A)) r
        (frobeniusFormMap K p F r ω) :=
  frobeniusFormMap_natural K p F (IsScalarTower.toAlgHom K F A) r ω

variable [Module.Free F A] [Module.Finite F A] [Algebra.FormallyEtale F A]

/-- Differential trace, in every degree, commutes with actual Frobenius base
change. This strengthens the scalar multiplication-trace identity. -/
theorem finiteAlgebraDiffTrace_frobenius (r : ℕ) (ω : deRhamModule K A r) :
    finiteAlgebraDiffTrace K (FrobTwist K p F) (FrobTwist K p A) r
      (frobeniusFormMap K p A r ω) =
        frobeniusFormMap K p F r (finiteAlgebraDiffTrace K F A r ω) := by
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F A r).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul a η =>
    rw [deRhamModuleBaseChange_tmul, frobeniusFormMap_smul,
      frobeniusFormMap_structure, finiteAlgebraDiffTrace_smul_map,
      finiteAlgebraDiffTrace_smul_map, frobeniusFormMap_smul,
      frobenius_multiplicationTrace_includeLeft]
  | add x y hx hy => simp only [map_add, hx, hy]

end FrobeniusDifferentialTrace

section FrobeniusFormSpan

variable (K : Type) [CommRing K] (p : ℕ) [CharP K p] [Fact p.Prime]
variable (A : Type) [CommRing A] [Algebra K A]

private noncomputable def frobeniusKaehlerMap : KaehlerDifferential K A →ₛₗ[FrobTwist.includeLeft K p A]
    KaehlerDifferential K (FrobTwist K p A) :=
  QcrCartierLift.kaehlerBaseChange (frobenius K p) (FrobTwist.includeLeft K p A)
    (FrobTwist.includeLeft_algebraMap K p A)

private theorem frobeniusKaehlerMap_baseChange (ω : KaehlerDifferential K A) :
    letI := FrobTwist.leftAlgebra K p A
    FrobTwist.kaehlerBaseChange K p A ((1 : FrobTwist K p A) ⊗ₜ[A] ω) =
      frobeniusKaehlerMap K p A ω := by
  let := FrobTwist.leftAlgebra K p A
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [FrobTwist.kaehlerBaseChange_tmul_D, one_smul]
    exact (QcrCartierLift.kaehlerBaseChange_D (frobenius K p) _ _ a).symm
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (FrobTwist K p A),
      map_smul, hx, map_smulₛₗ]
    rfl

/-- Frobenius images generate all twisted Kähler differentials. -/
private theorem frobeniusKaehlerMap_span :
    Submodule.span (FrobTwist K p A) (Set.range (frobeniusKaehlerMap K p A)) = ⊤ := by
  let := FrobTwist.leftAlgebra K p A
  rw [Submodule.eq_top_iff']
  intro ω
  obtain ⟨t, rfl⟩ := (FrobTwist.kaehlerBaseChange K p A).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul c η =>
    have ht : c ⊗ₜ[A] η = c • ((1 : FrobTwist K p A) ⊗ₜ[A] η) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, frobeniusKaehlerMap_baseChange]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨η, rfl⟩)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

private theorem frobeniusFormMap_ιMulti (r : ℕ) (v : Fin r → KaehlerDifferential K A) :
    frobeniusFormMap K p A r (exteriorPower.ιMulti A r v) =
      exteriorPower.ιMulti (FrobTwist K p A) r (fun i ↦ frobeniusKaehlerMap K p A (v i)) :=
  QcrCartierLift.deRhamBaseChange_ιMulti (frobenius K p) _ _ r v

/-- Frobenius images span the twisted exterior powers over the twisted algebra. -/
private theorem frobeniusFormMap_span_twist (r : ℕ) :
    Submodule.span (FrobTwist K p A) (Set.range (frobeniusFormMap K p A r)) = ⊤ := by
  classical
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span (FrobTwist K p A) r _
    (frobeniusKaehlerMap_span K p A)]
  apply Submodule.span_mono
  rintro _ ⟨v, hv, rfl⟩
  have hv' (j : Fin r) : ∃ w, frobeniusKaehlerMap K p A w = v j := hv ⟨j, rfl⟩
  choose w hw using hv'
  refine ⟨exteriorPower.ιMulti A r w, ?_⟩
  rw [frobeniusFormMap_ιMulti]
  congr 1
  exact funext hw

/-- The external base scalars already suffice to span all twisted forms. -/
theorem frobeniusFormMap_span (r : ℕ) :
    Submodule.span K (Set.range (frobeniusFormMap K p A r)) = ⊤ := by
  let W := Submodule.span K (Set.range (frobeniusFormMap K p A r))
  have hscalar (c : FrobTwist K p A) (η : deRhamModule K A r) :
      c • frobeniusFormMap K p A r η ∈ W := by
    induction c using FrobTwist.induction_on with
    | pure a b =>
      rw [FrobTwist.tmul_eq_smul, smul_assoc, ← frobeniusFormMap_smul]
      exact W.smul_mem b (Submodule.subset_span ⟨a • η, rfl⟩)
    | add x y hx hy =>
      rw [add_smul]
      exact W.add_mem hx hy
  have hclosed (c : FrobTwist K p A) (ω : deRhamModule K (FrobTwist K p A) r)
      (hω : ω ∈ W) : c • ω ∈ W := by
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨η, rfl⟩ := hx
      exact hscalar c η
    | zero => simpa only [smul_zero] using W.zero_mem
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact W.add_mem hx hy
    | smul k x _ hx =>
      rw [smul_comm c k]
      exact W.smul_mem k hx
  rw [Submodule.eq_top_iff']
  intro ω
  have hω : ω ∈ Submodule.span (FrobTwist K p A)
      (Set.range (frobeniusFormMap K p A r)) := by
    rw [frobeniusFormMap_span_twist]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact W.zero_mem
  | add x y _ _ hx hy => exact W.add_mem hx hy
  | smul c x _ hx => exact hclosed c x hx

private noncomputable def frobeniusKaehlerBasis {ι : Type} (b : Module.Basis ι A (KaehlerDifferential K A)) :
    Module.Basis ι (FrobTwist K p A) (KaehlerDifferential K (FrobTwist K p A)) := by
  letI := FrobTwist.leftAlgebra K p A
  exact (Algebra.TensorProduct.basis (FrobTwist K p A) b).map
    (FrobTwist.kaehlerBaseChange K p A)

private theorem frobeniusKaehlerBasis_apply {ι : Type}
    (b : Module.Basis ι A (KaehlerDifferential K A)) (i : ι) :
    frobeniusKaehlerBasis K p A b i = frobeniusKaehlerMap K p A (b i) := by
  let := FrobTwist.leftAlgebra K p A
  rw [frobeniusKaehlerBasis, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    frobeniusKaehlerMap_baseChange]

private theorem frobeniusFormMap_basis {ι : Type} [LinearOrder ι]
    (b : Module.Basis ι A (KaehlerDifferential K A)) (r : ℕ)
    (s : Set.powersetCard ι r) :
    frobeniusFormMap K p A r (b.exteriorPower r s) =
      (frobeniusKaehlerBasis K p A b).exteriorPower r s := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, frobeniusFormMap_ιMulti]
  congr 1
  funext i
  exact (frobeniusKaehlerBasis_apply K p A b _).symm

end FrobeniusFormSpan

section EtaleExteriorBasis

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
variable [Algebra.FormallyEtale A B]

private theorem kaehlerEtaleBaseChange_one (ω : KaehlerDifferential K A) :
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B ((1 : B) ⊗ₜ[A] ω) =
      kaehlerMap (IsScalarTower.toAlgHom K A B) ω := by
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [KaehlerDifferential.map_D, kaehlerMap_D]
    rfl
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, kaehlerMap_smul, hx, ← algebraMap_smul B a]
    rfl

private theorem deRhamMap_etaleBasis {ι : Type} [LinearOrder ι]
    (b : Module.Basis ι A (KaehlerDifferential K A)) (r : ℕ)
    (s : Set.powersetCard ι r) :
    deRhamMap (IsScalarTower.toAlgHom K A B) r (b.exteriorPower r s) =
      (((b.baseChange B).map
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B)).exteriorPower r) s := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, deRhamMap_ιMulti]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, kaehlerEtaleBaseChange_one]

end EtaleExteriorBasis

private theorem linearMap_zero_of_span_range {R A V W : Type} [Semiring R]
    [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module R W]
    (g : A → V) (hg : Submodule.span R (Set.range g) = ⊤)
    (f : V →ₗ[R] W) (hf : ∀ a, f (g a) = 0) (v : V) : f v = 0 := by
  have hspan : Submodule.span R (Set.range g) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hf a)
  exact hspan (by rw [hg]; trivial)

section FrobeniusProjectionResidue

variable (K L : Type) [CommRing K] [Field L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))

private theorem projectionRatFuncTopCoord_eq_coord :
    projectionRatFuncTopCoord K L b =
      ((projectionRatFuncKaehlerBasis K L b).exteriorPower 3).coord polyTopIdx := by
  classical
  let : Algebra.FormallyEtale (Polynomial L) (RatFunc L) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial L))
  apply ((projectionRatFuncKaehlerBasis K L b).exteriorPower 3).ext
  intro s
  have hs : s = polyTopIdx := polyTopIdx_eq s
  subst s
  have hm : (projectionRatFuncKaehlerBasis K L b).exteriorPower 3 polyTopIdx =
      deRhamMap (IsScalarTower.toAlgHom K (Polynomial L) (RatFunc L)) 3
        ((projectionKaehlerBasis K L b).exteriorPower 3 polyTopIdx) :=
    (deRhamMap_etaleBasis K (Polynomial L) (RatFunc L)
      (projectionKaehlerBasis K L b) 3 polyTopIdx).symm
  calc
    _ = projectionRatFuncTopCoord K L b
        (deRhamMap (IsScalarTower.toAlgHom K (Polynomial L) (RatFunc L)) 3
          ((projectionKaehlerBasis K L b).exteriorPower 3 polyTopIdx)) :=
      congrArg (projectionRatFuncTopCoord K L b) hm
    _ = 1 := by
      rw [projectionRatFuncTopCoord_map_poly]
      simp [projectionTopCoord, Module.Basis.coord_apply]
    _ = _ := by simp [Module.Basis.coord_apply]

variable (p : ℕ) [CharP K p] [Fact p.Prime]

private theorem frobeniusKaehlerBasis_parameter :
    frobeniusKaehlerBasis K p L b = projectionTwistedParameterBasis K L b p := rfl

private theorem frobeniusKaehlerBasis_projection :
    frobeniusKaehlerBasis K p (RatFunc L) (projectionRatFuncKaehlerBasis K L b) =
      projectionTwistedRatFuncBasis K L b p := rfl

/-- The concrete twisted residue is the Frobenius base change of the ordinary
residue, including the ordered exterior bases. -/
private theorem projectionTwistedResidue_frobenius (ω : deRhamModule K (RatFunc L) 3) :
    projectionTwistedResidue K L b p (frobeniusFormMap K p (RatFunc L) 3 ω) =
      frobeniusFormMap K p L 2 (projectionResidue K L b ω) := by
  classical
  let b₃ := (projectionRatFuncKaehlerBasis K L b).exteriorPower 3
  have hω : ω = b₃.coord polyTopIdx ω • b₃ polyTopIdx := by
    conv_lhs => rw [← b₃.sum_repr ω]
    rw [Finset.sum_eq_single polyTopIdx]
    · rfl
    · intro i _ hi
      exact absurd (polyTopIdx_eq i) hi
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨f, rfl⟩ : ∃ f : RatFunc L, f • b₃ polyTopIdx = ω := ⟨_, hω.symm⟩
  have hc : projectionRatFuncTopCoord K L b (f • b₃ polyTopIdx) = f := by
    rw [projectionRatFuncTopCoord_eq_coord]
    simp [b₃, Module.Basis.coord_apply]
  change projectionTwistedResidue K L b p
      (frobeniusFormMap K p (RatFunc L) 3 (f • b₃ polyTopIdx)) =
    frobeniusFormMap K p L 2
      (projectionLaurentCoefficient K L (-1)
        (projectionRatFuncTopCoord K L b (f • b₃ polyTopIdx)) • b.exteriorPower 2 pfaffianTopIdx)
  rw [hc, frobeniusFormMap_smul, frobeniusFormMap_smul, frobeniusFormMap_basis]
  rw [frobeniusKaehlerBasis_projection, frobeniusFormMap_basis,
    frobeniusKaehlerBasis_parameter]
  exact projectionTwistedResidue_includeLeft K L b p f

/-- Differential trace and Laurent residue commute with Frobenius along a
compatible square of algebra maps. -/
private theorem projectionTwistedResidue_frobenius_of_square
    (A D D' : Type) [CommRing A] [CommRing D] [CommRing D']
    [Algebra K A] [Algebra (RatFunc L) A] [IsScalarTower K (RatFunc L) A]
    [Module.Free (RatFunc L) A] [Module.Finite (RatFunc L) A]
    [Algebra.FormallyEtale (RatFunc L) A] [Algebra K D] [Algebra K D']
    (g : D →ₐ[K] A) (g' : D' →ₐ[K] FrobTwist K p A)
    (e : FrobTwist K p D →ₐ[K] D')
    (hsq : g'.comp e = FrobTwist.map g) (ω : deRhamModule K D 3) :
    projectionTwistedResidue K L b p
      (finiteAlgebraDiffTrace K (FrobTwist K p (RatFunc L)) (FrobTwist K p A) 3
        (deRhamMap g' 3 (deRhamMap e 3 (frobeniusFormMap K p D 3 ω)))) =
      frobeniusFormMap K p L 2
        (projectionResidue K L b
          (finiteAlgebraDiffTrace K (RatFunc L) A 3 (deRhamMap g 3 ω))) := by
  rw [← deRhamMap_comp_apply, hsq, ← frobeniusFormMap_natural,
    finiteAlgebraDiffTrace_frobenius, projectionTwistedResidue_frobenius]

/-- Ordinary regularity transfers to all forms on a Frobenius-twisted chart. -/
private theorem twistedResidue_regular_of_frobenius
    (A D D' : Type) [CommRing A] [CommRing D] [CommRing D']
    [Algebra K A] [Algebra (RatFunc L) A] [IsScalarTower K (RatFunc L) A]
    [Module.Free (RatFunc L) A] [Module.Finite (RatFunc L) A]
    [Algebra.FormallyEtale (RatFunc L) A] [Algebra K D] [Algebra K D']
    (g : D →ₐ[K] A) (g' : D' →ₐ[K] FrobTwist K p A)
    (e : FrobTwist K p D ≃ₐ[K] D')
    (hsq : g'.comp e.toAlgHom = FrobTwist.map g)
    (hreg : ∀ θ : deRhamModule K D 3, projectionResidue K L b
      (finiteAlgebraDiffTrace K (RatFunc L) A 3 (deRhamMap g 3 θ)) = 0)
    (θ : deRhamModule K D' 3) :
    projectionTwistedResidue K L b p
      (finiteAlgebraDiffTrace K (FrobTwist K p (RatFunc L)) (FrobTwist K p A) 3
        (deRhamMap g' 3 θ)) = 0 := by
  let f : deRhamModule K (FrobTwist K p D) 3 →ₗ[K]
      deRhamModule K (FrobTwist K p L) 2 :=
    (projectionTwistedResidue K L b p).comp
      (((finiteAlgebraDiffTrace K (FrobTwist K p (RatFunc L)) (FrobTwist K p A) 3).restrictScalars
        K).comp (deRhamMap (g'.comp e.toAlgHom) 3))
  have hf : ∀ ω, f ω = 0 := linearMap_zero_of_span_range
    (frobeniusFormMap K p D 3) (frobeniusFormMap_span K p D 3) f (by
    intro ω
    change projectionTwistedResidue K L b p
      (finiteAlgebraDiffTrace K (FrobTwist K p (RatFunc L)) (FrobTwist K p A) 3
        (deRhamMap (g'.comp e.toAlgHom) 3 (frobeniusFormMap K p D 3 ω))) = 0
    rw [hsq, ← frobeniusFormMap_natural, finiteAlgebraDiffTrace_frobenius,
      projectionTwistedResidue_frobenius, hreg, map_zero])
  obtain ⟨ω, rfl⟩ := (deRhamFormEquiv K _ e 3).surjective θ
  have h := hf ω
  change projectionTwistedResidue K L b p
    (finiteAlgebraDiffTrace K (FrobTwist K p (RatFunc L)) (FrobTwist K p A) 3
      (deRhamMap (g'.comp e.toAlgHom) 3 ω)) = 0 at h
  rw [deRhamMap_comp_apply] at h
  exact h

end FrobeniusProjectionResidue

section TwistedResidueCurve

private theorem genericFromOverlap_chart0 {K L B : Type} [CommRing K] [CommRing L] [CommRing B]
    [Algebra K L] [Algebra K B] (t : Fin 42 → L) (g : Family.OverlapRing t 0 →ₐ[K] B)
    (a : Family.AffineRing t 0) :
    g ((overlapSecEquiv (K := K) t).symm
      (secRes (curveStructure (K := K) t) inf_le_left (chartSecEquiv (K := K) t 0 a))) =
        g (Family.localize t 0 a) := by
  rw [overlapSecEquiv_res0, AlgEquiv.symm_apply_apply]

private theorem genericFromOverlap_chart1 {K L B : Type} [CommRing K] [CommRing L] [CommRing B]
    [Algebra K L] [Algebra K B] (t : Fin 42 → L) (g : Family.OverlapRing t 0 →ₐ[K] B)
    (a : Family.AffineRing t 1) :
    g ((overlapSecEquiv (K := K) t).symm
      (secRes (curveStructure (K := K) t) inf_le_right (chartSecEquiv (K := K) t 1 a))) =
        g (Family.overlapRight t a) := by
  rw [overlapSecEquiv_res1, AlgEquiv.symm_apply_apply]

private theorem chartOverlapLe {R : Type} [CommRing R] (t : Fin 42 → R) (i : Fin 2) :
    Family.chartOpen t 0 ⊓ Family.chartOpen t 1 ≤ Family.chartOpen t i := by
  exact (Fin.forall_fin_two
    (p := fun i ↦ Family.chartOpen t 0 ⊓ Family.chartOpen t 1 ≤ Family.chartOpen t i)).mpr
    ⟨inf_le_left, inf_le_right⟩ i

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

local notation "Kp" => GenericFieldModP p
local notation "Lp" => PfaffianFieldModP p
local notation "tp" => parametersModP p
local notation "tf" => parametersFrobModP p

private noncomputable def ordinaryChartGenericMap (i : Fin 2) :
    Family.AffineRing tp i →ₐ[Kp] CurveFiberModP p :=
  (genericFiberMapModP p).comp
    ((secRes (curveToKModP p) (chartOverlapLe tp i)).comp
      (reducedChartSecEquiv p i).toAlgHom)

private noncomputable def twistedChartGenericMap (i : Fin 2) :
    Sec (curveToKFrobModP p) (Family.chartOpen tf i) →ₐ[Kp]
      FrobTwist Kp p (CurveFiberModP p) :=
  (twistedGenericFiberMapModP p).comp
    (secRes (curveToKFrobModP p) (chartOverlapLe tf i))

private noncomputable def frobeniusChartSecEquiv (i : Fin 2) :
    FrobTwist Kp p (Family.AffineRing tp i) ≃ₐ[Kp]
      Sec (curveToKFrobModP p) (Family.chartOpen tf i) := by
  letI := FrobTwist.leftAlgebra Kp p Lp
  let e : Family.AffineRing tf i ≃ₐ[Kp]
      Sec (curveToKFrobModP p) (Family.chartOpen tf i) := chartSecEquiv (K := Kp) tf i
  exact ((curveAffineFrobeniusEquiv Kp p Lp tp i).restrictScalars Kp).trans e

private theorem ordinaryChartGenericMap_zero (a : Family.AffineRing tp 0) :
    ordinaryChartGenericMap p 0 a = curveAffineToFiberModP p a :=
  genericFiberMapModP_chart0 p a

private theorem ordinaryChartGenericMap_one (a : Family.AffineRing tp 1) :
    ordinaryChartGenericMap p 1 a = overlapToFiberModP p (Family.overlapRight tp a) :=
  genericFiberMapModP_chart1 p a

private theorem frobeniusChartGeneric_zero (a : Family.AffineRing tp 0) :
    twistedChartGenericMap p 0
      (frobeniusChartSecEquiv p 0 (FrobTwist.includeLeft Kp p _ a)) =
        FrobTwist.includeLeft Kp p (CurveFiberModP p) (ordinaryChartGenericMap p 0 a) := by
  let := FrobTwist.leftAlgebra Kp p Lp
  calc
    _ = twistedOverlapToFiberModP p
        (Family.localize tf 0 (curveAffineFrobeniusEquiv Kp p Lp tp 0
          (FrobTwist.includeLeft Kp p _ a))) :=
      genericFromOverlap_chart0 tf (twistedOverlapToFiberModP p) _
    _ = twistedOverlapToFiberModP p
        (curveOverlapFrobeniusEquiv Kp p Lp tp 0
          (FrobTwist.includeLeft Kp p _ (Family.localize tp 0 a))) :=
      congrArg (twistedOverlapToFiberModP p)
        (curveOverlapFrobeniusEquiv_localize Kp p Lp tp 0 a).symm
    _ = FrobTwist.includeLeft Kp p (CurveFiberModP p)
        (overlapToFiberModP p (Family.localize tp 0 a)) :=
      twistedOverlapToFiberModP_baseChange p _
    _ = _ := by rw [overlapToFiberModP_localize, ordinaryChartGenericMap_zero]

end TwistedResidueCurve

open AlgebraicGeometry CategoryTheory in
private theorem residue_regular_chart {K : Type} [CommRing K] {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : Fin 2 → X.Opens)
    (hU : ∀ i, U 0 ⊓ U 1 ≤ U i) (r : ℕ)
    {T : Type} [AddCommGroup T] [Module K T]
    (R : TwoOpenResidue sX (U 0) (U 1) r T) (i : Fin 2)
    (θ : deRhamSec sX (U i) r) :
    R.residue (deRhamSecRes sX (hU i) r θ) = 0 :=
  (show ∀ i, ∀ θ : deRhamSec sX (U i) r,
      R.residue (deRhamSecRes sX (hU i) r θ) = 0 from
    Fin.forall_fin_two.mpr ⟨R.regular₀, R.regularInf⟩) i θ

section TwistedResidueAssembly

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

local notation "Kp" => GenericFieldModP p
local notation "Lp" => PfaffianFieldModP p
local notation "tp" => parametersModP p
local notation "tf" => parametersFrobModP p

private theorem frobeniusChartGeneric_one (a : Family.AffineRing tp 1) :
    twistedChartGenericMap p 1
      (frobeniusChartSecEquiv p 1 (FrobTwist.includeLeft Kp p _ a)) =
        FrobTwist.includeLeft Kp p (CurveFiberModP p) (ordinaryChartGenericMap p 1 a) := by
  let := FrobTwist.leftAlgebra Kp p Lp
  calc
    _ = twistedOverlapToFiberModP p
        (Family.overlapRight tf (curveAffineFrobeniusEquiv Kp p Lp tp 1
          (FrobTwist.includeLeft Kp p _ a))) :=
      genericFromOverlap_chart1 tf (twistedOverlapToFiberModP p) _
    _ = twistedOverlapToFiberModP p
        (curveOverlapFrobeniusEquiv Kp p Lp tp 0
          (FrobTwist.includeLeft Kp p _ (Family.overlapRight tp a))) :=
      congrArg (twistedOverlapToFiberModP p)
        (curveOverlapFrobeniusEquiv_changeChart Kp p Lp tp 0 a).symm
    _ = FrobTwist.includeLeft Kp p (CurveFiberModP p)
        (overlapToFiberModP p (Family.overlapRight tp a)) :=
      twistedOverlapToFiberModP_baseChange p _
    _ = _ := by rw [ordinaryChartGenericMap_one]

private theorem frobeniusChartGeneric_square (i : Fin 2) :
    (twistedChartGenericMap p i).comp (frobeniusChartSecEquiv p i).toAlgHom =
      FrobTwist.map (ordinaryChartGenericMap p i) := by
  have h : ∀ (i : Fin 2) (a : Family.AffineRing tp i),
      twistedChartGenericMap p i
        (frobeniusChartSecEquiv p i (FrobTwist.includeLeft Kp p _ a)) =
          FrobTwist.includeLeft Kp p (CurveFiberModP p) (ordinaryChartGenericMap p i a) :=
    Fin.forall_fin_two.mpr ⟨frobeniusChartGeneric_zero p, frobeniusChartGeneric_one p⟩
  exact QcrCartierLift.frobTwist_algHom_ext p (fun a ↦
    (h i a).trans (FrobTwist.map_tmul (ordinaryChartGenericMap p i) a 1).symm)

attribute [local irreducible] curveToKModP curveToKFrobModP

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

private theorem ordinaryChartResidue_regular (hgood : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
    (i : Fin 2) (θ : deRhamModule Kp (Family.AffineRing tp i) 3) :
    projectionResidue Kp Lp (pfaffianKaehlerBasisModP p)
      (finiteAlgebraDiffTrace Kp (RatFunc Lp) (CurveFiberModP p) 3
        (deRhamMap (ordinaryChartGenericMap p i) 3 θ)) = 0 := by
  exact (congrArg (fun η : deRhamModule Kp (CurveFiberModP p) 3 ↦
    projectionResidue Kp Lp (pfaffianKaehlerBasisModP p)
      (finiteAlgebraDiffTrace Kp (RatFunc Lp) (CurveFiberModP p) 3 η))
    (deRhamMap_comp3_of_eq (reducedChartSecEquiv p i).toAlgHom
      (secRes (curveToKModP p) (chartOverlapLe tp i)) (genericFiberMapModP p)
      (k := ordinaryChartGenericMap p i) rfl 3 θ).symm).trans
        (residue_regular_chart (curveToKModP p) (Family.chartOpen tp)
          (chartOverlapLe tp) 3 (ordinaryTwoOpenResidueModP p hgood) i
          (deRhamMap (reducedChartSecEquiv p i).toAlgHom 3 θ))

private theorem twistedOverlapResidueModP_chart
    (hgood : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) (i : Fin 2)
    (θ : deRhamSec (curveToKFrobModP p) (Family.chartOpen tf i) 3) :
    twistedOverlapResidueModP p
      (deRhamSecRes (curveToKFrobModP p) (chartOverlapLe tf i) 3 θ) = 0 := by
  have h := twistedResidue_regular_of_frobenius Kp Lp (pfaffianKaehlerBasisModP p) p
    (CurveFiberModP p) (Family.AffineRing tp i)
    (Sec (curveToKFrobModP p) (Family.chartOpen tf i))
    (ordinaryChartGenericMap p i) (twistedChartGenericMap p i) (frobeniusChartSecEquiv p i)
    (frobeniusChartGeneric_square p i) (ordinaryChartResidue_regular p hgood i) θ
  change projectionTwistedResidue Kp Lp (pfaffianKaehlerBasisModP p) p
    (finiteAlgebraDiffTrace Kp (FrobTwist Kp p (RatFunc Lp))
      (FrobTwist Kp p (CurveFiberModP p)) 3
      (deRhamMap (twistedGenericFiberMapModP p) 3
        (deRhamMap (secRes (curveToKFrobModP p) (chartOverlapLe tf i)) 3 θ))) = 0
  simpa only [twistedChartGenericMap, deRhamMap_comp_apply] using h

/-- The Frobenius-twisted overlap residue vanishes on both actual curve charts. -/
noncomputable def twistedTwoOpenResidueModP (hgood : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) :
    TwoOpenResidue (curveToKFrobModP p) (Family.chartOpen tf 0) (Family.chartOpen tf 1) 3
      (deRhamModule Kp (FrobTwist Kp p Lp) 2) where
  residue := twistedOverlapResidueModP p
  regular₀ := twistedOverlapResidueModP_chart p hgood 0
  regularInf := twistedOverlapResidueModP_chart p hgood 1

end TwistedResidueAssembly

private theorem algHom_cancel_equiv {K A B C D : Type} [CommRing K]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f : A →ₐ[K] B) (e : A ≃ₐ[K] C) (e' : C ≃ₐ[K] D) :
    ((f.comp e.symm.toAlgHom).comp e'.symm.toAlgHom).comp (e.trans e').toAlgHom = f := by
  apply AlgHom.ext
  intro a
  exact congrArg f ((congrArg e.symm (e'.symm_apply_apply (e a))).trans (e.symm_apply_apply a))

section FrobeniusOverlapComparison

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

local notation "Kp" => GenericFieldModP p
local notation "Lp" => PfaffianFieldModP p
local notation "tp" => parametersModP p
local notation "tf" => parametersFrobModP p

noncomputable def reducedOverlapSecEquiv : Family.OverlapRing tp 0 ≃ₐ[Kp]
    Sec (curveToKModP p) (Family.chartOpen tp 0 ⊓ Family.chartOpen tp 1) :=
  overlapSecEquiv (K := Kp) tp

noncomputable def frobeniusOverlapRingSecEquiv : FrobTwist Kp p (Family.OverlapRing tp 0) ≃ₐ[Kp]
    Sec (curveToKFrobModP p) (Family.chartOpen tf 0 ⊓ Family.chartOpen tf 1) := by
  letI := FrobTwist.leftAlgebra Kp p Lp
  let e : Family.OverlapRing tf 0 ≃ₐ[Kp]
      Sec (curveToKFrobModP p) (Family.chartOpen tf 0 ⊓ Family.chartOpen tf 1) :=
    overlapSecEquiv (K := Kp) tf
  exact ((curveOverlapFrobeniusEquiv Kp p Lp tp 0).restrictScalars Kp).trans e

private theorem ordinaryOverlapGeneric_square :
    (genericFiberMapModP p).comp (reducedOverlapSecEquiv p).toAlgHom =
      overlapToFiberModP p := by
  apply AlgHom.ext
  intro a
  exact congrArg (overlapToFiberModP p)
    ((overlapSecEquiv (K := Kp) tp).symm_apply_apply a)

theorem frobeniusOverlapGeneric_square :
    (twistedGenericFiberMapModP p).comp (frobeniusOverlapRingSecEquiv p).toAlgHom =
      FrobTwist.map (overlapToFiberModP p) := by
  let := FrobTwist.leftAlgebra Kp p Lp
  exact algHom_cancel_equiv (FrobTwist.map (overlapToFiberModP p))
    ((curveOverlapFrobeniusEquiv Kp p Lp tp 0).restrictScalars Kp)
    (overlapSecEquiv (K := Kp) tf)

attribute [local irreducible] curveToKModP curveToKFrobModP

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

private theorem twistedOverlapResidueModP_frobenius
    (ω : deRhamModule Kp (Family.OverlapRing tp 0) 3) :
    twistedOverlapResidueModP p
      (deRhamMap (frobeniusOverlapRingSecEquiv p).toAlgHom 3
        (frobeniusFormMap Kp p (Family.OverlapRing tp 0) 3 ω)) =
      frobeniusFormMap Kp p Lp 2
        (overlapResidueModP p (deRhamMap (reducedOverlapSecEquiv p).toAlgHom 3 ω)) := by
  have ho := (congrArg (fun f ↦ deRhamMap f 3 ω) (ordinaryOverlapGeneric_square p)).symm.trans
    (deRhamMap_comp_apply (genericFiberMapModP p) (reducedOverlapSecEquiv p).toAlgHom 3 ω)
  have h := projectionTwistedResidue_frobenius_of_square Kp Lp
    (pfaffianKaehlerBasisModP p) p (CurveFiberModP p) (Family.OverlapRing tp 0)
    (Sec (curveToKFrobModP p) (Family.chartOpen tf 0 ⊓ Family.chartOpen tf 1))
    (overlapToFiberModP p) (twistedGenericFiberMapModP p)
    (frobeniusOverlapRingSecEquiv p).toAlgHom (frobeniusOverlapGeneric_square p) ω
  exact h.trans (congrArg (fun z ↦ frobeniusFormMap Kp p Lp 2
    (projectionResidue Kp Lp (pfaffianKaehlerBasisModP p)
      (finiteAlgebraDiffTrace Kp (RatFunc Lp) (CurveFiberModP p) 3 z))) ho)

/-- Frobenius base change of a differential form on the ordinary curve overlap. -/
noncomputable def frobeniusOverlapFormMap (r : ℕ)
    (ω : deRhamSec (curveToKModP p) (Family.chartOpen tp 0 ⊓ Family.chartOpen tp 1) r) :
    deRhamSec (curveToKFrobModP p) (Family.chartOpen tf 0 ⊓ Family.chartOpen tf 1) r :=
  deRhamMap (frobeniusOverlapRingSecEquiv p).toAlgHom r
    (frobeniusFormMap Kp p (Family.OverlapRing tp 0) r
      (deRhamMap (reducedOverlapSecEquiv p).symm.toAlgHom r ω))

theorem twistedOverlapResidueModP_baseChange
    (ω : deRhamSec (curveToKModP p) (Family.chartOpen tp 0 ⊓ Family.chartOpen tp 1) 3) :
    twistedOverlapResidueModP p (frobeniusOverlapFormMap p 3 ω) =
      frobeniusFormMap Kp p Lp 2 (overlapResidueModP p ω) := by
  exact (twistedOverlapResidueModP_frobenius p
    (deRhamMap (reducedOverlapSecEquiv p).symm.toAlgHom 3 ω)).trans
      (congrArg (fun η ↦ frobeniusFormMap Kp p Lp 2 (overlapResidueModP p η))
        ((deRhamFormEquiv Kp _ (reducedOverlapSecEquiv p) 3).apply_symm_apply ω))

omit [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)] in
theorem twistedTraceFormModP_eq_frobeniusFormMap (M : ConcreteSpreadModel)
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) (a : Fin 33) :
    twistedTraceFormModP M p hΔp a =
      frobeniusFormMap Kp p Lp 2 (M.traceFormModP p hΔp a) := by
  change _ = frobeniusFormMap Kp p Lp 2
    (M.traceCoeffModP p Fact.out hΔp a •
      (pfaffianKaehlerBasisModP p).exteriorPower 2 pfaffianTopIdx)
  rw [frobeniusFormMap_smul, frobeniusFormMap_basis]
  rfl

end FrobeniusOverlapComparison

end QcrCartierSealed
