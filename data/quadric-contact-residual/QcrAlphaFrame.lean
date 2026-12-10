import Proposal.QcrHypersurfaceFinal
import Proposal.QcrGysinBT

/-!
# QcrAlphaFrame

Consolidated module combining: `QcrAlphaFrameBase`, `QcrAlphaFrameResidue`, `QcrAlphaFrameChart`.
-/

set_option autoImplicit false

section

/-!
# Local algebra for the geometric Griffiths frame

The geometric Euler-pole frame has a two-slot logarithmic residue representative on the
Jacobian affine cover. Its overlap component pulls back to the negative Griffiths cochain
on the incidence curve, giving a single unit normalization for all thirty-three frame classes.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrSymbols QcrGriffithsBridge QcrHypersurfaceResidue
open QcrHypersurfaceBridge QcrHypersurfaceFinal

namespace QcrAlphaFrameChart

abbrev frameNumerator (a : Fin 33) : GenericSpatialPoly :=
  QcrMonomials.orbitPoly GenericField (QcrMonomials.B6 a)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] QcrGysinClass.genericCurveToProjective
  QcrGysinClass.genericCurveToX QcrCurveIncidence.genericCurveChart

/-- The geometric frame uses the specified pole-order-two numerators. -/
theorem alphaFrame_HdR_eq_residue_poleClass (a : Fin 33) :
    alphaFrame_HdR a = residueX (eulerU5Equiv.symm
      (Euler.poleClass 1 (frameNumerator a)
        (alphaFrameNumerator_homogeneous a))) :=
  congrArg (fun z ↦ residueX (eulerU5Equiv.symm z)) (alphaFrameEuler_eq_poleClass a)

section PoleCorrection

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

/-- The simple-pole primitive whose denominator is invertible on the complement. -/
def simplePolePrimitive {f : A →ₐ[K] B} {t : A} (hu : IsUnit (f t))
    (p : ℕ) (α : deRhamModule K A p) : deRhamModule K B p :=
  (↑hu.unit⁻¹ : B) • deRhamMap f p α

lemma simplePolePrimitive_spec {f : A →ₐ[K] B} {t : A} (hu : IsUnit (f t))
    (p : ℕ) (α : deRhamModule K A p) :
    f t • simplePolePrimitive hu p α = deRhamMap f p α := by
  have hu' : f t * (↑hu.unit⁻¹ : B) = 1 := by
    simpa only [IsUnit.unit_spec] using Units.mul_inv hu.unit
  exact (smul_smul _ _ _).trans
    ((congrArg (fun r : B ↦ r • deRhamMap f p α) hu').trans (one_smul _ _))

/-- A degreewise zero de Rham module stays zero after principal localization. -/
lemma deRham_eq_zero_of_localization {f : A →ₐ[K] B} {t : A}
    (hf : IsAlgLocAway f t) (p : ℕ) (hA : ∀ η : deRhamModule K A p, η = 0)
    (ω : deRhamModule K B p) : ω = 0 := by
  obtain ⟨n, η, hη⟩ := hf.deRham_surj p ω
  apply (hf.map_unit.pow n).smul_left_cancel.mp
  exact hη.trans ((congrArg (deRhamMap f p) (hA η)).trans
    ((deRhamMap f p).map_zero.trans (smul_zero _).symm))

/-- Degreewise de Rham vanishing is invariant under an algebra isomorphism. -/
lemma deRham_eq_zero_of_algEquiv (e : A ≃ₐ[K] B) (p : ℕ)
    (hA : ∀ η : deRhamModule K A p, η = 0) (ω : deRhamModule K B p) : ω = 0 := by
  have h : deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p ω) = ω := by
    rw [← deRhamMap_comp_apply, AlgEquiv.comp_symm, deRhamMap_id, LinearMap.id_apply]
  exact h.symm.trans ((congrArg (deRhamMap e.toAlgHom p)
    (hA (deRhamMap e.symm.toAlgHom p ω))).trans (deRhamMap e.toAlgHom p).map_zero)

/-- A double-pole form with the specified normal numerator. -/
def doublePoleForm {f : A →ₐ[K] B} {t : A} (hu : IsUnit (f t))
    (p : ℕ) (α : deRhamModule K A p) : deRhamModule K B (p + 1) :=
  (↑hu.unit⁻¹ : B) ^ 2 • deRhamMap f (p + 1) (dtWedge (K := K) t p α)

lemma doublePoleForm_spec {f : A →ₐ[K] B} {t : A} (hu : IsUnit (f t))
    (p : ℕ) (α : deRhamModule K A p) :
    f t ^ 2 • doublePoleForm hu p α =
      deRhamMap f (p + 1) (dtWedge (K := K) t p α) := by
  have h : f t * (↑hu.unit⁻¹ : B) = 1 := by
    simpa only [IsUnit.unit_spec] using Units.mul_inv hu.unit
  have hpow : f t ^ 2 * (↑hu.unit⁻¹ : B) ^ 2 = 1 := by
    rw [← mul_pow, h, one_pow]
  exact (smul_smul _ _ _).trans
    ((congrArg (fun r : B ↦ r • deRhamMap f (p + 1) (dtWedge (K := K) t p α)) hpow).trans
      (one_smul _ _))

/-- The product rule with a degree-zero coefficient, in a fixed exterior degree. -/
lemma deRhamDiff_smul_one (r : B) (p : ℕ) (ζ : deRhamModule K B p) :
    deRhamDiff K B p (r • ζ) =
      dtWedge (K := K) r p ζ + r • deRhamDiff K B p ζ := by
  apply Subtype.ext
  change deRhamTotalDiff K B (r • ζ.val) =
    ExteriorAlgebra.ι B (KaehlerDifferential.D K B r) * ζ.val +
      r • deRhamTotalDiff K B ζ.val
  simpa using deRhamTotalDiff_pow_smul (K := K) r 1 ζ.val

lemma dtWedge_square_zero (t : A) (p : ℕ) (η : deRhamModule K A p) :
    dtWedge (K := K) t (p + 1) (dtWedge (K := K) t p η) = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) *
    (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.val) = 0
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

lemma deRhamDiff_dtWedge (t : A) (p : ℕ) (η : deRhamModule K A p) :
    deRhamDiff K A (p + 1) (dtWedge (K := K) t p η) =
      -dtWedge (K := K) t (p + 1) (deRhamDiff K A p η) := by
  apply Subtype.ext
  change deRhamTotalDiff K A
      (ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * η.val) =
    -(ExteriorAlgebra.ι A (KaehlerDifferential.D K A t) * deRhamTotalDiff K A η.val)
  rw [deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, zero_mul, zero_add,
    deRhamParity_ι, neg_mul]

/-- A simple pole with numerator `dt ∧ η + t γ` is logarithmic. -/
lemma logForms_of_normal_numerator {f : A →ₐ[K] B} {t : A} (hu : IsUnit (f t))
    (p : ℕ) (η : deRhamModule K A p) (γ : deRhamModule K A (p + 1))
    (ω : deRhamModule K B (p + 1))
    (hω : f t • ω = deRhamMap f (p + 1) (dtWedge (K := K) t p η + t • γ)) :
    ω ∈ logForms (K := K) f t (p + 1) := by
  refine ⟨⟨dtWedge (K := K) t p η + t • γ, hω.symm⟩, ?_⟩
  have hdt' := congrArg (dtWedge (K := K) (f t) (p + 1)) hω
  simp only [map_smul, map_add, deRhamMap_dtWedge,
    deRhamMap_smul, dtWedge_square_zero, zero_add] at hdt'
  have hdt : dtWedge (K := K) (f t) (p + 1) ω =
      deRhamMap f (p + 2) (dtWedge (K := K) t (p + 1) γ) := by
    apply hu.smul_left_cancel.mp
    simpa only [deRhamMap_dtWedge] using hdt'
  have hd : dtWedge (K := K) (f t) (p + 1) ω +
      f t • deRhamDiff K B (p + 1) ω =
      deRhamMap f (p + 2)
        (deRhamDiff K A (p + 1) (dtWedge (K := K) t p η + t • γ)) :=
    (deRhamDiff_smul_one (f t) (p + 1) ω).symm.trans
      ((congrArg (deRhamDiff K B (p + 1)) hω).trans
        (deRhamMap_diff f (p + 1) (dtWedge (K := K) t p η + t • γ)).symm)
  let ηd := -dtWedge (K := K) t (p + 1) (deRhamDiff K A p η) +
    t • deRhamDiff K A (p + 1) γ
  have hnum : deRhamDiff K A (p + 1) (dtWedge (K := K) t p η + t • γ) =
      dtWedge (K := K) t (p + 1) γ + ηd := by
    rw [map_add, deRhamDiff_dtWedge, deRhamDiff_smul_one]
    dsimp only [ηd]
    abel
  have hm := (congrArg (deRhamMap f (p + 2)) hnum).trans
    ((deRhamMap f (p + 2)).map_add (dtWedge (K := K) t (p + 1) γ) ηd)
  have heq := (congrArg (fun ζ ↦ ζ + f t • deRhamDiff K B (p + 1) ω) hdt.symm).trans
    (hd.trans hm)
  exact ⟨ηd, (add_left_cancel heq).symm⟩

/-- Clearing a double pole after adding the derivative of a simple-pole primitive. -/
theorem pole_two_correction {f : A →ₐ[K] B} {t : A} (hu : IsUnit (f t)) (p : ℕ)
    (α : deRhamModule K A p) (ζ : deRhamModule K B p)
    (ω : deRhamModule K B (p + 1))
    (hζ : f t • ζ = deRhamMap f p α)
    (hω : f t ^ 2 • ω = deRhamMap f (p + 1) (dtWedge (K := K) t p α)) :
    f t • (ω + deRhamDiff K B p ζ) = deRhamMap f (p + 1) (deRhamDiff K A p α) := by
  have hd : dtWedge (K := K) (f t) p ζ + f t • deRhamDiff K B p ζ =
      deRhamMap f (p + 1) (deRhamDiff K A p α) :=
    (deRhamDiff_smul_one (f t) p ζ).symm.trans
      ((congrArg (deRhamDiff K B p) hζ).trans (deRhamMap_diff f p α).symm)
  have hw : f t ^ 2 • ω = f t • dtWedge (K := K) (f t) p ζ :=
    hω.trans ((deRhamMap_dtWedge f t p α).trans
      ((congrArg (dtWedge (K := K) (f t) p) hζ.symm).trans
        (map_smul (dtWedge (K := K) (f t) p) (f t) ζ)))
  have hs : f t ^ 2 • (ω + deRhamDiff K B p ζ) =
      f t • deRhamMap f (p + 1) (deRhamDiff K A p α) := by
    calc
      _ = f t ^ 2 • ω + f t ^ 2 • deRhamDiff K B p ζ := smul_add _ _ _
      _ = f t • dtWedge (K := K) (f t) p ζ +
          f t • (f t • deRhamDiff K B p ζ) := by rw [hw, smul_smul, ← pow_two]
      _ = f t • (dtWedge (K := K) (f t) p ζ + f t • deRhamDiff K B p ζ) :=
        (smul_add _ _ _).symm
      _ = _ := congrArg (fun x ↦ f t • x) hd
  apply hu.smul_left_cancel.mp
  simpa only [pow_two, mul_smul] using hs

/-- The corrected double-pole form is logarithmic when the original form is closed. -/
theorem pole_two_correction_mem_logForms {f : A →ₐ[K] B} {t : A}
    (hu : IsUnit (f t)) (p : ℕ) (α : deRhamModule K A p) (ζ : deRhamModule K B p)
    (ω : deRhamModule K B (p + 1))
    (hζ : f t • ζ = deRhamMap f p α)
    (hω : f t ^ 2 • ω = deRhamMap f (p + 1) (dtWedge (K := K) t p α))
    (hclosed : deRhamDiff K B (p + 1) ω = 0) :
    ω + deRhamDiff K B p ζ ∈ logForms (K := K) f t (p + 1) := by
  refine ⟨⟨deRhamDiff K A p α, (pole_two_correction hu p α ζ ω hζ hω).symm⟩, ?_⟩
  refine ⟨0, ?_⟩
  have hdd : deRhamDiff K B (p + 1) (deRhamDiff K B p ζ) = 0 :=
    LinearMap.congr_fun (deRhamDiff_comp_eq_zero K B p) ζ
  rw [map_zero, map_add, hclosed, hdd, add_zero, smul_zero]

end PoleCorrection

section EvaluatedEulerIdentity

open QcrEtaleCharts QcrHodgeFrame

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- The coordinate-volume term left over in the ambient Euler gradient identity. -/
def evaluatedNormalFour (z : Fin 6 → A) (i j : Fin 6) : deRhamModule K A 4 :=
  exteriorPower.map 4 (coordinateDifferentialMap K z)
    (contractExteriorPower (coordinateCovector A j) 4
      (contractExteriorPower (coordinateCovector A i) 5 (freeCoordinateVolume A)))

/-- The off-divisor Euler identity retains a regular multiple of the local equation. -/
lemma evaluatedEuler_gradient (z v : Fin 6 → A) (t q : A)
    (hE : ∑ k, z k * v k = t * q)
    (hD : coordinateDifferentialMap K z v = KaehlerDifferential.D K A t)
    (i j : Fin 6) :
    v i • evaluatedEulerOne K z j - v j • evaluatedEulerOne K z i +
        dtWedge (K := K) t 3 (evaluatedEulerTwo K z i j) =
      t • (q • evaluatedNormalFour (K := K) z i j) := by
  apply Subtype.ext
  have h := congrArg (ExteriorAlgebra.map (coordinateDifferentialMap K z))
    (freeResidueOne_gradient z v i j)
  simpa only [map_add, map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι,
    hD, hE, smul_smul, evaluatedNormalFour, evaluatedEulerOne, evaluatedEulerTwo,
    exteriorPower.coe_map, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    dtWedge, contractExteriorPower, LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk] using h

/-- A contracted coordinate volume still contains every other coordinate differential. -/
lemma normalized_volume_contraction_zero
    {N : Type} [AddCommGroup N] [Module A N]
    (f : QcrEtaleCharts.AmbientCotangent A →ₗ[A] N)
    (ia : QcrEtaleCharts.ChartIdx)
    (hf : f (Pi.basisFun A (Fin 6) ia.val.2) = 0) :
    ExteriorAlgebra.map f
      (CliffordAlgebra.contractLeft (QcrEtaleCharts.coordinateCovector A ia.val.1)
        (QcrEtaleCharts.freeCoordinateVolume A).val) = 0 := by
  let e := Pi.basisFun A (Fin 6) ia.val.2
  let V := (QcrEtaleCharts.freeCoordinateVolume A).val
  have hv : ExteriorAlgebra.ι A e * V = 0 := by
    have he : ExteriorAlgebra.ι A e ∈ ⋀[A]^1 (QcrEtaleCharts.AmbientCotangent A) := by
      simp
    exact congrArg Subtype.val
      (QcrEtaleCharts.ambientForm_eq_zero 7 (by decide)
        ⟨_, SetLike.GradedMul.mul_mem he (QcrEtaleCharts.freeCoordinateVolume A).property⟩)
  have hi := congrArg
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (QcrEtaleCharts.AmbientCotangent A)))
      (QcrEtaleCharts.coordinateCovector A ia.val.1)) hv
  simp [CliffordAlgebra.contractLeft_ι_mul, QcrEtaleCharts.coordinateCovector_apply,
    e, ia.property] at hi
  have ha := congrArg
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (QcrEtaleCharts.AmbientCotangent A)))
      (QcrEtaleCharts.coordinateCovector A ia.val.2)) hi
  simp only [CliffordAlgebra.contractLeft_ι_mul, QcrEtaleCharts.coordinateCovector_apply,
    Pi.single_eq_same, one_smul, map_zero] at ha
  have h := congrArg (ExteriorAlgebra.map f) ha
  simp only [Pi.basisFun_apply] at hf
  simpa only [map_sub, map_mul, ExteriorAlgebra.map_apply_ι, hf, map_zero,
    zero_mul, sub_zero, V] using h

/-- The evaluated projective volume on a normalized affine chart. -/
def evaluatedEulerFive (z : Fin 6 → A) : deRhamModule K A 5 :=
  exteriorPower.map 5 (QcrHodgeFrame.coordinateDifferentialMap K z)
    (QcrEtaleCharts.freeEulerForm z)

/-- The evaluated five-form commutes with every algebra restriction map. -/
lemma evaluatedEulerFive_natural {B : Type} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (z : Fin 6 → A) :
    deRhamMap f 5 (evaluatedEulerFive (K := K) z) =
      evaluatedEulerFive (K := K) (fun k ↦ f (z k)) := by
  apply Subtype.ext
  rw [deRhamMap_coe]
  simp only [evaluatedEulerFive, exteriorPower.coe_map, QcrEtaleCharts.freeEulerForm_coe,
    QcrEtaleCharts.freeCoordinateVolume_coe]
  simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    CliffordAlgebra.contractLeft_ι_mul, QcrEtaleCharts.coordinateCovector,
    QcrHodgeFrame.coordinateDifferentialMap, Pi.basisFun_apply, Matrix.vecTail,
    Fin.sum_univ_succ, deRhamAlgMap_ι, kaehlerMap_D, deRhamAlgMap_algebraMap, Algebra.smul_def]

/-- On a normalized chart the selected partial derivative splits the top pole form. -/
lemma normalizedEulerOne_wedge (z v : Fin 6 → A) (t : A)
    (ia : QcrEtaleCharts.ChartIdx) (hz : z ia.val.2 = 1)
    (hD : QcrHodgeFrame.coordinateDifferentialMap K z v = KaehlerDifferential.D K A t) :
    dtWedge (K := K) t 4 (QcrHodgeFrame.evaluatedEulerOne K z ia.val.1) =
      v ia.val.1 • evaluatedEulerFive (K := K) z := by
  have hf : QcrHodgeFrame.coordinateDifferentialMap K z
      (Pi.basisFun A (Fin 6) ia.val.2) = 0 := by
    simp [QcrHodgeFrame.coordinateDifferentialMap, hz]
  have hzero := normalized_volume_contraction_zero
    (QcrHodgeFrame.coordinateDifferentialMap K z) ia hf
  have h := congrArg
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (QcrEtaleCharts.AmbientCotangent A)))
      (QcrEtaleCharts.coordinateCovector A ia.val.1)) (QcrEtaleCharts.freeEuler_wedge z v)
  simp only [CliffordAlgebra.contractLeft_ι_mul, QcrEtaleCharts.coordinateCovector_apply,
    map_smul] at h
  have hh := congrArg (ExteriorAlgebra.map (QcrHodgeFrame.coordinateDifferentialMap K z)) h
  simp only [map_sub, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, hD,
    hzero, smul_zero] at hh
  apply Subtype.ext
  simpa only [dtWedge, QcrHodgeFrame.evaluatedEulerOne, QcrEtaleCharts.freeResidueOne,
    QcrEtaleCharts.contractExteriorPower, evaluatedEulerFive, exteriorPower.coe_map,
    Submodule.coe_smul, LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk] using
    (sub_eq_zero.mp hh).symm

/-- Evaluating the Euler contraction of the six-coordinate volume gives the chart five-form. -/
lemma eulerVolume_evaluation {B : Type} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (z : Fin 6 → A)
    (φ : KaehlerDifferential K A →ₗ[A] A)
    (hφ : ∀ k, φ (KaehlerDifferential.D K A (z k)) = z k) :
    deRhamAlgMap f (Euler.interiorContraction φ
      (ExteriorAlgebra.ιMulti A 6 (fun k ↦ KaehlerDifferential.D K A (z k)))) =
      (evaluatedEulerFive (K := K) (fun k ↦ f (z k))).val := by
  simp only [evaluatedEulerFive, exteriorPower.coe_map, QcrEtaleCharts.freeEulerForm_coe,
    QcrEtaleCharts.freeCoordinateVolume_coe]
  simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    Euler.interiorContraction_mul, Euler.interiorContraction_ι,
    deRhamParity_ι, hφ, CliffordAlgebra.contractLeft_ι_mul,
    QcrEtaleCharts.coordinateCovector, QcrHodgeFrame.coordinateDifferentialMap,
    Pi.basisFun_apply, Matrix.vecTail, Fin.sum_univ_succ, deRhamAlgMap_ι, kaehlerMap_D,
    deRhamAlgMap_algebraMap, Algebra.smul_def, sub_eq_add_neg]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
    mul_add, mul_neg, one_mul, mul_one, neg_add_rev, neg_neg]
  abel

end EvaluatedEulerIdentity

section OverlapCorrection

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- The overlap primitive has negative Griffiths residue; the remaining term is regular. -/
lemma overlap_primitive_decomposition (t vi vj ui uj P : A)
    (hui : ui * vi = 1) (huj : uj * vj = 1) (p : ℕ)
    (Ωi Ωj ν : deRhamModule K A (p + 1)) (Ωij : deRhamModule K A p)
    (hEuler : vi • Ωj - vj • Ωi + dtWedge (K := K) t p Ωij = t • ν) :
    (P * uj) • Ωj - (P * ui) • Ωi =
      dtWedge (K := K) t p ((-(P * ui * uj)) • Ωij) +
        t • ((P * ui * uj) • ν) := by
  have h := congrArg (fun ω ↦ (P * ui * uj) • ω) hEuler
  have hi : P * ui * uj * vi = P * uj := by
    calc
      _ = (P * uj) * (ui * vi) := by ring
      _ = _ := by rw [hui, mul_one]
  have hj : P * ui * uj * vj = P * ui := by
    rw [mul_assoc (P * ui) uj vj, huj, mul_one]
  have ht : (P * ui * uj) * t = t * (P * ui * uj) := mul_comm _ _
  simp only [smul_add, smul_sub, smul_smul, hi, hj, ht] at h
  rw [map_smul]
  have hn := neg_smul (P * ui * uj) (dtWedge (K := K) t p Ωij)
  calc
    _ = (t * (P * ui * uj)) • ν - (P * ui * uj) • dtWedge (K := K) t p Ωij :=
      eq_sub_of_add_eq h
    _ = -((P * ui * uj) • dtWedge (K := K) t p Ωij) +
        (t * (P * ui * uj)) • ν := sub_eq_neg_add _ _
    _ = _ := congrArg₂ (fun x y : deRhamModule K A (p + 1) ↦ x + y) hn.symm
      (smul_smul t (P * ui * uj) ν).symm

end OverlapCorrection

lemma square_pole_clear {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (t v P : A) (htv : t * v = 1) (ω : M) :
    t ^ 2 • ((P * v ^ 2) • ω) = P • ω := by
  have h : t ^ 2 * (P * v ^ 2) = P := by
    calc
      _ = P * (t * v) ^ 2 := by ring
      _ = _ := by rw [htv, one_pow, mul_one]
  exact (smul_smul _ _ _).trans (congrArg (fun r : A ↦ r • ω) h)

lemma simple_pole_clear {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (t v P : A) (htv : t * v = 1) (ω : M) :
    t • ((P * v) • ω) = P • ω := by
  have h : t * (P * v) = P := by
    calc
      _ = P * (t * v) := by ring
      _ = _ := by rw [htv, mul_one]
  exact (smul_smul _ _ _).trans (congrArg (fun r : A ↦ r • ω) h)

section ClearedPrimitives

variable {K A₁ B₁ A₂ B₂ : Type} [Field K]
  [CommRing A₁] [CommRing B₁] [CommRing A₂] [CommRing B₂]
  [Algebra K A₁] [Algebra K B₁] [Algebra K A₂] [Algebra K B₂]

lemma cleared_primitive_natural (f₁ : A₁ →ₐ[K] B₁) (f₂ : A₂ →ₐ[K] B₂)
    (a : A₁ →ₐ[K] A₂) (b : B₁ →ₐ[K] B₂) (hsq : f₂.comp a = b.comp f₁)
    (p : ℕ) (t q P : A₁) (Ω : deRhamModule K A₁ p) (ξ : deRhamModule K B₁ p)
    (hξ : (f₁ t * f₁ q) • ξ = f₁ P • deRhamMap f₁ p Ω) :
    (f₂ (a t) * f₂ (a q)) • deRhamMap b p ξ =
      f₂ (a P) • deRhamMap f₂ p (deRhamMap a p Ω) := by
  have hsq' (x : A₁) : b (f₁ x) = f₂ (a x) := (AlgHom.congr_fun hsq x).symm
  have hΩ : deRhamMap b p (deRhamMap f₁ p Ω) =
      deRhamMap f₂ p (deRhamMap a p Ω) :=
    (deRhamMap_comp_apply b f₁ p Ω).symm.trans
      ((congrArg (fun f ↦ deRhamMap f p Ω) hsq.symm).trans
        (deRhamMap_comp_apply f₂ a p Ω))
  have h := congrArg (deRhamMap b p) hξ
  simpa only [deRhamMap_smul, map_mul, hsq', hΩ] using h

lemma simple_numerator_of_cleared (f : A₁ →ₐ[K] B₁) (p : ℕ)
    (t q P v : A₁) (hqv : q * v = 1)
    (Ω : deRhamModule K A₁ p) (ξ : deRhamModule K B₁ p)
    (hξ : (f t * f q) • ξ = f P • deRhamMap f p Ω) :
    f t • ξ = deRhamMap f p ((P * v) • Ω) := by
  have hL : f v * (f t * f q) = f t := by
    calc
      _ = f t * f (q * v) := by rw [map_mul]; ring
      _ = _ := by rw [hqv, map_one, mul_one]
  have hR : f v * f P = f (P * v) := by rw [map_mul, mul_comm]
  have h := congrArg (fun ω ↦ f v • ω) hξ
  simp only [smul_smul, hL, hR] at h
  exact h.trans (deRhamMap_smul f p (P * v) Ω).symm

lemma cleared_primitive_rescale (f : A₁ →ₐ[K] B₁) (p : ℕ)
    (u t t' q q' P P' : A₁) (hu : IsUnit u)
    (ht : t' = u ^ 6 * t) (hq : q' = u ^ 5 * q) (hP : P' = u ^ 6 * P)
    (Ω Ω' ξ : deRhamModule K B₁ p) (hΩ : Ω' = f u ^ 5 • Ω)
    (hξ : (f t' * f q') • ξ = f P' • Ω') :
    (f t * f q) • ξ = f P • Ω := by
  have hL : f t' * f q' = f u ^ 11 * (f t * f q) := by
    rw [ht, hq, map_mul, map_mul, map_pow, map_pow]
    ring
  have hR : f P' * f u ^ 5 = f u ^ 11 * f P := by
    rw [hP, map_mul, map_pow]
    ring
  apply ((hu.map f).pow 11).smul_left_cancel.mp
  calc
    _ = (f u ^ 11 * (f t * f q)) • ξ := smul_smul _ _ _
    _ = (f t' * f q') • ξ := congrArg (fun r ↦ r • ξ) hL.symm
    _ = f P' • Ω' := hξ
    _ = f P' • (f u ^ 5 • Ω) := congrArg (fun ω ↦ f P' • ω) hΩ
    _ = (f P' * f u ^ 5) • Ω := smul_smul _ _ _
    _ = (f u ^ 11 * f P) • Ω := congrArg (fun r ↦ r • Ω) hR
    _ = _ := (smul_smul _ _ _).symm

lemma cleared_euler_primitive_natural
    (f₁ : A₁ →ₐ[K] B₁) (f₂ : A₂ →ₐ[K] B₂)
    (a : A₁ →ₐ[K] A₂) (b : B₁ →ₐ[K] B₂) (hsq : f₂.comp a = b.comp f₁)
    (F P : MvPolynomial (Fin 6) K) (z : Fin 6 → A₁) (i : Fin 6)
    (t : A₁) (ht : MvPolynomial.aeval (R := K) z F = t) (ξ : deRhamModule K B₁ 4)
    (hξ : (f₁ t * f₁ (MvPolynomial.aeval (R := K) z (MvPolynomial.pderiv i F))) • ξ =
      f₁ (MvPolynomial.aeval (R := K) z P) • deRhamMap f₁ 4
        (QcrHodgeFrame.evaluatedEulerOne K z i)) :
    (f₂ (a (MvPolynomial.aeval (R := K) z F)) *
      f₂ (a (MvPolynomial.aeval (R := K) z (MvPolynomial.pderiv i F)))) • deRhamMap b 4 ξ =
      f₂ (a (MvPolynomial.aeval (R := K) z P)) • QcrHodgeFrame.evaluatedEulerOne K
        (fun k ↦ f₂ (a (MvPolynomial.aeval (R := K) z (MvPolynomial.X k)))) i := by
  have hc := cleared_primitive_natural f₁ f₂ a b hsq 4 t
    (MvPolynomial.aeval (R := K) z (MvPolynomial.pderiv i F)) (MvPolynomial.aeval (R := K) z P)
    (QcrHodgeFrame.evaluatedEulerOne K z i) ξ hξ
  have hz : (fun k ↦ f₂ (a (z k))) =
      (fun k ↦ f₂ (a (MvPolynomial.aeval (R := K) z (MvPolynomial.X k)))) := by
    funext k
    exact congrArg f₂ (congrArg a (MvPolynomial.aeval_X z k)).symm
  have hΩ := (congrArg (deRhamMap f₂ 4)
    (QcrHodgeFrame.evaluatedEulerOne_natural a z i)).trans
      ((QcrHodgeFrame.evaluatedEulerOne_natural f₂ (fun k ↦ a (z k)) i).trans
        (congrArg (fun x ↦ QcrHodgeFrame.evaluatedEulerOne K x i) hz))
  exact (congrArg (fun x ↦
    (f₂ (a x) * f₂ (a (MvPolynomial.aeval (R := K) z (MvPolynomial.pderiv i F)))) •
      deRhamMap b 4 ξ) ht).trans
        (hc.trans (congrArg (fun Ω ↦ f₂ (a (MvPolynomial.aeval (R := K) z P)) • Ω) hΩ))

end ClearedPrimitives

lemma secPullback_secRes_square {K : Type} [Field K]
    {X Y : Scheme} {sX' : X ⟶ Spec (CommRingCat.of K)}
    {sY' : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY' = sX')
    {W V : Y.Opens} (hWV : W ≤ V) {T : X.Opens} (hTW : T ≤ f ⁻¹ᵁ W) :
    (secPullback hf hTW).comp (secRes sY' hWV) =
      (secRes sX' (hTW.trans (f.preimage_mono hWV))).comp
        (secPullback hf (le_refl (f ⁻¹ᵁ V))) := by
  ext a
  change (Y.presheaf.map (homOfLE hWV).op ≫ f.appLE W T hTW).hom a =
    (f.appLE V (f ⁻¹ᵁ V) le_rfl ≫
      X.presheaf.map (homOfLE (hTW.trans (f.preimage_mono hWV))).op).hom a
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

lemma corrected_restriction {K : Type} [Field K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {U V W : X.Opens}
    (hUV : U ≤ V) (hVW : V ≤ W) (p : ℕ)
    (ω : deRhamSec s W (p + 1)) (ξ : deRhamSec s V p) :
    deRhamSecRes s (hUV.trans hVW) (p + 1) ω +
      deRhamDiff K (Sec s U) p (deRhamSecRes s hUV p ξ) =
    deRhamSecRes s hUV (p + 1)
      (deRhamSecRes s hVW (p + 1) ω + deRhamDiff K (Sec s V) p ξ) := by
  rw [map_add, deRhamSecRes_comp_apply]
  exact congrArg (fun η ↦ deRhamSecRes s (hUV.trans hVW) (p + 1) ω + η)
    (deRhamMap_diff (secRes s hUV) p ξ).symm

lemma logarithmic_restrict {K : Type} [Field K]
    {M U : Scheme} {sM : M ⟶ Spec (CommRingCat.of K)}
    {sU' : U ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} (hj : j ≫ sM = sU')
    {W V : M.Opens} (hWV : W ≤ V) {T : U.Opens} (hTW : T ≤ j ⁻¹ᵁ W)
    (t : Sec sM V) (p : ℕ) (ω : deRhamSec sU' (j ⁻¹ᵁ V) p)
    (hω : ω ∈ logForms (K := K) (secPullback hj le_rfl) t p) :
    deRhamSecRes sU' (hTW.trans (j.preimage_mono hWV)) p ω ∈
      logForms (K := K) (secPullback hj hTW) (secRes sM hWV t) p :=
  deRhamMap_mem_logForms_of_unit_mul (secPullback_secRes_square hj hWV hTW)
    1 (one_mul _).symm p hω

lemma sectionPullback_comp {K : Type} [CommRing K] {X Y Z : Scheme}
    {sX' : X ⟶ Spec (CommRingCat.of K)} {sY' : Y ⟶ Spec (CommRingCat.of K)}
    {sZ' : Z ⟶ Spec (CommRingCat.of K)} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (hfg : f ≫ g = h) (hf : f ≫ sY' = sX') (hg : g ≫ sZ' = sY')
    (hh : h ≫ sZ' = sX') {W : Z.Opens} {V : Y.Opens} {T : X.Opens}
    (hVW : V ≤ g ⁻¹ᵁ W) (hTV : T ≤ f ⁻¹ᵁ V) (hTW : T ≤ h ⁻¹ᵁ W) :
    (secPullback hf hTV).comp (secPullback hg hVW) = secPullback hh hTW := by
  subst h
  ext a
  change (g.appLE W V hVW ≫ f.appLE V T hTV).hom a = (f ≫ g).appLE W T hTW a
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, T) ↦ φ.hom a)
    (Scheme.Hom.appLE_comp_appLE f g W V T hVW hTV)

lemma closed_of_chain_preimage {K : Type} [CommRing K]
    {C D : KComplex K} (f : KChainMap C D) (n : ℤ)
    (hi : Function.Injective (f.f (n + 1))) (ω : D.obj n) (hω : D.d n ω = 0)
    (η : C.obj n) (hη : f.f n η = ω) : C.d n η = 0 := by
  apply hi
  exact (f.comm_apply n η).symm.trans
    ((congrArg (D.d n) hη).trans (hω.trans (f.f (n + 1)).map_zero.symm))

lemma mapH_eq_mkH_of_f {K : Type} [CommRing K]
    {C D : KComplex K} (f : KChainMap C D) (n : ℤ)
    (η : C.obj n) (hη : C.d n η = 0) (ω : D.obj n) (hω : D.d n ω = 0)
    (hf : f.f n η = ω) : f.mapH n (C.mkH n η hη) = D.mkH n ω hω := by
  rw [KChainMap.mapH_mkH]
  exact congrArg (D.boundariesInCycles n).mkQ (Subtype.ext hf)

section TotalCorrection

variable {K : Type} [CommRing K]

/-- Adding an exact correction preserves closedness. -/
lemma corrected_cocycle_closed (C : KComplex K) (n : ℤ) (w : C.obj (n + 1))
    (hw : C.d (n + 1) w = 0) (z : C.obj n) :
    C.d (n + 1) (w + C.d n z) = 0 := by
  rw [map_add, hw, C.d_d n, add_zero]

/-- The simple-pole correction does not alter the complement cohomology class. -/
lemma corrected_cocycle_class (C : KComplex K) (n : ℤ) (w : C.obj (n + 1))
    (hw : C.d (n + 1) w = 0) (z : C.obj n) :
    C.mkH (n + 1) (w + C.d n z) (corrected_cocycle_closed C n w hw z) =
      C.mkH (n + 1) w hw := by
  apply (C.mkH_eq_mkH_iff (n + 1) _ _ _ _).mpr
  apply (C.mem_boundaries_succ_iff n _).mpr
  exact ⟨z, (add_sub_cancel_left w (C.d n z)).symm⟩

/-- The correction has exactly the two slots used by the chart formula. -/
lemma corrected_total_twoStep (B : KBicomplex K) (w : B.obj 5 0) (z : B.obj 4 0) :
    B.totSingle (by decide : 5 + 0 = 5) w +
        B.totD 4 (B.totSingle (by decide : 4 + 0 = 4) z) =
      B.twoStep 4 (B.dV 4 0 z) (w + B.dH 4 0 z) := by
  funext p q hpq
  simp only [Pi.add_apply]
  have hn := hpq.down
  cases q with
  | zero =>
    have hp : p = 5 := by omega
    subst p
    simp [KBicomplex.totSingle, KBicomplex.totD_succ_zero,
      KBicomplex.twoStep]
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 4 := by omega
      subst p
      simp only [B.totSingle_ne_p _ _ _ (by decide : (4 : ℕ) ≠ 5), zero_add]
      rw [B.totD_totSingle_self]
      simp [KBicomplex.twoStep]
    | succ q =>
      have hp : p < 4 := by omega
      rw [B.totSingle_ne_p _ _ _ (by omega),
        B.totD_totSingle_lt _ _ _ hp, add_zero]
      rfl

lemma twoStep_three_closed_components (B : KBicomplex K)
    (c : B.obj 3 1) (b : B.obj 4 0)
    (h : B.totD 4 (B.twoStep 3 c b) = 0) :
    B.dV 3 1 c = 0 ∧ B.dH 3 1 c = B.dV 4 0 b ∧ B.dH 4 0 b = 0 := by
  have h32 := congrFun (congrFun (congrFun h 3) 2) ⟨rfl⟩
  have h41 := congrFun (congrFun (congrFun h 4) 1) ⟨rfl⟩
  have h50 := congrFun (congrFun (congrFun h 5) 0) ⟨rfl⟩
  change B.dH 2 2 0 + (-1 : ℤ) ^ 3 • B.dV 3 1 c = 0 at h32
  change B.dH 3 1 c + (-1 : ℤ) ^ 4 • B.dV 4 0 ((-1 : ℤ) ^ 3 • b) = 0 at h41
  simp only [KBicomplex.totD_succ_zero, KBicomplex.twoStep_top, Pi.zero_apply] at h50
  norm_num [map_zsmul] at h32 h41 h50
  exact ⟨h32, sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h41), h50⟩

end TotalCorrection

/-- Cancellation in the equivalence chain defining divisor purity. -/
lemma purity_equiv_cancel
    {K : Type} [CommRing K]
    {C Z S F T H : Type} [AddCommGroup C] [AddCommGroup Z]
    [AddCommGroup S] [AddCommGroup F] [AddCommGroup T] [AddCommGroup H]
    [Module K C] [Module K Z] [Module K S] [Module K F] [Module K T] [Module K H]
    (eZ : C ≃ₗ[K] Z) (eS : S ≃ₗ[K] C) (eF : F ≃ₗ[K] S)
    (eT : F ≃ₗ[K] T) (eH : T ≃ₗ[K] H) (x : F) :
    (eZ.symm.trans (eS.symm.trans (eF.symm.trans (eT.trans eH))))
      (eZ (eS (eF x))) = eH (eT x) := by
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- Cancel an affine chart isomorphism followed by an open inclusion. -/
lemma cancel_iso_then_mono {C : Type _} [Category C] {W A B Z : C}
    (e : A ≅ B) (j : A ⟶ Z) [Mono j] (f g : W ⟶ B)
    (h : f ≫ (e.inv ≫ j) = g ≫ (e.inv ≫ j)) : f = g := by
  apply (cancel_mono e.inv).mp
  apply (cancel_mono j).mp
  simpa only [Category.assoc] using h

section CechFamilies

variable {K : Type} [Field K] {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
  {m : ℕ} (V : Fin m → X.Opens)

def familyCechZero (p : ℕ) (w : ∀ i, deRhamSec s (V i) p) : cechObj s V p 0 :=
  fun α ↦ deRhamSecRes s (opensInter_le V α 0) p (w (α 0))

lemma familyCechZero_diff (p : ℕ) (w : ∀ i, deRhamSec s (V i) p)
    (α : Fin 2 → Fin m) :
    cechDiff s V p 0 (familyCechZero s V p w) α =
      deRhamSecRes s (opensInter_le V α 1) p (w (α 1)) -
        deRhamSecRes s (opensInter_le V α 0) p (w (α 0)) := by
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.val •
    deRhamSecRes s (opensInter_le_face V α k) p
      (familyCechZero s V p w (α ∘ k.succAbove)) = _
  rw [Fin.sum_univ_two]
  have h0 : deRhamSecRes s (opensInter_le_face V α 0) p
      (familyCechZero s V p w (α ∘ (0 : Fin 2).succAbove)) =
      deRhamSecRes s (opensInter_le V α 1) p (w (α 1)) :=
    deRhamSecRes_comp_apply s _ _ p _
  have h1 : deRhamSecRes s (opensInter_le_face V α 1) p
      (familyCechZero s V p w (α ∘ (1 : Fin 2).succAbove)) =
      deRhamSecRes s (opensInter_le V α 0) p (w (α 0)) :=
    deRhamSecRes_comp_apply s _ _ p _
  change (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, h0, h1, sub_eq_add_neg]

lemma family_restriction_eq {W : X.Opens} (w : ∀ i, Sec s (V i))
    (i j : Fin m) (hij : i = j) (hi : W ≤ V i) (hj : W ≤ V j) :
    secRes s hi (w i) = secRes s hj (w j) := by
  subst j
  rfl

lemma family_form_restriction_eq {W : X.Opens} (p : ℕ)
    (w : ∀ i, deRhamSec s (V i) p)
    (i j : Fin m) (hij : i = j) (hi : W ≤ V i) (hj : W ≤ V j) :
    deRhamSecRes s hi p (w i) = deRhamSecRes s hj p (w j) := by
  subst j
  rfl

end CechFamilies

section AffineAugmentation

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated] [IsAffine X]
    (s : X ⟶ Spec (CommRingCat.of K))

omit [X.IsSeparated] [IsAffine X] in
lemma cechDeRhamAug_single (V : FinAffineCover X) (n : ℕ)
    (ω : deRhamSec s ⊤ n) :
    (cechDeRhamAug s V).f (Int.ofNat n) ω =
      (cechDeRhamBicomplex s V).totSingle (by omega : n + 0 = n)
        (cechAug s V.open_ ⊤ (fun _ ↦ le_top) n ω) := by
  funext p q hpq
  have hn := hpq.down
  cases q with
  | zero =>
    have hp : p = n := by omega
    subst p
    erw [KBicomplex.totSingle_self]
    rfl
  | succ q =>
    have hp : p ≠ n := by omega
    exact ((cechDeRhamBicomplex s V).totSingle_ne_p _ _ _ hp).symm

omit [X.IsSeparated] in
lemma refinement_aug (V : FinAffineCover X) :
    (refinementMap s (FinAffineCover.ofAffine X) V
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) (fun _ ↦ le_top)).comp
      (cechDeRhamAug s (FinAffineCover.ofAffine X)) = cechDeRhamAug s V := by
  apply KChainMap.ext
  intro d
  cases d with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat n =>
    apply LinearMap.ext
    intro ω
    funext p q hpq α
    cases q with
    | succ q =>
      change deRhamSecRes s _ p 0 = 0
      exact map_zero _
    | zero =>
      have hp : p = n := by have := hpq.down; omega
      subst p
      change deRhamSecRes s _ n (deRhamSecRes s _ n ω) = deRhamSecRes s _ n ω
      exact deRhamSecRes_comp_apply s _ _ n ω

lemma H_dR_of_isAffine_on_cover (hX' : Nonempty (FinAffineCover X))
    (V : FinAffineCover X) (n : ℤ) (v : (deRhamComplex K (Sec s ⊤)).H n) :
    H_dR_of_isAffine s hX' n v =
      H_dR_equiv s hX' V n ((cechDeRhamAug s V).mapH n v) := by
  have hc := LinearEquiv.congr_fun
    (H_dR_equiv_comp_coverIso s hX' (FinAffineCover.ofAffine X) V n)
      ((cechDeRhamAug s (FinAffineCover.ofAffine X)).mapH n v)
  have hr := LinearMap.congr_fun
    (refinementMap_mapH_eq_coverIso s (FinAffineCover.ofAffine X) V
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) (fun _ ↦ le_top) n)
        ((cechDeRhamAug s (FinAffineCover.ofAffine X)).mapH n v)
  have hs := LinearMap.congr_fun (KChainMap.mapH_comp
    (refinementMap s (FinAffineCover.ofAffine X) V (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) (fun _ ↦ le_top))
    (cechDeRhamAug s (FinAffineCover.ofAffine X)) n) v
  have hmap : (cechDeRhamAug s V).mapH n v =
      (coverIso s (FinAffineCover.ofAffine X) V n)
        ((cechDeRhamAug s (FinAffineCover.ofAffine X)).mapH n v) :=
    (congrArg (fun f ↦ f.mapH n v) (refinement_aug s V).symm).trans (hs.trans hr)
  exact hc.symm.trans (congrArg (H_dR_equiv s hX' V n) hmap.symm)

end AffineAugmentation

section GlobalEulerRepresentative

lemma chain_f_bijective_transport {K : Type} [CommRing K]
    {C D E : KComplex K} (hDE : D = E)
    (f : KChainMap C D) (g : KChainMap C E) (hfg : HEq f g)
    (n : ℤ) (hf : Function.Bijective (f.f n)) : Function.Bijective (g.f n) := by
  subst E
  have h : f = g := eq_of_heq hfg
  subst g
  exact hf

lemma awayAffineToEulerChain_val_of (H : GenericSpatialPoly) {d : ℕ}
    (hH : H.IsHomogeneous d)
    (E : KaehlerDifferential GenericField (Localization.Away H) →ₗ[Localization.Away H]
      Localization.Away H) (hE : E = Euler.awayEulerCoord H)
    (c : KChainMap
      (deRhamComplex GenericField (ProjSecAway (projZeroEquiv GenericField 5) H))
      (Euler.basicComplex E))
    (hc : HEq c (awayAffineToEulerChain H hH)) (p : ℕ)
    (η : deRhamModule GenericField (ProjSecAway (projZeroEquiv GenericField 5) H) p) :
    (c.f (Int.ofNat p) η).val = deRhamMap (awayValAlg H) p η := by
  subst E
  have h : c = awayAffineToEulerChain H hH := eq_of_heq hc
  subst c
  rfl

/-- Forgetting Euler basicness recovers the ordinary pullback to the localized cone. -/
lemma complementAffineToEulerChain_val (p : ℕ)
    (η : deRhamModule GenericField complementRing p) :
    (complementAffineToEulerChain.f (Int.ofNat p) η).val =
      deRhamMap (awayValAlg genericF) p η :=
  awayAffineToEulerChain_val_of genericF Euler.genericF_homogeneous Euler.eulerCoord
    Euler.awayEulerCoord_genericF.symm complementAffineToEulerChain
    complementAffineToEulerChain_heq p η

/-- The global Euler comparison is an isomorphism in every cochain degree. -/
lemma complementAffineToEulerChain_f_bijective (p : ℕ) :
    Function.Bijective (complementAffineToEulerChain.f (Int.ofNat p)) :=
  chain_f_bijective_transport
    (congrArg Euler.basicComplex Euler.awayEulerCoord_genericF)
    (awayAffineToEulerChain genericF Euler.genericF_homogeneous) complementAffineToEulerChain
    complementAffineToEulerChain_heq.symm (Int.ofNat p)
    (awayAffineToEulerChain_f_bijective genericF Euler.genericF_homogeneous p)

/-- Cochain-level affine descent for the complement. -/
def affineEulerFormEquiv (p : ℕ) :
    deRhamModule GenericField complementRing p ≃ₗ[GenericField] Euler.eulerForms p :=
  LinearEquiv.ofBijective (complementAffineToEulerChain.f (Int.ofNat p))
    (complementAffineToEulerChain_f_bijective p)

/-- The affine five-form whose Euler pullback is the specified Griffiths double pole. -/
def affinePoleForm (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamModule GenericField complementRing 5 :=
  (affineEulerFormEquiv 5).symm (Euler.poleTopForm 1 P hP)

lemma affinePoleForm_euler (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    complementAffineToEulerChain.f 5 (affinePoleForm P hP) = Euler.poleTopForm 1 P hP :=
  (affineEulerFormEquiv 5).apply_symm_apply _

lemma affinePoleForm_cone (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamMap (awayValAlg genericF) 5 (affinePoleForm P hP) =
      (Euler.poleTopForm 1 P hP).val :=
  (complementAffineToEulerChain_val 5 (affinePoleForm P hP)).symm.trans
    (congrArg Subtype.val (affinePoleForm_euler P hP))

lemma poleTopForm_clear (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    (algebraMap GenericSpatialPoly Euler.LocalizedRing genericF) ^ 2 •
        (Euler.poleTopForm 1 P hP).val =
      algebraMap GenericSpatialPoly Euler.LocalizedRing P • Euler.eulerVolume := by
  have hcoeff : Euler.poleCoefficient 1 P =
      algebraMap GenericSpatialPoly Euler.LocalizedRing P * Euler.inverseF ^ 2 := by
    simp [Euler.poleCoefficient]
  have hform : (Euler.poleTopForm 1 P hP).val =
      (algebraMap GenericSpatialPoly Euler.LocalizedRing P * Euler.inverseF ^ 2) •
        Euler.eulerVolume := congrArg (fun r ↦ r • Euler.eulerVolume) hcoeff
  exact (congrArg (fun ω ↦
    (algebraMap GenericSpatialPoly Euler.LocalizedRing genericF) ^ 2 • ω) hform).trans
      (square_pole_clear _ _ _ (IsLocalization.Away.mul_invSelf genericF) Euler.eulerVolume)

lemma affinePoleForm_closed (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamDiff GenericField complementRing 5 (affinePoleForm P hP) = 0 :=
  closed_of_chain_preimage complementAffineToEulerChain 5
    (complementAffineToEulerChain_f_bijective 6).injective (Euler.poleTopForm 1 P hP)
    (Euler.basicDiff_five_eq_zero _) (affinePoleForm P hP) (affinePoleForm_euler P hP)

/-- The closed affine pole form represents the inverse of the global Euler comparison. -/
lemma affinePoleForm_HdR (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    eulerU5Equiv.symm (Euler.poleClass 1 P hP) =
      complementDeRhamEquiv 5
        ((deRhamComplex GenericField complementRing).mkH 5 (affinePoleForm P hP)
          (affinePoleForm_closed P hP)) := by
  let u := (deRhamComplex GenericField complementRing).mkH 5 (affinePoleForm P hP)
    (affinePoleForm_closed P hP)
  have hu : complementAffineToEulerChain.mapH 5 u = Euler.poleClass 1 P hP :=
    mapH_eq_mkH_of_f complementAffineToEulerChain 5 (affinePoleForm P hP)
      (affinePoleForm_closed P hP) (Euler.poleTopForm 1 P hP)
      (Euler.basicDiff_five_eq_zero _) (affinePoleForm_euler P hP)
  have hmap : eulerU5Equiv (complementDeRhamEquiv 5 u) = Euler.poleClass 1 P hP := by
    calc
      _ = complementToEuler 5 (complementDeRhamEquiv 5 u) := eulerU5Equiv_apply _
      _ = complementAffineToEulerChain.mapH 5
          ((complementDeRhamEquiv 5).symm (complementDeRhamEquiv 5 u)) := rfl
      _ = complementAffineToEulerChain.mapH 5 u :=
        congrArg (complementAffineToEulerChain.mapH 5)
          ((complementDeRhamEquiv 5).symm_apply_apply u)
      _ = _ := hu
  apply eulerU5Equiv.injective
  exact (eulerU5Equiv.apply_symm_apply _).trans hmap.symm

/-- The geometric frame is the global residue of a fixed closed affine pole representative. -/
lemma alphaFrame_HdR_eq_affinePoleForm (a : Fin 33) :
    alphaFrame_HdR a = residueX (complementDeRhamEquiv 5
      ((deRhamComplex GenericField complementRing).mkH 5
        (affinePoleForm (frameNumerator a)
          (alphaFrameNumerator_homogeneous a))
        (affinePoleForm_closed _ (alphaFrameNumerator_homogeneous a)))) :=
  (alphaFrame_HdR_eq_residue_poleClass a).trans
    (congrArg residueX (affinePoleForm_HdR _ (alphaFrameNumerator_homogeneous a)))

/-- The global affine complement presentation gives the actual inclusion into projective space. -/
lemma complementSectionsEquiv_fromSpec :
    Spec.map (CommRingCat.ofHom complementSectionsEquiv.toRingHom) ≫
      Proj.awayι (ProjGrad GenericField 5) genericF Euler.genericF_homogeneous
        (by decide : 0 < 6) =
      (isAffineOpen_top U_X).fromSpec ≫ jU := by
  have hcomp : CommRingCat.ofHom complementSectionsEquiv.toRingHom =
      Proj.awayToSection (ProjGrad GenericField 5) genericF ≫ complementOpen.topIso.inv := rfl
  erw [hcomp, Spec.map_comp, Category.assoc]
  erw [projBasicOpenSections_fromSpec Euler.genericF_homogeneous
    (by decide : 0 < 6) complementOpen_isAffine]
  exact IsAffineOpen.SpecMap_appLE_fromSpec jU complementOpen_isAffine
    (isAffineOpen_top U_X) complementOpen.ι_preimage_self.ge

end GlobalEulerRepresentative

lemma normalizedProjectiveMap_degree_congr {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t : GenericSpatialPoly) (v : B) (hv : f t * v = 1)
    {d e : ℕ} (hde : d = e) (ht : t ∈ ProjGrad GenericField 5 d)
    (ht' : t ∈ ProjGrad GenericField 5 e) (hd : 0 < d) (he : 0 < e) :
    QcrGysinClass.normalizedProjectiveMap f t v hv ht hd =
      QcrGysinClass.normalizedProjectiveMap f t v hv ht' he := by
  subst e
  rfl

lemma normalizedProjectiveMap_unit_denominators {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t s : GenericSpatialPoly) (v w : B)
    (hv : f t * v = 1) (hw : f s * w = 1) {d e : ℕ}
    (ht : t ∈ ProjGrad GenericField 5 d) (hs : s ∈ ProjGrad GenericField 5 e)
    (hd : 0 < d) (he : 0 < e) :
    QcrGysinClass.normalizedProjectiveMap f t v hv ht hd =
      QcrGysinClass.normalizedProjectiveMap f s w hw hs he := by
  have hts : t * s ∈ ProjGrad GenericField 5 (d + e) := SetLike.mul_mem_graded ht hs
  have hst' : s * t ∈ ProjGrad GenericField 5 (e + d) := SetLike.mul_mem_graded hs ht
  have hst : s * t ∈ ProjGrad GenericField 5 (d + e) := by
    simpa only [Nat.add_comm] using hst'
  refine (QcrGysinClass.normalizedProjectiveMap_change_denominator f t s v w hv hw
    ht hs hd).trans ?_
  refine Eq.trans ?_ (QcrGysinClass.normalizedProjectiveMap_change_denominator f s t w v
    hw hv hs ht he).symm
  refine (@QcrGysinClass.normalizedProjectiveMap_congr B inferInstance f
    (t * s) (s * t) (v * w) (w * v)
    (QcrGysinClass.ringHom_product_inverse f t s v w hv hw)
    (QcrGysinClass.ringHom_product_inverse f s t w v hw hv) (d + e) hts hst
    (by omega) (mul_comm _ _) (mul_comm _ _)).trans ?_
  exact normalizedProjectiveMap_degree_congr f (s * t) (w * v) _
    (Nat.add_comm d e) hst hst' (by omega) (by omega)

lemma isUnit_of_prime_basicOpen_eq_top {B : Type} [CommRing B] (r : B)
    (hr : PrimeSpectrum.basicOpen r = ⊤) : IsUnit r := by
  apply Ideal.span_singleton_eq_top.mp
  have hmem : (1 : B) ∈ (Ideal.span ({r} : Set B)).radical :=
    (PrimeSpectrum.basicOpen_le_basicOpen_iff 1 r).mp
      (by rw [PrimeSpectrum.basicOpen_one, hr])
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hmem
  exact Ideal.eq_top_of_isUnit_mem (Ideal.span ({r} : Set B))
    (by simpa only [one_pow] using hn) isUnit_one

/-- Equal normalized projective maps have coordinate tuples differing by a single unit. -/
lemma normalizedProjectiveCoordinates_rescale {B : Type} [CommRing B]
    (f g : GenericSpatialPoly →+* B) (a b : Fin 6)
    (hf : f (MvPolynomial.X a) = 1) (hg : g (MvPolynomial.X b) = 1)
    (hproj : QcrGysinClass.normalizedProjectiveMap f (MvPolynomial.X a) 1
      ((mul_one _).trans hf) (mem_ProjGrad_X GenericField 5 a) (by decide : 0 < 1) =
      QcrGysinClass.normalizedProjectiveMap g (MvPolynomial.X b) 1
        ((mul_one _).trans hg) (mem_ProjGrad_X GenericField 5 b) (by decide : 0 < 1)) :
    ∃ u : Bˣ, ∀ k : Fin 6, g (MvPolynomial.X k) = (u : B) * f (MvPolynomial.X k) := by
  have hpreF := QcrGysinClass.normalizedProjectiveMap_preimage_basicOpen_one f
    (MvPolynomial.X a) (mem_ProjGrad_X GenericField 5 a) ((mul_one _).trans hf)
    (MvPolynomial.X a) (mem_ProjGrad_X GenericField 5 a) (by decide : 0 < 1)
  have hpreG := QcrGysinClass.normalizedProjectiveMap_preimage_basicOpen_one g
    (MvPolynomial.X b) (mem_ProjGrad_X GenericField 5 b) ((mul_one _).trans hg)
    (MvPolynomial.X a) (mem_ProjGrad_X GenericField 5 a) (by decide : 0 < 1)
  have hopen : PrimeSpectrum.basicOpen (g (MvPolynomial.X a)) = ⊤ :=
    hpreG.symm.trans
      ((congrArg (fun m ↦ m ⁻¹ᵁ Proj.basicOpen (ProjGrad GenericField 5) (MvPolynomial.X a))
        hproj.symm).trans (hpreF.trans
          ((congrArg PrimeSpectrum.basicOpen hf).trans PrimeSpectrum.basicOpen_one)))
  have hu := isUnit_of_prime_basicOpen_eq_top (g (MvPolynomial.X a)) hopen
  let u := hu.unit
  have hginv : g (MvPolynomial.X a) * (↑u⁻¹ : B) = 1 := by
    simpa only [IsUnit.unit_spec] using Units.mul_inv hu.unit
  have hproj' := hproj.trans
    (normalizedProjectiveMap_unit_denominators g (MvPolynomial.X b) (MvPolynomial.X a)
      1 (↑u⁻¹ : B) ((mul_one _).trans hg) hginv
      (mem_ProjGrad_X GenericField 5 b) (mem_ProjGrad_X GenericField 5 a) (by decide) (by decide))
  have hC := Spec.map_injective
    (cancel_iso_then_mono
      (Proj.basicOpenIsoSpec (ProjGrad GenericField 5) (MvPolynomial.X a)
        (mem_ProjGrad_X GenericField 5 a) (by decide : 0 < 1))
      (Proj.basicOpen (ProjGrad GenericField 5) (MvPolynomial.X a)).ι _ _ hproj')
  have hR : QcrGysinClass.homogeneousAwayEval f (MvPolynomial.X a) 1
      ((mul_one _).trans hf) =
      QcrGysinClass.homogeneousAwayEval g (MvPolynomial.X a) (↑u⁻¹ : B) hginv :=
    congrArg (fun q ↦ q.hom) hC
  refine ⟨u, fun k ↦ ?_⟩
  have hk := RingHom.congr_fun hR
    (ProjSecAway.mk (projZeroEquiv GenericField 5)
      (mem_ProjGrad_X GenericField 5 a) 1 (MvPolynomial.X k) (mem_ProjGrad_X GenericField 5 k))
  simp only [ProjSecAway.mk, QcrGysinClass.homogeneousAwayEval_mk,
    pow_one, mul_one] at hk
  calc
    g (MvPolynomial.X k) = g (MvPolynomial.X k) * ((u : B) * (↑u⁻¹ : B)) := by
      rw [Units.mul_inv, mul_one]
    _ = (u : B) * (g (MvPolynomial.X k) * (↑u⁻¹ : B)) := by ring
    _ = _ := congrArg (fun r : B ↦ (u : B) * r) hk.symm

/-- Two invertible denominators of degrees one and six define the same projective point. -/
lemma normalizedProjectiveMap_one_six {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t s : GenericSpatialPoly) (v w : B)
    (hv : f t * v = 1) (hw : f s * w = 1)
    (ht : t ∈ ProjGrad GenericField 5 1) (hs : s ∈ ProjGrad GenericField 5 6) :
    QcrGysinClass.normalizedProjectiveMap f t v hv ht (by decide : 0 < 1) =
      QcrGysinClass.normalizedProjectiveMap f s w hw hs (by decide : 0 < 6) :=
  normalizedProjectiveMap_unit_denominators f t s v w hv hw ht hs (by decide) (by decide)

lemma homogeneous_algHom_rescale {B : Type} [CommRing B] [Algebra GenericField B]
    (f g : GenericSpatialPoly →ₐ[GenericField] B) (u : B)
    (hx : ∀ k : Fin 6, g (MvPolynomial.X k) = u * f (MvPolynomial.X k))
    (P : GenericSpatialPoly) {n : ℕ} (hP : P.IsHomogeneous n) :
    g P = u ^ n * f P :=
  (AlgHom.congr_fun (MvPolynomial.aeval_unique g) P).trans
    ((congrArg (fun z ↦ MvPolynomial.aeval z P) (funext hx)).trans
      ((homogeneous_aeval_scale hP (fun k ↦ f (MvPolynomial.X k)) u).trans
        (congrArg (fun r : B ↦ u ^ n * r)
          (AlgHom.congr_fun (MvPolynomial.aeval_unique f) P).symm)))

lemma evaluatedEuler_gradient_algHom {A : Type} [CommRing A] [Algebra GenericField A]
    (g : GenericSpatialPoly →ₐ[GenericField] A) (t : A) (ht : g genericF = t)
    (i j : Fin 6) :
    g (MvPolynomial.pderiv i genericF) •
        QcrHodgeFrame.evaluatedEulerOne GenericField (fun k ↦ g (MvPolynomial.X k)) j -
      g (MvPolynomial.pderiv j genericF) •
        QcrHodgeFrame.evaluatedEulerOne GenericField (fun k ↦ g (MvPolynomial.X k)) i +
      dtWedge (K := GenericField) t 3
        (QcrHodgeFrame.evaluatedEulerTwo GenericField (fun k ↦ g (MvPolynomial.X k)) i j) =
      t • (6 • evaluatedNormalFour (K := GenericField) (fun k ↦ g (MvPolynomial.X k)) i j) := by
  let z := fun k ↦ g (MvPolynomial.X k)
  have hev : MvPolynomial.aeval z = g := (MvPolynomial.aeval_unique g).symm
  have hE : ∑ k, z k * g (MvPolynomial.pderiv k genericF) = t * (6 : A) := by
    have h := congrArg g Euler.genericF_homogeneous.sum_X_mul_pderiv
    simpa only [map_sum, map_mul, map_nsmul, nsmul_eq_mul, map_ofNat, map_natCast,
      Nat.cast_ofNat, ht, mul_comm, z] using h
  have hv : (fun k ↦ MvPolynomial.aeval z (MvPolynomial.pderiv k genericF)) =
      (fun k ↦ g (MvPolynomial.pderiv k genericF)) :=
    funext (fun k ↦ AlgHom.congr_fun hev (MvPolynomial.pderiv k genericF))
  have hD : QcrHodgeFrame.coordinateDifferentialMap GenericField z
      (fun k ↦ g (MvPolynomial.pderiv k genericF)) =
      KaehlerDifferential.D GenericField A t :=
    (congrArg (QcrHodgeFrame.coordinateDifferentialMap GenericField z) hv.symm).trans
      ((QcrHodgeFrame.coordinateDifferentialMap_apply z
        (fun k ↦ MvPolynomial.aeval z (MvPolynomial.pderiv k genericF))).trans
        ((QcrHodgeFrame.differential_aeval_eq_sum z genericF).symm.trans
          (congrArg (KaehlerDifferential.D GenericField A)
            ((AlgHom.congr_fun hev genericF).trans ht))))
  exact evaluatedEuler_gradient z _ t 6 hE hD i j

lemma overlap_numerator_of_cleared
    {A B : Type} [CommRing A] [CommRing B] [Algebra GenericField A] [Algebra GenericField B]
    (f : A →ₐ[GenericField] B) (g : GenericSpatialPoly →ₐ[GenericField] A)
    (i j : Fin 6) (P : GenericSpatialPoly) (t : A) (ht : g genericF = t)
    (vi vj : A) (hvi : vi * g (MvPolynomial.pderiv i genericF) = 1)
    (hvj : vj * g (MvPolynomial.pderiv j genericF) = 1)
    (ξi ξj : deRhamModule GenericField B 4)
    (hci : (f (g genericF) * f (g (MvPolynomial.pderiv i genericF))) • ξi =
      f (g P) • QcrHodgeFrame.evaluatedEulerOne GenericField
        (fun k ↦ f (g (MvPolynomial.X k))) i)
    (hcj : (f (g genericF) * f (g (MvPolynomial.pderiv j genericF))) • ξj =
      f (g P) • QcrHodgeFrame.evaluatedEulerOne GenericField
        (fun k ↦ f (g (MvPolynomial.X k))) j) :
    f t • (ξj - ξi) = deRhamMap f 4
      (dtWedge (K := GenericField) t 3
        (-((g P * vi * vj) • QcrHodgeFrame.evaluatedEulerTwo GenericField
          (fun k ↦ g (MvPolynomial.X k)) i j)) +
        t • ((g P * vi * vj) • (6 • evaluatedNormalFour (K := GenericField)
          (fun k ↦ g (MvPolynomial.X k)) i j))) := by
  let z := fun k ↦ g (MvPolynomial.X k)
  let Ωi := QcrHodgeFrame.evaluatedEulerOne GenericField z i
  let Ωj := QcrHodgeFrame.evaluatedEulerOne GenericField z j
  have hci' := hci.trans (congrArg (fun ω ↦ f (g P) • ω)
    (QcrHodgeFrame.evaluatedEulerOne_natural f z i).symm)
  have hcj' := hcj.trans (congrArg (fun ω ↦ f (g P) • ω)
    (QcrHodgeFrame.evaluatedEulerOne_natural f z j).symm)
  have hsi := simple_numerator_of_cleared f 4 (g genericF)
    (g (MvPolynomial.pderiv i genericF)) (g P) vi ((mul_comm _ _).trans hvi)
    Ωi ξi hci'
  have hsj := simple_numerator_of_cleared f 4 (g genericF)
    (g (MvPolynomial.pderiv j genericF)) (g P) vj ((mul_comm _ _).trans hvj)
    Ωj ξj hcj'
  have hdi : f t • ξi = deRhamMap f 4 ((g P * vi) • Ωi) :=
    (congrArg (fun r ↦ f r • ξi) ht.symm).trans hsi
  have hdj : f t • ξj = deRhamMap f 4 ((g P * vj) • Ωj) :=
    (congrArg (fun r ↦ f r • ξj) ht.symm).trans hsj
  have hn := overlap_primitive_decomposition t
    (g (MvPolynomial.pderiv i genericF)) (g (MvPolynomial.pderiv j genericF))
    vi vj (g P) hvi hvj 3 Ωi Ωj (6 • evaluatedNormalFour (K := GenericField) z i j)
    (QcrHodgeFrame.evaluatedEulerTwo GenericField z i j)
    (evaluatedEuler_gradient_algHom g t ht i j)
  have hneg : (-(g P * vi * vj)) • QcrHodgeFrame.evaluatedEulerTwo GenericField z i j =
      -((g P * vi * vj) • QcrHodgeFrame.evaluatedEulerTwo GenericField z i j) :=
    neg_smul (g P * vi * vj) (QcrHodgeFrame.evaluatedEulerTwo GenericField z i j)
  have hn' := hn.trans (congrArg₂ (fun x y ↦ x + y)
    (congrArg (dtWedge (K := GenericField) t 3) hneg) rfl)
  exact (smul_sub (f t) _ _).trans
    ((congrArg₂ (fun x y ↦ x - y) hdj hdi).trans
      (((deRhamMap f 4).map_sub _ _).symm.trans (congrArg (deRhamMap f 4) hn')))

lemma normalized_pole_primitive_wedge
    {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (F P : MvPolynomial (Fin 6) K) (z : Fin 6 → A) (ia : QcrEtaleCharts.ChartIdx)
    (v : A) (hv : v * MvPolynomial.aeval z (MvPolynomial.pderiv ia.val.1 F) = 1)
    (hz : z ia.val.2 = 1) (t : A) (ht : MvPolynomial.aeval z F = t) :
    dtWedge (K := K) t 4
      ((MvPolynomial.aeval z P * v) • QcrHodgeFrame.evaluatedEulerOne K z ia.val.1) =
      MvPolynomial.aeval z P • evaluatedEulerFive (K := K) z := by
  have hD := (QcrHodgeFrame.coordinateDifferentialMap_apply z
    (fun k ↦ MvPolynomial.aeval z (MvPolynomial.pderiv k F))).trans
      (QcrHodgeFrame.differential_aeval_eq_sum z F).symm
  have h := normalizedEulerOne_wedge z
    (fun k ↦ MvPolynomial.aeval z (MvPolynomial.pderiv k F)) (MvPolynomial.aeval z F) ia hz hD
  subst t
  rw [map_smul, h, smul_smul]
  have hc : (MvPolynomial.aeval z P * v) *
      MvPolynomial.aeval z (MvPolynomial.pderiv ia.val.1 F) = MvPolynomial.aeval z P := by
    rw [mul_assoc, hv, mul_one]
  exact congrArg (fun c ↦ c • evaluatedEulerFive (K := K) z) hc

lemma Euler_numerator_map
    {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (z : Fin 6 → A) (z' : Fin 6 → B) (hz : ∀ k, f (z k) = z' k)
    (t p : A) (q : B) (hp : f p = q) (η : deRhamModule K A 4)
    (hη : dtWedge (K := K) t 4 η = p • evaluatedEulerFive (K := K) z) :
    deRhamMap f 5 (dtWedge (K := K) t 4 η) = q • evaluatedEulerFive (K := K) z' := by
  rw [hη, deRhamMap_smul, hp, evaluatedEulerFive_natural]
  exact congrArg (fun w ↦ q • evaluatedEulerFive (K := K) w) (funext hz)

lemma cleared_simple_primitive
    {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (t q p : A) (α Ω : deRhamModule K A 4)
    (ξ : deRhamModule K B 4) (hξ : f t • ξ = deRhamMap f 4 α)
    (hα : q • α = p • Ω) : (f t * f q) • ξ = f p • deRhamMap f 4 Ω := by
  calc
    _ = f q • (f t • ξ) := by rw [smul_smul, mul_comm]
    _ = f q • deRhamMap f 4 α := congrArg (fun η ↦ f q • η) hξ
    _ = deRhamMap f 4 (q • α) := (deRhamMap_smul f 4 q α).symm
    _ = deRhamMap f 4 (p • Ω) := congrArg (deRhamMap f 4) hα
    _ = _ := deRhamMap_smul f 4 p Ω

lemma common_euler_primitive_clear
    {A B : Type} [CommRing A] [CommRing B] [Algebra GenericField A] [Algebra GenericField B]
    (f : A →ₐ[GenericField] B) (g g' : GenericSpatialPoly →ₐ[GenericField] A)
    (i : Fin 6) (u : Aˣ) (hu : ∀ k, g' (MvPolynomial.X k) = (u : A) * g (MvPolynomial.X k))
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) (ξ : deRhamModule GenericField B 4)
    (hξ : (f (g' genericF) * f (g' (MvPolynomial.pderiv i genericF))) • ξ =
      f (g' P) • QcrHodgeFrame.evaluatedEulerOne GenericField
        (fun k ↦ f (g' (MvPolynomial.X k))) i) :
    (f (g genericF) * f (g (MvPolynomial.pderiv i genericF))) • ξ =
      f (g P) • QcrHodgeFrame.evaluatedEulerOne GenericField
        (fun k ↦ f (g (MvPolynomial.X k))) i := by
  have ht := homogeneous_algHom_rescale g g' (u : A) hu genericF Euler.genericF_homogeneous
  have hq := homogeneous_algHom_rescale g g' (u : A) hu
    (MvPolynomial.pderiv i genericF) (genericPartial_homogeneous i)
  have hp := homogeneous_algHom_rescale g g' (u : A) hu P hP
  have hz : (fun k ↦ f (g' (MvPolynomial.X k))) =
      f (u : A) • (fun k ↦ f (g (MvPolynomial.X k))) := by
    funext k
    exact (congrArg f (hu k)).trans (map_mul f _ _)
  have hΩ := (congrArg (fun z ↦ QcrHodgeFrame.evaluatedEulerOne GenericField z i) hz).trans
    (QcrHodgeFrame.evaluatedEulerOne_rescale (R := GenericField)
      (f (u : A)) (fun k ↦ f (g (MvPolynomial.X k))) i)
  exact cleared_primitive_rescale f 4 (u : A) (g genericF) (g' genericF)
    (g (MvPolynomial.pderiv i genericF)) (g' (MvPolynomial.pderiv i genericF))
    (g P) (g' P) u.isUnit ht hq hp _ _ ξ hΩ hξ

/-- The localized polynomial presentation of an actual ambient Jacobian chart. -/
def jacobianAmbientSectionsEquiv (ia : QcrEtaleCharts.ChartIdx) :
    jacobianAmbientRing ia ≃ₐ[GenericField] Sec sP5 (jacobianOpen ia) :=
  (jacobianProjEquiv ia).trans (jacobianProjSectionsEquiv ia)

/-- The six normalized coordinates as sections on an actual projective Jacobian chart. -/
def jacobianAmbientCoordinate (ia : QcrEtaleCharts.ChartIdx) (k : Fin 6) :
    Sec sP5 (jacobianOpen ia) :=
  jacobianAmbientSectionsEquiv ia
    (algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia)
      (chartVar GenericField 5 ia.val.2 k))

/-- Polynomial substitution agrees with the existing localized projective presentation. -/
lemma jacobianAmbientCoordinate_eval (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) :
    MvPolynomial.aeval (jacobianAmbientCoordinate ia) P =
      jacobianAmbientSectionsEquiv ia
        (algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia)
          (dehomogPoly GenericField 5 ia.val.2 P)) := by
  have h : MvPolynomial.aeval (jacobianAmbientCoordinate ia) =
      ((jacobianAmbientSectionsEquiv ia).toAlgHom.comp
        (IsScalarTower.toAlgHom GenericField (MvPolynomial (Fin 5) GenericField)
          (jacobianAmbientRing ia))).comp (dehomogPoly GenericField 5 ia.val.2) := by
    ext k
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, dehomogPoly]
    rfl
  exact congrArg (fun f : GenericSpatialPoly →ₐ[GenericField] Sec sP5 (jacobianOpen ia) ↦ f P) h

/-- Homogeneous fractions on a coordinate chart evaluate at its normalized coordinates. -/
lemma jacobianAmbientCoordinate_fraction (ia : QcrEtaleCharts.ChartIdx) (n : ℕ)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous (n • 1)) :
    MvPolynomial.aeval (jacobianAmbientCoordinate ia) P =
      jacobianProjSectionsEquiv ia
        (projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1)
          rfl (ProjSecAway.mk (projZeroEquiv GenericField 5)
            (mem_ProjGrad_X GenericField 5 ia.val.2) n P hP)) := by
  rw [jacobianAmbientCoordinate_eval]
  change jacobianProjSectionsEquiv ia
    (jacobianProjEquiv ia
      (algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia)
        (dehomogPoly GenericField 5 ia.val.2 P))) = _
  rw [jacobianProjEquiv_algebraMap]
  change jacobianProjSectionsEquiv ia
    (projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1)
      rfl ((projAwayEquivPoly GenericField 5 ia.val.2).symm
        (dehomogPoly GenericField 5 ia.val.2 P))) = _
  rw [← projAwayEquivPoly_mk GenericField 5 ia.val.2 n P hP,
    AlgEquiv.symm_apply_apply]

/-- The distinguished homogeneous coordinate is normalized to one. -/
lemma jacobianAmbientCoordinate_normalized (ia : QcrEtaleCharts.ChartIdx) :
    jacobianAmbientCoordinate ia ia.val.2 = 1 := by
  change jacobianAmbientSectionsEquiv ia
    (algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia)
      (chartVar GenericField 5 ia.val.2 ia.val.2)) = 1
  rw [chartVar_self, map_one, map_one]

lemma jacobianAmbientCoordinate_X_normalized (ia : QcrEtaleCharts.ChartIdx) :
    (MvPolynomial.aeval (jacobianAmbientCoordinate ia)).toRingHom
      (MvPolynomial.X ia.val.2 : GenericSpatialPoly) * (1 : Sec sP5 (jacobianOpen ia)) = 1 := by
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, mul_one] using
    jacobianAmbientCoordinate_normalized ia

/-- The normalized coordinate evaluator is the actual projective coordinate-chart map. -/
lemma jacobianAmbientCoordinate_homogeneousAwayEval (ia : QcrEtaleCharts.ChartIdx) :
    QcrGysinClass.homogeneousAwayEval
      (MvPolynomial.aeval (jacobianAmbientCoordinate ia)).toRingHom
      (MvPolynomial.X ia.val.2) 1 (jacobianAmbientCoordinate_X_normalized ia) =
    (jacobianProjSectionsEquiv ia).toRingHom.comp
      (projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1)
        rfl).toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨n, P, hP, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (ProjGrad GenericField 5) (mem_ProjGrad_X GenericField 5 ia.val.2) z
  rw [QcrGysinClass.homogeneousAwayEval_mk]
  simp only [one_pow, mul_one]
  change MvPolynomial.aeval (jacobianAmbientCoordinate ia) P =
    jacobianProjSectionsEquiv ia
      (projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1)
        rfl (ProjSecAway.mk (projZeroEquiv GenericField 5)
          (mem_ProjGrad_X GenericField 5 ia.val.2) n P hP))
  exact jacobianAmbientCoordinate_fraction ia n P hP

/-- The actual affine chart map is the projective map defined by the normalized coordinates. -/
lemma jacobianAmbientCoordinate_projectiveMap (ia : QcrEtaleCharts.ChartIdx) :
    QcrGysinClass.normalizedProjectiveMap
      (MvPolynomial.aeval (jacobianAmbientCoordinate ia)).toRingHom
      (MvPolynomial.X ia.val.2) 1 (jacobianAmbientCoordinate_X_normalized ia)
      (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1) =
      (jacobianOpen_isAffine ia).fromSpec := by
  unfold QcrGysinClass.normalizedProjectiveMap
  rw [jacobianAmbientCoordinate_homogeneousAwayEval]
  have hcomp : CommRingCat.ofHom ((jacobianProjSectionsEquiv ia).toRingHom.comp
      (projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1)
        rfl).toRingHom) =
      CommRingCat.ofHom
        (projAwayMapAlg (projZeroEquiv GenericField 5) (genericPartial_homogeneous ia.val.1)
          rfl).toRingHom ≫ CommRingCat.ofHom (jacobianProjSectionsEquiv ia).toRingHom := rfl
  erw [hcomp, Spec.map_comp, Category.assoc]
  have hfactor := Proj.SpecMap_awayMap_awayι (𝒜 := ProjGrad GenericField 5)
    (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1)
    (genericPartial_homogeneous ia.val.1)
    (rfl : MvPolynomial.X ia.val.2 * MvPolynomial.pderiv ia.val.1 genericF =
      MvPolynomial.X ia.val.2 * MvPolynomial.pderiv ia.val.1 genericF)
  erw [hfactor]
  exact projBasicOpenSections_fromSpec
    ((mem_ProjGrad_X GenericField 5 ia.val.2).mul (genericPartial_homogeneous ia.val.1))
    (by decide : 0 < 1 + 5) (jacobianOpen_isAffine ia)

/-- Normalized projective coordinates restricted to an ambient open. -/
def jacobianRestrictedPolynomialMap {W : P5_K.Opens} (ia : QcrEtaleCharts.ChartIdx)
    (hW : W ≤ jacobianOpen ia) : GenericSpatialPoly →ₐ[GenericField] Sec sP5 W :=
  (secRes sP5 hW).comp (MvPolynomial.aeval (jacobianAmbientCoordinate ia))

lemma jacobianRestrictedPolynomialMap_normalized {W : P5_K.Opens}
    (ia : QcrEtaleCharts.ChartIdx) (hW : W ≤ jacobianOpen ia) :
    jacobianRestrictedPolynomialMap ia hW (MvPolynomial.X ia.val.2) = 1 := by
  have hx : (MvPolynomial.aeval (jacobianAmbientCoordinate ia)).toRingHom
      (MvPolynomial.X ia.val.2) = 1 :=
    (mul_one _).symm.trans (jacobianAmbientCoordinate_X_normalized ia)
  exact (congrArg (secRes sP5 hW) hx).trans (map_one _)

lemma jacobianRestrictedPolynomialMap_projective {W : P5_K.Opens}
    (hW : IsAffineOpen W) (ia : QcrEtaleCharts.ChartIdx) (hle : W ≤ jacobianOpen ia) :
    QcrGysinClass.normalizedProjectiveMap (jacobianRestrictedPolynomialMap ia hle).toRingHom
      (MvPolynomial.X ia.val.2) 1
      ((mul_one _).trans (jacobianRestrictedPolynomialMap_normalized ia hle))
      (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1) = hW.fromSpec := by
  let f : GenericSpatialPoly →+* Sec sP5 (jacobianOpen ia) :=
    (MvPolynomial.aeval (jacobianAmbientCoordinate ia)).toRingHom
  let q : Sec sP5 (jacobianOpen ia) →+* Sec sP5 W := (secRes sP5 hle).toRingHom
  have hf : f (MvPolynomial.X ia.val.2) = 1 :=
    (mul_one _).symm.trans (jacobianAmbientCoordinate_X_normalized ia)
  have hq : (q.comp f) (MvPolynomial.X ia.val.2) = 1 :=
    jacobianRestrictedPolynomialMap_normalized ia hle
  have hcomp := QcrGysinClass.normalizedProjectiveMap_comp_one f q (MvPolynomial.X ia.val.2)
    hf hq (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1)
  refine hcomp.symm.trans ?_
  exact (congrArg (fun m ↦ Spec.map (CommRingCat.ofHom q) ≫ m)
    (jacobianAmbientCoordinate_projectiveMap ia)).trans
      ((jacobianOpen_isAffine ia).map_fromSpec hW (homOfLE hle).op)

/-- Coordinate tuples on any affine overlap differ by a unit. -/
lemma jacobianRestrictedPolynomialMap_rescale {W : P5_K.Opens}
    (hW : IsAffineOpen W) (ia jb : QcrEtaleCharts.ChartIdx)
    (hi : W ≤ jacobianOpen ia) (hj : W ≤ jacobianOpen jb) :
    ∃ u : (Sec sP5 W)ˣ, ∀ k : Fin 6,
      jacobianRestrictedPolynomialMap jb hj (MvPolynomial.X k) =
        (u : Sec sP5 W) * jacobianRestrictedPolynomialMap ia hi (MvPolynomial.X k) :=
  normalizedProjectiveCoordinates_rescale
    (jacobianRestrictedPolynomialMap ia hi).toRingHom
    (jacobianRestrictedPolynomialMap jb hj).toRingHom ia.val.2 jb.val.2
    (jacobianRestrictedPolynomialMap_normalized ia hi)
    (jacobianRestrictedPolynomialMap_normalized jb hj)
    ((jacobianRestrictedPolynomialMap_projective hW ia hi).trans
      (jacobianRestrictedPolynomialMap_projective hW jb hj).symm)

/-- The sextic evaluates to the exact local divisor equation used by global purity. -/
lemma jacobianAmbientCoordinate_equation (ia : QcrEtaleCharts.ChartIdx) :
    MvPolynomial.aeval (jacobianAmbientCoordinate ia) genericF = jacobianSection ia := by
  rw [jacobianAmbientCoordinate_eval]
  change jacobianProjSectionsEquiv ia
    (jacobianProjEquiv ia
      (algebraMap (MvPolynomial (Fin 5) GenericField) (jacobianAmbientRing ia)
        (dehomogPoly GenericField 5 ia.val.2 genericF))) = jacobianSection ia
  exact congrArg (jacobianProjSectionsEquiv ia)
    (jacobianProjEquiv_algebraMap ia (affineGenericEquation ia.val.2))

/-- The selected gradient component is a unit on the actual ambient Jacobian chart. -/
lemma jacobianAmbientCoordinate_gradient_unit (ia : QcrEtaleCharts.ChartIdx) :
    IsUnit (MvPolynomial.aeval (jacobianAmbientCoordinate ia)
      (MvPolynomial.pderiv ia.val.1 genericF)) := by
  rw [jacobianAmbientCoordinate_eval]
  exact (IsLocalization.Away.algebraMap_isUnit
    (S := jacobianAmbientRing ia)
    (dehomogPoly GenericField 5 ia.val.2 (MvPolynomial.pderiv ia.val.1 genericF))).map
      (jacobianAmbientSectionsEquiv ia).toMonoidHom

lemma jacobianRestrictedGradient_unit {W : P5_K.Opens}
    (ia : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia) :
    IsUnit (jacobianRestrictedPolynomialMap ia hi (MvPolynomial.pderiv ia.val.1 genericF)) :=
  (jacobianAmbientCoordinate_gradient_unit ia).map (secRes sP5 hi)

lemma jacobianRestrictedGradient_unit_other {W : P5_K.Opens}
    (hW : IsAffineOpen W) (ia jb : QcrEtaleCharts.ChartIdx)
    (hi : W ≤ jacobianOpen ia) (hj : W ≤ jacobianOpen jb) :
    IsUnit (jacobianRestrictedPolynomialMap ia hi (MvPolynomial.pderiv jb.val.1 genericF)) := by
  obtain ⟨u, hu⟩ := jacobianRestrictedPolynomialMap_rescale hW ia jb hi hj
  have hscale := homogeneous_algHom_rescale
    (jacobianRestrictedPolynomialMap ia hi) (jacobianRestrictedPolynomialMap jb hj)
    (u : Sec sP5 W) hu (MvPolynomial.pderiv jb.val.1 genericF)
    (genericPartial_homogeneous jb.val.1)
  have hprod : IsUnit ((u : Sec sP5 W) ^ 5 *
      jacobianRestrictedPolynomialMap ia hi (MvPolynomial.pderiv jb.val.1 genericF)) :=
    hscale ▸ jacobianRestrictedGradient_unit jb hj
  exact (IsUnit.mul_iff.mp hprod).2

/-- The normalized polynomial evaluator on an actual complement chart. -/
def jacobianComplementPolynomialMap (ia : QcrEtaleCharts.ChartIdx) :
    GenericSpatialPoly →ₐ[GenericField] Sec sU (jU ⁻¹ᵁ jacobianOpen ia) :=
  (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))).comp
    (MvPolynomial.aeval (jacobianAmbientCoordinate ia))

lemma jacobianComplementPolynomialMap_X_normalized (ia : QcrEtaleCharts.ChartIdx) :
    jacobianComplementPolynomialMap ia (MvPolynomial.X ia.val.2) = 1 := by
  have hx : (MvPolynomial.aeval (jacobianAmbientCoordinate ia)).toRingHom
      (MvPolynomial.X ia.val.2) = 1 :=
    (mul_one _).symm.trans (jacobianAmbientCoordinate_X_normalized ia)
  exact (congrArg (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))) hx).trans
    (map_one _)

lemma jacobianComplementPolynomialMap_equation (ia : QcrEtaleCharts.ChartIdx) :
    jacobianComplementPolynomialMap ia genericF =
      secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)) (jacobianSection ia) :=
  congrArg (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)))
    (jacobianAmbientCoordinate_equation ia)

def jacobianComplementEquationInverse (ia : QcrEtaleCharts.ChartIdx) :
    Sec sU (jU ⁻¹ᵁ jacobianOpen ia) :=
  ↑(jacobianComplementRestriction_isLocalization ia).map_unit.unit⁻¹

lemma jacobianComplementEquationInverse_spec (ia : QcrEtaleCharts.ChartIdx) :
    jacobianComplementPolynomialMap ia genericF * jacobianComplementEquationInverse ia = 1 := by
  rw [jacobianComplementPolynomialMap_equation]
  simpa only [jacobianComplementEquationInverse, IsUnit.unit_spec] using
    Units.mul_inv (jacobianComplementRestriction_isLocalization ia).map_unit.unit

/-- Each Jacobian complement chart is a principal affine open inside the ambient chart. -/
lemma jacobianComplement_isAffine (ia : QcrEtaleCharts.ChartIdx) :
    IsAffineOpen (jU ⁻¹ᵁ jacobianOpen ia) := by
  apply jU.isAffineOpen_iff_of_isOpenImmersion.mp
  have hImage : jU ''ᵁ (jU ⁻¹ᵁ jacobianOpen ia) =
      (ProjSpace GenericField 5).basicOpen (jacobianSection ia) := by
    have h := (jU.image_preimage_eq_opensRange_inf (jacobianOpen ia)).trans
      (congrArg (fun V ↦ V ⊓ jacobianOpen ia) (Scheme.Opens.opensRange_ι complementOpen))
    exact h.trans ((inf_comm _ _).trans (jacobianSection_basicOpen ia).symm)
  rw [hImage]
  exact (jacobianOpen_isAffine ia).basicOpen (jacobianSection ia)

/-- The actual complement chart map evaluated using its normalized coordinate denominator. -/
lemma jacobianComplementPolynomialMap_projective (ia : QcrEtaleCharts.ChartIdx) :
    QcrGysinClass.normalizedProjectiveMap (jacobianComplementPolynomialMap ia).toRingHom
      (MvPolynomial.X ia.val.2) 1
      ((mul_one _).trans (jacobianComplementPolynomialMap_X_normalized ia))
      (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1) =
    (jacobianComplement_isAffine ia).fromSpec ≫ jU := by
  let f : GenericSpatialPoly →+* Sec sP5 (jacobianOpen ia) :=
    (MvPolynomial.aeval (jacobianAmbientCoordinate ia)).toRingHom
  let q : Sec sP5 (jacobianOpen ia) →+* Sec sU (jU ⁻¹ᵁ jacobianOpen ia) :=
    (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))).toRingHom
  have hf : f (MvPolynomial.X ia.val.2) = 1 := by
    simpa only [mul_one] using jacobianAmbientCoordinate_X_normalized ia
  have hq : (q.comp f) (MvPolynomial.X ia.val.2) = 1 :=
    jacobianComplementPolynomialMap_X_normalized ia
  have hcomp := QcrGysinClass.normalizedProjectiveMap_comp_one f q (MvPolynomial.X ia.val.2)
    hf hq (mem_ProjGrad_X GenericField 5 ia.val.2) (by decide : 0 < 1)
  refine hcomp.symm.trans ?_
  exact (congrArg (fun m ↦ Spec.map (CommRingCat.ofHom q) ≫ m)
    (jacobianAmbientCoordinate_projectiveMap ia)).trans
      (IsAffineOpen.SpecMap_appLE_fromSpec jU (jacobianOpen_isAffine ia)
        (jacobianComplement_isAffine ia) le_rfl)

/-- The same actual complement chart map evaluated using the invertible sextic denominator. -/
lemma jacobianComplementPolynomialMap_projective_F (ia : QcrEtaleCharts.ChartIdx) :
    QcrGysinClass.normalizedProjectiveMap (jacobianComplementPolynomialMap ia).toRingHom
      genericF (jacobianComplementEquationInverse ia) (jacobianComplementEquationInverse_spec ia)
      Euler.genericF_homogeneous (by decide : 0 < 6) =
    (jacobianComplement_isAffine ia).fromSpec ≫ jU :=
  (normalizedProjectiveMap_one_six (jacobianComplementPolynomialMap ia).toRingHom
    (MvPolynomial.X ia.val.2) genericF 1 (jacobianComplementEquationInverse ia)
    ((mul_one _).trans (jacobianComplementPolynomialMap_X_normalized ia))
    (jacobianComplementEquationInverse_spec ia) (mem_ProjGrad_X GenericField 5 ia.val.2)
    Euler.genericF_homogeneous).symm.trans (jacobianComplementPolynomialMap_projective ia)

/-- Restriction of the global affine complement presentation to a Jacobian chart. -/
def jacobianComplementGlobalMap (ia : QcrEtaleCharts.ChartIdx) :
    complementRing →ₐ[GenericField] Sec sU (jU ⁻¹ᵁ jacobianOpen ia) :=
  (secRes sU le_top).comp complementSectionsEquiv.toAlgHom

lemma jacobianComplementGlobalMap_fromSpec (ia : QcrEtaleCharts.ChartIdx) :
    Spec.map (CommRingCat.ofHom (jacobianComplementGlobalMap ia).toRingHom) ≫
      Proj.awayι (ProjGrad GenericField 5) genericF Euler.genericF_homogeneous
        (by decide : 0 < 6) =
      (jacobianComplement_isAffine ia).fromSpec ≫ jU := by
  have hcomp : CommRingCat.ofHom (jacobianComplementGlobalMap ia).toRingHom =
      CommRingCat.ofHom complementSectionsEquiv.toRingHom ≫
        CommRingCat.ofHom (secRes sU (le_top : jU ⁻¹ᵁ jacobianOpen ia ≤ ⊤)).toRingHom := rfl
  erw [hcomp, Spec.map_comp, Category.assoc, complementSectionsEquiv_fromSpec]
  erw [← Category.assoc]
  exact congrArg (fun m ↦ m ≫ jU)
    ((isAffineOpen_top U_X).map_fromSpec (jacobianComplement_isAffine ia)
      (homOfLE (le_top : jU ⁻¹ᵁ jacobianOpen ia ≤ ⊤)).op)

/-- Actual section restriction is homogeneous evaluation at the normalized chart coordinates. -/
lemma jacobianComplementGlobalMap_eval (ia : QcrEtaleCharts.ChartIdx) :
    (jacobianComplementGlobalMap ia).toRingHom =
      QcrGysinClass.homogeneousAwayEval (jacobianComplementPolynomialMap ia).toRingHom
        genericF (jacobianComplementEquationInverse ia)
        (jacobianComplementEquationInverse_spec ia) := by
  have hmap := (jacobianComplementGlobalMap_fromSpec ia).trans
    (jacobianComplementPolynomialMap_projective_F ia).symm
  have h := Spec.map_injective
    (cancel_iso_then_mono
      (Proj.basicOpenIsoSpec (ProjGrad GenericField 5) genericF Euler.genericF_homogeneous
        (by decide : 0 < 6))
      (Proj.basicOpen (ProjGrad GenericField 5) genericF).ι _ _ hmap)
  exact congrArg (fun f ↦ f.hom) h

/-- Evaluate the localized affine cone at the normalized complement-chart coordinates. -/
def jacobianConeNormalize (ia : QcrEtaleCharts.ChartIdx) :
    Euler.LocalizedRing →ₐ[GenericField] Sec sU (jU ⁻¹ᵁ jacobianOpen ia) :=
  IsLocalization.Away.liftAlgHom (f := jacobianComplementPolynomialMap ia) genericF
    (isUnit_iff_exists_inv.mpr ⟨jacobianComplementEquationInverse ia,
      jacobianComplementEquationInverse_spec ia⟩)

lemma jacobianConeNormalize_polynomial (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) :
    jacobianConeNormalize ia (algebraMap GenericSpatialPoly Euler.LocalizedRing P) =
      jacobianComplementPolynomialMap ia P := by
  simp only [jacobianConeNormalize, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq]
  rfl

/-- Normalizing after homogeneous affine descent equals actual chart restriction. -/
lemma jacobianConeNormalize_square (ia : QcrEtaleCharts.ChartIdx) :
    (jacobianConeNormalize ia).comp (awayValAlg genericF) = jacobianComplementGlobalMap ia := by
  apply AlgHom.toRingHom_injective
  exact (jacobianComplementGlobalMap_eval ia).symm

lemma jacobianConeNormalize_volume (ia : QcrEtaleCharts.ChartIdx) :
    deRhamMap (jacobianConeNormalize ia) 5 Euler.eulerVolume =
      evaluatedEulerFive (K := GenericField)
        (fun k ↦ jacobianComplementPolynomialMap ia (MvPolynomial.X k)) := by
  have h := eulerVolume_evaluation (jacobianConeNormalize ia)
    (fun k ↦ algebraMap GenericSpatialPoly Euler.LocalizedRing (MvPolynomial.X k))
    Euler.eulerCoord Euler.eulerCoord_D_X
  have hz :
      (fun k ↦ jacobianConeNormalize ia
        (algebraMap GenericSpatialPoly Euler.LocalizedRing (MvPolynomial.X k))) =
      (fun k ↦ jacobianComplementPolynomialMap ia (MvPolynomial.X k)) :=
    funext (fun k ↦ jacobianConeNormalize_polynomial ia (MvPolynomial.X k))
  exact Subtype.ext ((deRhamMap_coe (jacobianConeNormalize ia) 5 Euler.eulerVolume).trans
    (h.trans (congrArg (fun z ↦ (evaluatedEulerFive (K := GenericField) z).val) hz)))

/-- Restriction of the global affine pole form is the normalized Euler pole form. -/
lemma affinePoleForm_on_jacobian (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamMap (jacobianComplementGlobalMap ia) 5 (affinePoleForm P hP) =
      deRhamMap (jacobianConeNormalize ia) 5 (Euler.poleTopForm 1 P hP).val := by
  calc
    _ = deRhamMap ((jacobianConeNormalize ia).comp (awayValAlg genericF)) 5
        (affinePoleForm P hP) :=
      congrArg (fun f ↦ deRhamMap f 5 (affinePoleForm P hP))
        (jacobianConeNormalize_square ia).symm
    _ = deRhamMap (jacobianConeNormalize ia) 5
        (deRhamMap (awayValAlg genericF) 5 (affinePoleForm P hP)) :=
      deRhamMap_comp_apply _ _ _ _
    _ = _ := congrArg (deRhamMap (jacobianConeNormalize ia) 5) (affinePoleForm_cone P hP)

/-- Inverse of the selected partial derivative in the actual Jacobian section ring. -/
def jacobianGradientInverse (ia : QcrEtaleCharts.ChartIdx) :
    Sec sP5 (jacobianOpen ia) :=
  ↑(jacobianAmbientCoordinate_gradient_unit ia).unit⁻¹

lemma jacobianGradientInverse_mul (ia : QcrEtaleCharts.ChartIdx) :
    jacobianGradientInverse ia *
      MvPolynomial.aeval (jacobianAmbientCoordinate ia) (MvPolynomial.pderiv ia.val.1 genericF) =
      1 := by
  simpa only [jacobianGradientInverse, IsUnit.unit_spec] using
    Units.inv_mul (jacobianAmbientCoordinate_gradient_unit ia).unit

/-- The regular numerator of the simple-pole primitive on an actual ambient chart. -/
def jacobianPolePrimitive (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    deRhamModule GenericField (Sec sP5 (jacobianOpen ia)) 4 :=
  (MvPolynomial.aeval (jacobianAmbientCoordinate ia) P * jacobianGradientInverse ia) •
    QcrHodgeFrame.evaluatedEulerOne GenericField (jacobianAmbientCoordinate ia) ia.val.1

/-- The actual local primitive splits the double-pole numerator with the chosen equation. -/
lemma jacobianPolePrimitive_wedge (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    dtWedge (K := GenericField) (jacobianSection ia) 4 (jacobianPolePrimitive ia P) =
      MvPolynomial.aeval (jacobianAmbientCoordinate ia) P •
        evaluatedEulerFive (K := GenericField) (jacobianAmbientCoordinate ia) := by
  exact normalized_pole_primitive_wedge genericF P (jacobianAmbientCoordinate ia) ia
    (jacobianGradientInverse ia) (jacobianGradientInverse_mul ia)
    (jacobianAmbientCoordinate_normalized ia) (jacobianSection ia)
    (jacobianAmbientCoordinate_equation ia)

lemma jacobianPolePrimitive_normalNumerator (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) :
    deRhamMap (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))) 5
      (dtWedge (K := GenericField) (jacobianSection ia) 4 (jacobianPolePrimitive ia P)) =
    jacobianComplementPolynomialMap ia P • evaluatedEulerFive (K := GenericField)
      (fun k ↦ jacobianComplementPolynomialMap ia (MvPolynomial.X k)) := by
  exact Euler_numerator_map
    (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)))
    (jacobianAmbientCoordinate ia) _
    (fun k ↦ (congrArg (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)))
      (MvPolynomial.aeval_X (jacobianAmbientCoordinate ia) k)).symm)
    (jacobianSection ia) (MvPolynomial.aeval (jacobianAmbientCoordinate ia) P) _ rfl
    (jacobianPolePrimitive ia P) (jacobianPolePrimitive_wedge ia P)

lemma jacobianPolePrimitive_clear (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    MvPolynomial.aeval (jacobianAmbientCoordinate ia) (MvPolynomial.pderiv ia.val.1 genericF) •
      jacobianPolePrimitive ia P =
    MvPolynomial.aeval (jacobianAmbientCoordinate ia) P •
      QcrHodgeFrame.evaluatedEulerOne GenericField (jacobianAmbientCoordinate ia) ia.val.1 :=
  simple_pole_clear
    (MvPolynomial.aeval (jacobianAmbientCoordinate ia) (MvPolynomial.pderiv ia.val.1 genericF))
    (jacobianGradientInverse ia) (MvPolynomial.aeval (jacobianAmbientCoordinate ia) P)
    ((mul_comm _ _).trans (jacobianGradientInverse_mul ia))
    (QcrHodgeFrame.evaluatedEulerOne GenericField (jacobianAmbientCoordinate ia) ia.val.1)

/-- The actual simple-pole correction on the complement of a Jacobian chart. -/
def jacobianComplementPrimitive (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    deRhamModule GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 4 :=
  simplePolePrimitive (jacobianComplementRestriction_isLocalization ia).map_unit 4
    (jacobianPolePrimitive ia P)

lemma jacobianComplementPrimitive_spec (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) :
    secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)) (jacobianSection ia) •
      jacobianComplementPrimitive ia P =
    deRhamMap (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))) 4
      (jacobianPolePrimitive ia P) :=
  simplePolePrimitive_spec (jacobianComplementRestriction_isLocalization ia).map_unit 4
    (jacobianPolePrimitive ia P)

lemma jacobianComplementPrimitive_clear (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) :
    (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)) (jacobianSection ia) *
      secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))
        (MvPolynomial.aeval (jacobianAmbientCoordinate ia)
          (MvPolynomial.pderiv ia.val.1 genericF))) • jacobianComplementPrimitive ia P =
    secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))
      (MvPolynomial.aeval (jacobianAmbientCoordinate ia) P) •
      deRhamMap (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))) 4
        (QcrHodgeFrame.evaluatedEulerOne GenericField (jacobianAmbientCoordinate ia) ia.val.1) := by
  exact cleared_simple_primitive
    (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia))) (jacobianSection ia)
    (MvPolynomial.aeval (jacobianAmbientCoordinate ia) (MvPolynomial.pderiv ia.val.1 genericF))
    (MvPolynomial.aeval (jacobianAmbientCoordinate ia) P) (jacobianPolePrimitive ia P)
    (QcrHodgeFrame.evaluatedEulerOne GenericField (jacobianAmbientCoordinate ia) ia.val.1)
    (jacobianComplementPrimitive ia P) (jacobianComplementPrimitive_spec ia P)
    (jacobianPolePrimitive_clear ia P)

/-- A Jacobian primitive restricted to an arbitrary complement overlap. -/
def jacobianRestrictedPrimitive {W : P5_K.Opens} {V : U_X.Opens}
    (ia : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hV : V ≤ jU ⁻¹ᵁ W) (P : GenericSpatialPoly) : deRhamModule GenericField (Sec sU V) 4 :=
  deRhamMap (secRes sU (hV.trans (jU.preimage_mono hi))) 4
    (jacobianComplementPrimitive ia P)

lemma jacobianRestrictedPrimitive_clear {W : P5_K.Opens} {V : U_X.Opens}
    (ia : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hV : V ≤ jU ⁻¹ᵁ W) (P : GenericSpatialPoly) :
    (secPullback jU_comp_sP5 hV (jacobianRestrictedPolynomialMap ia hi genericF) *
      secPullback jU_comp_sP5 hV (jacobianRestrictedPolynomialMap ia hi
        (MvPolynomial.pderiv ia.val.1 genericF))) • jacobianRestrictedPrimitive ia hi hV P =
    secPullback jU_comp_sP5 hV (jacobianRestrictedPolynomialMap ia hi P) •
      QcrHodgeFrame.evaluatedEulerOne GenericField
        (fun k ↦ secPullback jU_comp_sP5 hV
          (jacobianRestrictedPolynomialMap ia hi (MvPolynomial.X k))) ia.val.1 := by
  exact cleared_euler_primitive_natural
    (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)))
    (secPullback jU_comp_sP5 hV) (secRes sP5 hi)
    (secRes sU (hV.trans (jU.preimage_mono hi)))
    (secPullback_secRes_square jU_comp_sP5 hi hV) genericF P
    (jacobianAmbientCoordinate ia) ia.val.1 (jacobianSection ia)
    (jacobianAmbientCoordinate_equation ia) (jacobianComplementPrimitive ia P)
    (jacobianComplementPrimitive_clear ia P)

/-- Both local primitives have their cleared identity in the first chart's coordinates. -/
lemma jacobianRestrictedPrimitive_common_clear {W : P5_K.Opens} {V : U_X.Opens}
    (hW : IsAffineOpen W) (ia jb : QcrEtaleCharts.ChartIdx)
    (hi : W ≤ jacobianOpen ia) (hj : W ≤ jacobianOpen jb) (hV : V ≤ jU ⁻¹ᵁ W)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    (secPullback jU_comp_sP5 hV (jacobianRestrictedPolynomialMap ia hi genericF) *
      secPullback jU_comp_sP5 hV (jacobianRestrictedPolynomialMap ia hi
        (MvPolynomial.pderiv jb.val.1 genericF))) • jacobianRestrictedPrimitive jb hj hV P =
    secPullback jU_comp_sP5 hV (jacobianRestrictedPolynomialMap ia hi P) •
      QcrHodgeFrame.evaluatedEulerOne GenericField
        (fun k ↦ secPullback jU_comp_sP5 hV
          (jacobianRestrictedPolynomialMap ia hi (MvPolynomial.X k))) jb.val.1 := by
  obtain ⟨u, hu⟩ := jacobianRestrictedPolynomialMap_rescale hW ia jb hi hj
  exact common_euler_primitive_clear (secPullback jU_comp_sP5 hV)
    (jacobianRestrictedPolynomialMap ia hi) (jacobianRestrictedPolynomialMap jb hj)
    jb.val.1 u hu P hP (jacobianRestrictedPrimitive jb hj hV P)
    (jacobianRestrictedPrimitive_clear jb hj hV P)

def jacobianRestrictedGradientInverse {W : P5_K.Opens}
    (ia : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia) : Sec sP5 W :=
  ↑(jacobianRestrictedGradient_unit ia hi).unit⁻¹

lemma jacobianRestrictedGradientInverse_spec {W : P5_K.Opens}
    (ia : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia) :
    jacobianRestrictedGradientInverse ia hi *
      jacobianRestrictedPolynomialMap ia hi (MvPolynomial.pderiv ia.val.1 genericF) = 1 := by
  simpa only [jacobianRestrictedGradientInverse, IsUnit.unit_spec] using
    Units.inv_mul (jacobianRestrictedGradient_unit ia hi).unit

def jacobianOverlapRightInverse {W : P5_K.Opens} (hW : IsAffineOpen W)
    (ia jb : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hj : W ≤ jacobianOpen jb) : Sec sP5 W :=
  ↑(jacobianRestrictedGradient_unit_other hW ia jb hi hj).unit⁻¹

lemma jacobianOverlapRightInverse_spec {W : P5_K.Opens} (hW : IsAffineOpen W)
    (ia jb : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hj : W ≤ jacobianOpen jb) :
    jacobianOverlapRightInverse hW ia jb hi hj *
      jacobianRestrictedPolynomialMap ia hi (MvPolynomial.pderiv jb.val.1 genericF) = 1 := by
  simpa only [jacobianOverlapRightInverse, IsUnit.unit_spec] using
    Units.inv_mul (jacobianRestrictedGradient_unit_other hW ia jb hi hj).unit

/-- The regular three-form whose negative is the residue of the primitive difference. -/
def jacobianOverlapGamma {W : P5_K.Opens} (hW : IsAffineOpen W)
    (ia jb : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hj : W ≤ jacobianOpen jb) (P : GenericSpatialPoly) :
    deRhamModule GenericField (Sec sP5 W) 3 :=
  (jacobianRestrictedPolynomialMap ia hi P * jacobianRestrictedGradientInverse ia hi *
    jacobianOverlapRightInverse hW ia jb hi hj) •
    QcrHodgeFrame.evaluatedEulerTwo GenericField
      (fun k ↦ jacobianRestrictedPolynomialMap ia hi (MvPolynomial.X k)) ia.val.1 jb.val.1

def jacobianOverlapRegular {W : P5_K.Opens} (hW : IsAffineOpen W)
    (ia jb : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hj : W ≤ jacobianOpen jb) (P : GenericSpatialPoly) :
    deRhamModule GenericField (Sec sP5 W) 4 :=
  (jacobianRestrictedPolynomialMap ia hi P * jacobianRestrictedGradientInverse ia hi *
    jacobianOverlapRightInverse hW ia jb hi hj) •
      (6 • evaluatedNormalFour (K := GenericField)
        (fun k ↦ jacobianRestrictedPolynomialMap ia hi (MvPolynomial.X k)) ia.val.1 jb.val.1)

lemma jacobianRestrictedPrimitive_difference_numerator
    {W : P5_K.Opens} {V : U_X.Opens} (hW : IsAffineOpen W)
    (ia jb : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hj : W ≤ jacobianOpen jb) (hV : V ≤ jU ⁻¹ᵁ W)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) (t : Sec sP5 W)
    (ht : jacobianRestrictedPolynomialMap ia hi genericF = t) :
    secPullback jU_comp_sP5 hV t •
        (jacobianRestrictedPrimitive jb hj hV P - jacobianRestrictedPrimitive ia hi hV P) =
      deRhamMap (secPullback jU_comp_sP5 hV) 4
        (dtWedge (K := GenericField) t 3 (-jacobianOverlapGamma hW ia jb hi hj P) +
          t • jacobianOverlapRegular hW ia jb hi hj P) := by
  exact overlap_numerator_of_cleared (secPullback jU_comp_sP5 hV)
    (jacobianRestrictedPolynomialMap ia hi) ia.val.1 jb.val.1 P t ht
    (jacobianRestrictedGradientInverse ia hi) (jacobianOverlapRightInverse hW ia jb hi hj)
    (jacobianRestrictedGradientInverse_spec ia hi)
    (jacobianOverlapRightInverse_spec hW ia jb hi hj)
    (jacobianRestrictedPrimitive ia hi hV P) (jacobianRestrictedPrimitive jb hj hV P)
    (jacobianRestrictedPrimitive_clear ia hi hV P)
    (jacobianRestrictedPrimitive_common_clear hW ia jb hi hj hV P hP)

/-- The actual difference of chart primitives is logarithmic on every overlap. -/
theorem jacobianRestrictedPrimitive_difference_log
    {W : P5_K.Opens} {V : U_X.Opens} (hW : IsAffineOpen W)
    (ia jb : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hj : W ≤ jacobianOpen jb) (hV : V ≤ jU ⁻¹ᵁ W)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) (t : Sec sP5 W)
    (ht : jacobianRestrictedPolynomialMap ia hi genericF = t)
    (hu : IsUnit (secPullback jU_comp_sP5 hV t)) :
    jacobianRestrictedPrimitive jb hj hV P - jacobianRestrictedPrimitive ia hi hV P ∈
      logForms (K := GenericField) (secPullback jU_comp_sP5 hV) t 4 :=
  logForms_of_normal_numerator hu 3 (-jacobianOverlapGamma hW ia jb hi hj P)
    (jacobianOverlapRegular hW ia jb hi hj P) _
    (jacobianRestrictedPrimitive_difference_numerator hW ia jb hi hj hV P hP t ht)

/-- Residue of the actual overlap primitive difference is the negative Griffiths three-form. -/
theorem jacobianRestrictedPrimitive_difference_residue
    {W : P5_K.Opens} {V : U_X.Opens} (hW : IsAffineOpen W)
    (ia jb : QcrEtaleCharts.ChartIdx) (hi : W ≤ jacobianOpen ia)
    (hj : W ≤ jacobianOpen jb) (hV : V ≤ jU ⁻¹ᵁ W)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) (t : Sec sP5 W)
    (ht : jacobianRestrictedPolynomialMap ia hi genericF = t)
    {C : Type} [CommRing C] [Algebra GenericField C] (g : Sec sP5 W →ₐ[GenericField] C)
    (hf : IsAlgLocAway (secPullback jU_comp_sP5 hV) t) (hg : IsAlgQuotBy g t)
    (hs : IsSmoothPrincipal GenericField t) :
    localRes (secPullback jU_comp_sP5 hV) g t hf hg hs 3
      ⟨jacobianRestrictedPrimitive jb hj hV P - jacobianRestrictedPrimitive ia hi hV P,
        jacobianRestrictedPrimitive_difference_log hW ia jb hi hj hV P hP t ht hf.map_unit⟩ =
      -deRhamMap g 3 (jacobianOverlapGamma hW ia jb hi hj P) :=
  (localRes_spec hf hg hs 3 _ (-jacobianOverlapGamma hW ia jb hi hj P)
    (jacobianOverlapRegular hW ia jb hi hj P)
    (jacobianRestrictedPrimitive_difference_numerator hW ia jb hi hj hV P hP t ht)).trans
      ((deRhamMap g 3).map_neg _)

end QcrAlphaFrameChart

end

end

section

/-!
# Geometric logarithmic residue representative of the Griffiths frame

The actual Jacobian charts identify the Euler pole classes with two-component
Čech–de Rham residue representatives.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrSymbols QcrGriffithsBridge QcrHypersurfaceResidue
open QcrHypersurfaceBridge QcrHypersurfaceFinal

namespace QcrAlphaFrameChart

/-- Keep the field's ring parent identical to the concrete localization ring instance. -/
@[instance_reducible]
noncomputable def alphaFrameField : Field GenericField where
  __ := (inferInstance : CommRing GenericField)
  __ := (inferInstance : DivisionRing GenericField)

attribute [local instance] alphaFrameField

private theorem alphaFrameSeparated : P5_K.IsSeparated := inferInstance

attribute [local instance] alphaFrameSeparated

private def alphaFrameDivisorData :
    @SmoothDivisorData GenericField alphaFrameField P5_K U_X genericX
      alphaFrameSeparated QcrHypersurfaceBridge.instIsSeparatedU_X
      QcrHypersurfaceBridge.instIsSeparatedGenericX sP5 sU sX jU iX
      jU_comp_sP5 iX_comp_sP5 :=
  hypersurfaceDivisorData

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] QcrGysinClass.genericCurveToProjective
  QcrGysinClass.genericCurveToX QcrCurveIncidence.genericCurveChart

private def poleClosed {K : Type} [CommRing K] {U : Scheme} [U.IsSeparated]
    (s : U ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover U)
    (w : cechObj s V.open_ 5 0) : Prop :=
  (cechDeRhamComplex s V).d 5
    ((cechDeRhamBicomplex s V).totSingle (by decide : 5 + 0 = 5) w) = 0

private def poleCechClass {K : Type} [CommRing K] {U : Scheme} [U.IsSeparated]
    (s : U ⟶ Spec (CommRingCat.of K)) (hU : Nonempty (FinAffineCover U))
    (V : FinAffineCover U) (w : cechObj s V.open_ 5 0) (hw : poleClosed s V w) :
    H_dR s hU 5 :=
  H_dR_equiv s hU V 5 ((cechDeRhamComplex s V).mkH 5
    ((cechDeRhamBicomplex s V).totSingle (by decide : 5 + 0 = 5) w) hw)

private def twoStepRep {K : Type} [CommRing K] {Z : Scheme} [Z.IsSeparated]
    (s : Z ⟶ Spec (CommRingCat.of K)) (hZ : Nonempty (FinAffineCover Z))
    (V : FinAffineCover Z) (c : cechObj s V.open_ 3 1) (v : H_dR s hZ 4) : Prop :=
  ∃ b : cechObj s V.open_ 4 0,
    ∃ hc : cechDiff s V.open_ 3 1 c = 0,
    ∃ hcb : cechDeRhamDH s V 3 1 c = cechDiff s V.open_ 4 0 b,
    ∃ hb : cechDeRhamDH s V 4 0 b = 0,
      v = H_dR_equiv s hZ V 4 (cechDeRhamLiftClass s V 3 c b hc hcb hb)

private def familyDiffEq {K : Type} [CommRing K] {U : Scheme}
    (s : U ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → U.Opens)
    (c : cechObj s V 4 0) (α : Fin 2 → Fin m)
    (x y : deRhamSec s (opensInter V α) 4) : Prop :=
  cechDiff s V 4 0 c α = x - y

section LogarithmicResidue

variable {K : Type} [Field K] [CharZero K]
  {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
  {sM : M ⟶ Spec (CommRingCat.of K)}
  {sU' : U ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)}
  {j : U ⟶ M} {i : Z ⟶ M} {hj : j ≫ sM = sU'} {hi : i ≫ sM = sZ}
  (D : SmoothDivisorData (K := K) hj hi)

private def correctedLog (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0) : Prop :=
  w + cechDeRhamDH sU' D.covU 4 0 ξ ∈ D.logSub 5 0

private def primitiveLog (ξ : cechObj sU' D.covU.open_ 4 0) : Prop :=
  cechDiff sU' D.covU.open_ 4 0 ξ ∈ D.logSub 4 1

/-- Apply local Poincaré residue to a logarithmic Čech cochain. -/
def residueCech (p q : ℕ) :
    D.logBicomplex.obj (p + 1) q → cechObj sZ D.covZ.open_ p q :=
  fun c α ↦ localRes (D.mapU α) (D.mapZ α) (D.t α)
    (D.hLoc α) (D.hQuot α) (D.hSmooth α) p ⟨c.val α, c.property α⟩

private def gammaOf (ξ : cechObj sU' D.covU.open_ 4 0) (hξ : primitiveLog D ξ) :
    cechObj sZ D.covZ.open_ 3 1 :=
  residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hξ⟩

private lemma gammaOf_eq (ξ : cechObj sU' D.covU.open_ 4 0) (hξ : primitiveLog D ξ) :
    gammaOf D ξ hξ = residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hξ⟩ := rfl

/-- Residue converts the degree-five two-slot correction to the signed degree-four lift. -/
lemma resObj_twoStep (c : D.logBicomplex.obj 4 1) (b : D.logBicomplex.obj 5 0) :
    D.resObj 4 (D.logBicomplex.twoStep 4 c b) =
      (cechDeRhamBicomplex sZ D.covZ).twoStep 3 (residueCech D 3 1 c)
        (-residueCech D 4 0 b) := by
  funext p q hpq α
  have hn := hpq.down
  cases q with
  | zero =>
    have hp : p = 4 := by omega
    subst p
    let α' : Fin 1 → Fin D.covM.m := α
    change localRes (D.mapU α') (D.mapZ α') (D.t α')
      (D.hLoc α') (D.hQuot α') (D.hSmooth α') 4
        ⟨(((-1 : ℤ) ^ 4 • b).val) α', _⟩ =
      (((-1 : ℤ) ^ 3) • (-residueCech D 4 0 b)) α
    norm_num
    rfl
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 3 := by omega
      subst p
      rfl
    | succ q =>
      change localRes (D.mapU α) (D.mapZ α) (D.t α)
        (D.hLoc α) (D.hQuot α) (D.hSmooth α) p 0 = 0
      exact map_zero _

/-- Residue of a logarithmic cocycle is closed with the total-complex sign. -/
lemma resObj_four_closed (b : D.logComplex.obj 5) (hb : D.logComplex.d 5 b = 0) :
    (cechDeRhamComplex sZ D.covZ).d 4 (D.resObj 4 b) = 0 := by
  have h := D.resObj_totD 4 b
  change D.resObj 5 (D.logComplex.d 5 b) =
    -(cechDeRhamComplex sZ D.covZ).d 4 (D.resObj 4 b) at h
  have hz : D.resObj 5 (D.logComplex.d 5 b) = 0 :=
    (congrArg (D.resObj 5) hb).trans (D.resObj 5).map_zero
  exact neg_eq_zero.mp (h.symm.trans hz)

/-- On logarithmic cohomology the global residue is the residue map on the fibre. -/
lemma residue_log_cohomology
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (v : D.logComplex.H 5) :
    D.residue hM hU hZ 4
      (H_dR_equiv sU' hU D.covU 5 (D.incl2.mapH 5 v)) =
    H_dR_equiv sZ hZ D.covZ 4
      (D.shift2ZEquiv 4 (D.fibResMap.mapH 6 (KComplex.fibConnecting D.incl1 6 v))) := by
  have hsq :
      (pullbackChainMap hj D.covU D.covM id D.hUle).comp
          (KChainMap.id (cechDeRhamComplex sM D.covM)) =
        D.incl2.comp D.incl1 := by
    rw [KChainMap.comp_id]
    exact D.incl2_comp_incl1.symm
  have hc := LinearMap.congr_fun
    (KComplex.fibMap_connecting
      (KChainMap.id (cechDeRhamComplex sM D.covM)) D.incl2 hsq 6) v
  let w := KComplex.fibConnecting D.incl1 6 v
  let eU := H_dR_equiv sU' hU D.covU 5
  let eZ := H_dR_equiv sZ hZ D.covZ 4
  let eS := H_dR_support_equiv hj hM hU D.covM D.covU id D.hUle 6
  have hg : D.gysin hM hU hZ 4
      (eZ (D.shift2ZEquiv 4 ((D.fibResMap_isQuasiIso.equiv 6) w))) =
      eS ((D.fibIncl2Map_isQuasiIso.equiv 6) w) :=
    purity_equiv_cancel eZ (D.shift2ZEquiv 4) (D.fibResMap_isQuasiIso.equiv 6)
      (D.fibIncl2Map_isQuasiIso.equiv 6) eS w
  have hs : D.supportConnecting hM hU 4 (eU (D.incl2.mapH 5 v)) =
      eS (KComplex.fibConnecting (pullbackChainMap hj D.covU D.covM id D.hUle) 6
        (D.incl2.mapH 5 v)) := by
    change eS (KComplex.fibConnecting
      (pullbackChainMap hj D.covU D.covM id D.hUle) 6
        (eU.symm (eU (D.incl2.mapH 5 v)))) = _
    exact congrArg (fun x ↦ eS (KComplex.fibConnecting
      (pullbackChainMap hj D.covU D.covM id D.hUle) 6 x))
      (eU.symm_apply_apply _)
  apply (D.gysin hM hU hZ 4).injective
  exact ((D.gysin hM hU hZ 4).apply_symm_apply _).trans
    (hs.trans ((congrArg eS hc.symm).trans hg.symm))

/-- On represented cocycles the fibre residue is the local residue cochain. -/
lemma residue_log_mkH
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z))
    (b : D.logComplex.obj 5) (hb : D.logComplex.d 5 b = 0) :
    D.residue hM hU hZ 4
      (H_dR_equiv sU' hU D.covU 5
        (D.incl2.mapH 5 (D.logComplex.mkH 5 b hb))) =
    H_dR_equiv sZ hZ D.covZ 4
      ((cechDeRhamComplex sZ D.covZ).mkH 4 (D.resObj 4 b)
        (resObj_four_closed D b hb)) := by
  rw [residue_log_cohomology]
  rfl

omit [CharZero K] in
lemma incl2_f_injective (n : ℕ) : Function.Injective (D.incl2.f (Int.ofNat n)) := by
  intro x y h
  funext p q hpq
  apply Subtype.ext
  exact congrFun (congrFun (congrFun h p) q) hpq

def logarithmicCorrection (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ) : D.logComplex.obj 5 :=
  D.logBicomplex.twoStep 4 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩
    ⟨w + cechDeRhamDH sU' D.covU 4 0 ξ, htop⟩

omit [CharZero K] in
lemma incl2_twoStep (c : D.logBicomplex.obj 4 1) (b : D.logBicomplex.obj 5 0) :
    D.incl2.f 5 (D.logBicomplex.twoStep 4 c b) =
      (cechDeRhamBicomplex sU' D.covU).twoStep 4 c.val b.val := by
  funext p q hpq
  have hn := hpq.down
  change p + q = 5 at hn
  cases q with
  | zero =>
    have hp : p = 5 := by omega
    subst p
    rfl
  | succ q =>
    cases q with
    | zero =>
      have hp : p = 4 := by omega
      subst p
      rfl
    | succ q => rfl

omit [CharZero K] in
lemma logarithmicCorrection_incl2 (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ) :
    D.incl2.f 5 (logarithmicCorrection D w ξ htop hover) =
      (cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w +
      (cechDeRhamBicomplex sU' D.covU).totD 4
        ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 4 + 0 = 4) ξ) := by
  exact (incl2_twoStep D
    ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩
    ⟨w + cechDeRhamDH sU' D.covU 4 0 ξ, htop⟩).trans
      (corrected_total_twoStep (cechDeRhamBicomplex sU' D.covU) w ξ).symm

omit [CharZero K] in
lemma logarithmicCorrection_closed (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ)
    (hw : (cechDeRhamComplex sU' D.covU).d 5
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w) = 0) :
    D.logComplex.d 5 (logarithmicCorrection D w ξ htop hover) = 0 :=
  closed_of_chain_preimage D.incl2 5 (incl2_f_injective D 6)
    ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w +
      (cechDeRhamBicomplex sU' D.covU).totD 4
        ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 4 + 0 = 4) ξ))
    (corrected_cocycle_closed (cechDeRhamComplex sU' D.covU) 4 _ hw
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 4 + 0 = 4) ξ)) _
    (logarithmicCorrection_incl2 D w ξ htop hover)

omit [CharZero K] in
lemma logarithmicCorrection_class (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ)
    (hw : (cechDeRhamComplex sU' D.covU).d 5
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w) = 0) :
    D.incl2.mapH 5 (D.logComplex.mkH 5 (logarithmicCorrection D w ξ htop hover)
      (logarithmicCorrection_closed D w ξ htop hover hw)) =
    (cechDeRhamComplex sU' D.covU).mkH 5
      ((cechDeRhamBicomplex sU' D.covU).totSingle (by decide : 5 + 0 = 5) w) hw :=
by
  let B := cechDeRhamBicomplex sU' D.covU
  let z := B.totSingle (by decide : 4 + 0 = 4) ξ
  let ω := B.totSingle (by decide : 5 + 0 = 5) w
  exact (mapH_eq_mkH_of_f D.incl2 5 _
    (logarithmicCorrection_closed D w ξ htop hover hw) (ω + B.totD 4 z)
    (corrected_cocycle_closed (cechDeRhamComplex sU' D.covU) 4 ω hw z)
    (logarithmicCorrection_incl2 D w ξ htop hover)).trans
      (corrected_cocycle_class (cechDeRhamComplex sU' D.covU) 4 ω hw z)

/-- Any logarithmic two-slot correction gives the required lifted residue representative. -/
theorem residue_corrected_twoStep
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0)
    (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ)
    (hw : poleClosed sU' D.covU w)
    (c : cechObj sZ D.covZ.open_ 3 1)
    (hc : c = residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩) :
    twoStepRep sZ hZ D.covZ c
      (D.residue hM hU hZ 4 (poleCechClass sU' hU D.covU w hw)) := by
  subst c
  let z := logarithmicCorrection D w ξ htop hover
  have hz := logarithmicCorrection_closed D w ξ htop hover hw
  let c := residueCech D 3 1 ⟨cechDiff sU' D.covU.open_ 4 0 ξ, hover⟩
  let b := -residueCech D 4 0 ⟨w + cechDeRhamDH sU' D.covU 4 0 ξ, htop⟩
  have heq : D.resObj 4 z = (cechDeRhamBicomplex sZ D.covZ).twoStep 3 c b :=
    resObj_twoStep D _ _
  have hclosed : (cechDeRhamBicomplex sZ D.covZ).totD 4
      ((cechDeRhamBicomplex sZ D.covZ).twoStep 3 c b) = 0 :=
    (congrArg ((cechDeRhamComplex sZ D.covZ).d 4) heq.symm).trans
      (resObj_four_closed D z hz)
  obtain ⟨hc, hcb, hb⟩ := twoStep_three_closed_components
    (cechDeRhamBicomplex sZ D.covZ) c b hclosed
  refine ⟨b, hc, hcb, hb, ?_⟩
  have hclass := logarithmicCorrection_class D w ξ htop hover hw
  have hres := (congrArg (fun v ↦ D.residue hM hU hZ 4
    (H_dR_equiv sU' hU D.covU 5 v)) hclass.symm).trans
      (residue_log_mkH D hM hU hZ z hz)
  refine hres.trans (congrArg (H_dR_equiv sZ hZ D.covZ 4) ?_)
  exact congrArg ((cechDeRhamComplex sZ D.covZ).boundariesInCycles 4).mkQ (Subtype.ext heq)

private lemma residueCech_apply_aux (c : D.logBicomplex.obj 4 1)
    (g : cechObj sZ D.covZ.open_ 3 1) (hg : g = residueCech D 3 1 c)
    (α : Fin 2 → Fin D.covM.m)
    (η : logForms (D.mapU α) (D.t α) 4) (hη : c.val α = η.val) :
    g α = localRes (D.mapU α) (D.mapZ α) (D.t α)
      (D.hLoc α) (D.hQuot α) (D.hSmooth α) 3 η := by
  exact (congrFun hg α).trans
    (congrArg (localRes (D.mapU α) (D.mapZ α) (D.t α)
      (D.hLoc α) (D.hQuot α) (D.hSmooth α) 3) (Subtype.ext hη))

private lemma frame_twoStep_aux
    (hM : Nonempty (FinAffineCover M)) (hU : Nonempty (FinAffineCover U))
    (hZ : Nonempty (FinAffineCover Z)) (w : cechObj sU' D.covU.open_ 5 0)
    (ξ : cechObj sU' D.covU.open_ 4 0) (htop : correctedLog D w ξ)
    (hover : primitiveLog D ξ) (hw : poleClosed sU' D.covU w)
    (c : cechObj sZ D.covZ.open_ 3 1) (hc : c = gammaOf D ξ hover)
    (v : H_dR sZ hZ 4)
    (hv : v = D.residue hM hU hZ 4 (poleCechClass sU' hU D.covU w hw)) :
    twoStepRep sZ hZ D.covZ c v :=
  Eq.mpr (congrArg (twoStepRep sZ hZ D.covZ c) hv)
    (residue_corrected_twoStep D hM hU hZ w ξ htop hover hw c
      (hc.trans (gammaOf_eq D ξ hover)))

end LogarithmicResidue

private lemma correctedCech_apply_aux {K : Type} [CommRing K] {U : Scheme}
    (s : U ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover U)
    (ω : deRhamSec s ⊤ 5) (ξ : ∀ k, deRhamSec s (V.open_ k) 4)
    (α : Fin 1 → Fin V.m) :
    (cechAug s V.open_ ⊤ (fun _ ↦ le_top) 5 ω +
      cechDeRhamDH s V 4 0
        (fun β ↦ deRhamSecRes s (opensInter_le V.open_ β 0) 4 (ξ (β 0)))) α =
      deRhamSecRes s (opensInter_le V.open_ α 0) 5
        (deRhamSecRes s le_top 5 ω + deRhamDiff K (Sec s (V.open_ (α 0))) 4 (ξ (α 0))) := by
  change deRhamSecRes s _ 5 ω +
    deRhamDiff K _ 4 (deRhamSecRes s _ 4 (ξ (α 0))) = _
  rw [map_add, deRhamSecRes_comp_apply]
  exact congrArg (fun η ↦ deRhamSecRes s le_top 5 ω + η)
    (deRhamMap_diff (secRes s (opensInter_le V.open_ α 0)) 4 (ξ (α 0))).symm

private lemma family_diff_eq_aux {K : Type} [Field K] {U : Scheme}
    (s : U ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → U.Opens)
    (ξ : ∀ k, deRhamSec s (V k) 4) (c : cechObj s V 4 0)
    (hc : c = familyCechZero s V 4 ξ) (α : Fin 2 → Fin m)
    (x y : deRhamSec s (opensInter V α) 4)
    (hx : deRhamSecRes s (opensInter_le V α 1) 4 (ξ (α 1)) = x)
    (hy : deRhamSecRes s (opensInter_le V α 0) 4 (ξ (α 0)) = y) :
    familyDiffEq s V c α x y :=
  Eq.mpr (congrArg (fun c ↦ familyDiffEq s V c α x y) hc)
    ((familyCechZero_diff s V 4 ξ α).trans (congrArg₂ (fun x y ↦ x - y) hx hy))

private lemma correctedCech_log_aux {K : Type} [Field K]
    {M U Z : Scheme} [M.IsSeparated] [U.IsSeparated] [Z.IsSeparated]
    {sM : M ⟶ Spec (CommRingCat.of K)} {sU' : U ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {j : U ⟶ M} {i : Z ⟶ M}
    {hj : j ≫ sM = sU'} {hi : i ≫ sM = sZ} (D : SmoothDivisorData hj hi)
    (τ : ∀ k, Sec sM (D.covM.open_ k))
    (ht : ∀ α : Fin 1 → Fin D.covM.m,
      D.t α = secRes sM (opensInter_le D.covM.open_ α 0) (τ (α 0)))
    (ω : deRhamSec sU' ⊤ 5) (ξ : ∀ k, deRhamSec sU' (D.covU.open_ k) 4)
    (w : cechObj sU' D.covU.open_ 5 0) (z : cechObj sU' D.covU.open_ 4 0)
    (hw : w = cechAug sU' D.covU.open_ ⊤ (fun _ ↦ le_top) 5 ω)
    (hz : z = familyCechZero sU' D.covU.open_ 4 ξ)
    (hlog : ∀ k, deRhamSecRes sU' le_top 5 ω +
      deRhamDiff K (Sec sU' (D.covU.open_ k)) 4 (ξ k) ∈
        logForms (secPullback hj (D.hUle k)) (τ k) 5) : correctedLog D w z := by
  subst w z
  intro α
  let hW := opensInter_le D.covM.open_ α 0
  let hT := opensInter_le D.covU.open_ α 0
  have hsq : (D.mapU α).comp (secRes sM hW) =
      (secRes sU' hT).comp (secPullback hj (D.hUle (α 0))) := by
    ext a
    change (M.presheaf.map (homOfLE hW).op ≫ j.appLE _ _ (D.interU_le α)).hom a =
      (j.appLE _ _ (D.hUle (α 0)) ≫ U.presheaf.map (homOfLE hT).op).hom a
    erw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h := deRhamMap_mem_logForms_of_unit_mul hsq 1
    ((ht α).symm.trans (one_mul _).symm) 5 (hlog (α 0))
  exact Set.mem_of_eq_of_mem (correctedCech_apply_aux sU' D.covU ω ξ α) h

attribute [local irreducible] deRhamMap deRhamAlgMap deRhamDiff
attribute [local irreducible] H_dR_equiv H_dR_of_isAffine KComplex.mkH
attribute [local irreducible] logForms

/-- The local complement has no six-forms. -/
lemma jacobianComplement_six_eq_zero (ia : QcrEtaleCharts.ChartIdx)
    (ω : deRhamModule GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 6) : ω = 0 := by
  apply deRham_eq_zero_of_localization (jacobianComplementRestriction_isLocalization ia) 6
    (fun η ↦ deRham_eq_zero_of_algEquiv (jacobianAmbientSectionsEquiv ia) 6 ?_ η) ω
  intro η
  have hs : Subsingleton (deRhamModule GenericField (jacobianAmbientRing ia) 6) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (polynomialAwayBasis
        (dehomogPoly GenericField 5 ia.val.2 (MvPolynomial.pderiv ia.val.1 genericF)))
      (Module.Basis.span_eq _) 6 (by simp)
  exact hs.elim η 0

/-- The actual pole-order-two five-form on a Jacobian complement chart. -/
def jacobianDoublePoleForm (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    deRhamModule GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 5 :=
  doublePoleForm (jacobianComplementRestriction_isLocalization ia).map_unit 4
    (jacobianPolePrimitive ia P)

lemma jacobianDoublePoleForm_closed (ia : QcrEtaleCharts.ChartIdx) (P : GenericSpatialPoly) :
    deRhamDiff GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 5
      (jacobianDoublePoleForm ia P) = 0 :=
  jacobianComplement_six_eq_zero ia _

/-- The global Euler pole representative restricts to the explicit actual double-pole form. -/
lemma affinePoleForm_eq_jacobianDoublePole (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamMap (jacobianComplementGlobalMap ia) 5 (affinePoleForm P hP) =
      jacobianDoublePoleForm ia P := by
  refine (affinePoleForm_on_jacobian ia P hP).trans ?_
  apply ((jacobianComplementRestriction_isLocalization ia).map_unit.pow 2).smul_left_cancel.mp
  have h := congrArg (deRhamMap (jacobianConeNormalize ia) 5) (poleTopForm_clear P hP)
  simp only [deRhamMap_smul, map_pow, jacobianConeNormalize_polynomial] at h
  have hscalar := congrArg (fun r ↦ r ^ 2) (jacobianComplementPolynomialMap_equation ia)
  have hleft := (congrArg (fun r ↦ r •
    deRhamMap (jacobianConeNormalize ia) 5 (Euler.poleTopForm 1 P hP).val) hscalar.symm).trans
      (h.trans (congrArg (fun ω ↦ jacobianComplementPolynomialMap ia P • ω)
        (jacobianConeNormalize_volume ia)))
  exact hleft.trans ((jacobianPolePrimitive_normalNumerator ia P).symm.trans
    (doublePoleForm_spec (jacobianComplementRestriction_isLocalization ia).map_unit 4
      (jacobianPolePrimitive ia P)).symm)

/-- The corrected actual double pole is logarithmic for the exact frozen divisor equation. -/
theorem jacobianDoublePoleForm_corrected_log (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) :
    jacobianDoublePoleForm ia P +
      deRhamDiff GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 4
        (jacobianComplementPrimitive ia P) ∈
      logForms (K := GenericField)
        (secPullback jU_comp_sP5 (le_refl (jU ⁻¹ᵁ jacobianOpen ia)))
        (jacobianSection ia) 5 :=
  pole_two_correction_mem_logForms (jacobianComplementRestriction_isLocalization ia).map_unit 4
    (jacobianPolePrimitive ia P) (jacobianComplementPrimitive ia P)
    (jacobianDoublePoleForm ia P) (jacobianComplementPrimitive_spec ia P)
    (doublePoleForm_spec (jacobianComplementRestriction_isLocalization ia).map_unit 4
      (jacobianPolePrimitive ia P)) (jacobianDoublePoleForm_closed ia P)

/-- Global five-form in the affine complement's own section ring. -/
def globalPoleForm (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamSec sU ⊤ 5 :=
  deRhamMap complementSectionsEquiv.toAlgHom 5 (affinePoleForm P hP)

lemma globalPoleForm_closed (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamDiff GenericField (Sec sU ⊤) 5 (globalPoleForm P hP) = 0 :=
  (deRhamMap_diff complementSectionsEquiv.toAlgHom 5 (affinePoleForm P hP)).symm.trans
    ((congrArg (deRhamMap complementSectionsEquiv.toAlgHom 6)
      (affinePoleForm_closed P hP)).trans (map_zero _))

/-- Local simple-pole primitives, with zero on the complement chart. -/
def primitiveFamily (P : GenericSpatialPoly) :
    ∀ i, deRhamSec sU (alphaFrameDivisorData.covU.open_ i) 4 :=
  Fin.cases 0 (fun k ↦ jacobianComplementPrimitive
    ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) P)

private lemma primitiveFamily_succ_aux (P : GenericSpatialPoly)
    (k : Fin (Fintype.card QcrEtaleCharts.ChartIdx)) :
    primitiveFamily P k.succ =
      jacobianComplementPrimitive ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) P :=
  Fin.cases_succ k

def primitiveCech (P : GenericSpatialPoly) :
    cechObj sU alphaFrameDivisorData.covU.open_ 4 0 :=
  familyCechZero sU alphaFrameDivisorData.covU.open_ 4 (primitiveFamily P)

def poleCech (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    cechObj sU alphaFrameDivisorData.covU.open_ 5 0 :=
  cechAug sU alphaFrameDivisorData.covU.open_ ⊤ (fun _ ↦ le_top) 5 (globalPoleForm P hP)

lemma globalPoleForm_jacobian (ia : QcrEtaleCharts.ChartIdx)
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    deRhamSecRes sU le_top 5 (globalPoleForm P hP) = jacobianDoublePoleForm ia P :=
  (deRhamMap_comp_apply (secRes sU le_top) complementSectionsEquiv.toAlgHom 5
    (affinePoleForm P hP)).symm.trans (affinePoleForm_eq_jacobianDoublePole ia P hP)

lemma poleCech_closed (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    poleClosed sU alphaFrameDivisorData.covU (poleCech P hP) := by
  have h := (cechDeRhamAug sU alphaFrameDivisorData.covU).comm_apply 5
    (globalPoleForm P hP)
  exact (congrArg ((cechDeRhamComplex sU alphaFrameDivisorData.covU).d 5)
    (cechDeRhamAug_single sU alphaFrameDivisorData.covU 5 (globalPoleForm P hP)).symm).trans
      (h.trans ((congrArg ((cechDeRhamAug sU alphaFrameDivisorData.covU).f 6)
        (globalPoleForm_closed P hP)).trans (map_zero _)))

/-- Affine comparison on any finite affine cover, with an explicitly transported cocycle. -/
lemma affine_class_on_cover
    {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {Y : Scheme} [Y.IsSeparated] [IsAffine Y]
    (s : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    (V : FinAffineCover Y) (e : A ≃ₐ[K] Sec s ⊤) (ω : deRhamModule K A 5)
    (hω : deRhamDiff K A 5 ω = 0)
    (hη : deRhamDiff K (Sec s ⊤) 5 (deRhamMap e.toAlgHom 5 ω) = 0)
    (w : cechObj s V.open_ 5 0)
    (hw : w = cechAug s V.open_ ⊤ (fun _ ↦ le_top) 5 (deRhamMap e.toAlgHom 5 ω))
    (eH : (deRhamComplex K A).H 5 ≃ₗ[K] H_dR s hY 5)
    (heH : eH = (QcrHypersurfaceResidue.deRhamComplexEquiv e 5).trans
      (H_dR_of_isAffine s hY 5))
    (hV : poleClosed s V w) :
    eH ((deRhamComplex K A).mkH 5 ω hω) =
    poleCechClass s hY V w hV := by
  subst w eH
  have hm := mapH_eq_mkH_of_f (QcrHypersurfaceResidue.deRhamComplexMap e.toAlgHom)
    5 ω hω (deRhamMap e.toAlgHom 5 ω) hη rfl
  have ha := H_dR_of_isAffine_on_cover s hY V 5
    ((deRhamComplex K (Sec s ⊤)).mkH 5 (deRhamMap e.toAlgHom 5 ω) hη)
  have hv := mapH_eq_mkH_of_f (cechDeRhamAug s V) 5 (deRhamMap e.toAlgHom 5 ω) hη
    ((cechDeRhamBicomplex s V).totSingle (by decide : 5 + 0 = 5)
      (cechAug s V.open_ ⊤ (fun _ ↦ le_top) 5 (deRhamMap e.toAlgHom 5 ω))) hV
    (cechDeRhamAug_single s V 5 _)
  exact (congrArg (H_dR_of_isAffine s hY 5) hm).trans
    (ha.trans (congrArg (H_dR_equiv s hY V 5) hv))

lemma alphaFrame_residue_poleCech (a : Fin 33) :
    alphaFrame_HdR a = alphaFrameDivisorData.residue hP5 hU hX 4
      (poleCechClass sU hU alphaFrameDivisorData.covU
        (poleCech (frameNumerator a) (alphaFrameNumerator_homogeneous a))
        (poleCech_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))) := by
  have hr : residueX = alphaFrameDivisorData.residue hP5 hU hX 4 := by
    unfold residueX
    rfl
  have hclass := affine_class_on_cover sU hU alphaFrameDivisorData.covU
    complementSectionsEquiv (affinePoleForm (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (affinePoleForm_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (globalPoleForm_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (poleCech (frameNumerator a) (alphaFrameNumerator_homogeneous a)) rfl
    (complementDeRhamEquiv 5) rfl
    (poleCech_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
  exact (alphaFrame_HdR_eq_affinePoleForm a).trans
    ((LinearMap.congr_fun hr _).trans
      (congrArg (alphaFrameDivisorData.residue hP5 hU hX 4) hclass))

lemma ambientChartLocalization (k : Fin jacobianAmbientCover.m) :
    IsAlgLocAway (secPullback jU_comp_sP5 (le_rfl :
      jU ⁻¹ᵁ jacobianAmbientCover.open_ k ≤ jU ⁻¹ᵁ jacobianAmbientCover.open_ k))
      (ambientChartSection k) := by
  apply secPullback_isLocalization_of_image_over jU sP5 jU_comp_sP5
    (jacobianAmbientCover.isAffine k)
  exact (jU.image_preimage_eq_opensRange_inf _).trans
    ((inf_comm _ _).trans (ambientChartSection_basicOpen k).symm)

lemma correctedFamily_log (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6)
    (k : Fin alphaFrameDivisorData.covM.m) :
    deRhamSecRes sU le_top 5 (globalPoleForm P hP) +
        deRhamDiff GenericField (Sec sU (alphaFrameDivisorData.covU.open_ k)) 4
          (primitiveFamily P k) ∈
      logForms (K := GenericField) (secPullback jU_comp_sP5 (alphaFrameDivisorData.hUle k))
        (ambientChartSection k) 5 := by
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · have hf := ambientChartLocalization ⟨0, by decide⟩
    have hu : IsUnit (ambientChartSection ⟨0, by decide⟩) := isUnit_one
    exact (eq_top_iff.mp (logForms_eq_top_of_isUnit hf hu 5)) (Submodule.mem_top)
  · let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k
    have he := globalPoleForm_jacobian ia P hP
    exact (congrArg (fun ω ↦ ω +
      deRhamDiff GenericField (Sec sU (jU ⁻¹ᵁ jacobianOpen ia)) 4
        (jacobianComplementPrimitive ia P)) he).symm ▸
      jacobianDoublePoleForm_corrected_log ia P

lemma poleCech_corrected_log (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    correctedLog alphaFrameDivisorData (poleCech P hP) (primitiveCech P) := by
  exact correctedCech_log_aux alphaFrameDivisorData ambientChartSection (fun _ ↦ rfl)
    (globalPoleForm P hP) (primitiveFamily P) _ _ rfl rfl (correctedFamily_log P hP)

lemma ambientChartSection_unit_at_zero (k : Fin jacobianAmbientCover.m)
    (hk : k = ⟨0, by decide⟩) : IsUnit (ambientChartSection k) := by
  subst k
  exact isUnit_one

lemma divisorEquation_unit_of_first_zero {q : ℕ}
    (α : Fin (q + 1) → Fin alphaFrameDivisorData.covM.m)
    (h0 : α 0 = ⟨0, by decide⟩) : IsUnit (alphaFrameDivisorData.t α) :=
  (ambientChartSection_unit_at_zero (α 0) h0).map (secRes sP5 _)

lemma divisorEquation_unit_of_second_zero
    (α : Fin 2 → Fin alphaFrameDivisorData.covM.m)
    (h1 : α 1 = ⟨0, by decide⟩) : IsUnit (alphaFrameDivisorData.t α) := by
  obtain ⟨u, hu⟩ := alphaFrameDivisorData.hFace α 0
  have hface := divisorEquation_unit_of_first_zero (α ∘ (0 : Fin 2).succAbove) h1
  have hr := hface.map (secRes sP5
    (opensInter_le_face alphaFrameDivisorData.covM.open_ α 0))
  have hprod : IsUnit (u.val *
      alphaFrameDivisorData.t α) := hu ▸ hr
  exact isUnit_of_mul_isUnit_right hprod

lemma zero_or_succ {n : ℕ} (k : Fin (n + 1)) :
    k = 0 ∨ ∃ j : Fin n, k = j.succ :=
  Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) k

lemma ambient_inter_le_jacobian {q : ℕ}
    (α : Fin (q + 1) → Fin alphaFrameDivisorData.covM.m) (r : Fin (q + 1))
    (k : Fin (Fintype.card QcrEtaleCharts.ChartIdx)) (hk : α r = k.succ) :
    alphaFrameDivisorData.covM.inter α ≤
      jacobianOpen ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k) := by
  have h := (opensInter_le jacobianAmbientCover.open_ α r).trans
    (congrArg jacobianAmbientCover.open_ hk).le
  change alphaFrameDivisorData.covM.inter α ≤ jacobianAmbientCover.open_ k.succ
  exact h

lemma divisorEquation_on_jacobian
    {q : ℕ} (α : Fin (q + 1) → Fin alphaFrameDivisorData.covM.m)
    (k : Fin (Fintype.card QcrEtaleCharts.ChartIdx)) (hk : α 0 = k.succ) :
    jacobianRestrictedPolynomialMap ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k)
      (ambient_inter_le_jacobian α 0 k hk) genericF = alphaFrameDivisorData.t α := by
  let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm k
  have ht : alphaFrameDivisorData.t α =
      secRes sP5 (opensInter_le jacobianAmbientCover.open_ α 0)
        (ambientChartSection (α 0)) := by
    unfold alphaFrameDivisorData
    rfl
  exact (congrArg (secRes sP5 (ambient_inter_le_jacobian α 0 k hk))
    (jacobianAmbientCoordinate_equation ia)).trans
      ((family_restriction_eq sP5 jacobianAmbientCover.open_ ambientChartSection
        k.succ (α 0) hk.symm _ _).trans ht.symm)

lemma primitiveCech_diff_on_jacobian
    (P : GenericSpatialPoly) (α : Fin 2 → Fin alphaFrameDivisorData.covM.m)
    (ki kj : Fin (Fintype.card QcrEtaleCharts.ChartIdx))
    (hi : α 0 = ki.succ) (hj : α 1 = kj.succ) :
    familyDiffEq sU alphaFrameDivisorData.covU.open_ (primitiveCech P) α
      (jacobianRestrictedPrimitive ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj)
        (ambient_inter_le_jacobian α 1 kj hj)
        (alphaFrameDivisorData.interU_le α) P)
      (jacobianRestrictedPrimitive ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki)
        (ambient_inter_le_jacobian α 0 ki hi)
        (alphaFrameDivisorData.interU_le α) P) := by
  refine family_diff_eq_aux sU alphaFrameDivisorData.covU.open_ (primitiveFamily P)
    (primitiveCech P) rfl α _ _ ?_ ?_
  · have h := family_form_restriction_eq sU alphaFrameDivisorData.covU.open_ 4
      (primitiveFamily P) (α 1) kj.succ hj
      (opensInter_le alphaFrameDivisorData.covU.open_ α 1)
      ((alphaFrameDivisorData.interU_le α).trans
        (jU.preimage_mono (ambient_inter_le_jacobian α 1 kj hj)))
    exact h.trans (congrArg (deRhamSecRes sU _ 4) (primitiveFamily_succ_aux P kj))
  · have h := family_form_restriction_eq sU alphaFrameDivisorData.covU.open_ 4
      (primitiveFamily P) (α 0) ki.succ hi
      (opensInter_le alphaFrameDivisorData.covU.open_ α 0)
      ((alphaFrameDivisorData.interU_le α).trans
        (jU.preimage_mono (ambient_inter_le_jacobian α 0 ki hi)))
    exact h.trans (congrArg (deRhamSecRes sU _ 4) (primitiveFamily_succ_aux P ki))

lemma primitiveCech_diff_log (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    primitiveLog alphaFrameDivisorData (primitiveCech P) := by
  intro α
  rcases zero_or_succ (α 0) with h0 | ⟨ki, hi⟩
  · exact (eq_top_iff.mp (logForms_eq_top_of_isUnit
      (alphaFrameDivisorData.hLoc α) (divisorEquation_unit_of_first_zero α h0) 4))
        (Submodule.mem_top)
  · rcases zero_or_succ (α 1) with h1 | ⟨kj, hj⟩
    · exact (eq_top_iff.mp (logForms_eq_top_of_isUnit
        (alphaFrameDivisorData.hLoc α) (divisorEquation_unit_of_second_zero α h1) 4))
          (Submodule.mem_top)
    · let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki
      let jb := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj
      have hia : alphaFrameDivisorData.covM.inter α ≤ jacobianOpen ia := by
        exact ambient_inter_le_jacobian α 0 ki hi
      have hjb : alphaFrameDivisorData.covM.inter α ≤ jacobianOpen jb := by
        exact ambient_inter_le_jacobian α 1 kj hj
      have ht := divisorEquation_on_jacobian α ki hi
      have hlog := jacobianRestrictedPrimitive_difference_log
        (alphaFrameDivisorData.covM.inter_isAffine α) ia jb hia hjb
        (alphaFrameDivisorData.interU_le α) P hP (alphaFrameDivisorData.t α) ht
        (alphaFrameDivisorData.hLoc α).map_unit
      exact Set.mem_of_eq_of_mem (primitiveCech_diff_on_jacobian P α ki kj hi hj) hlog

/-- The actual three-form overlap cochain obtained by taking logarithmic residue. -/
def geometricGamma (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    cechObj sX hypersurfaceDivisorData.covZ.open_ 3 1 :=
  gammaOf alphaFrameDivisorData (primitiveCech P) (primitiveCech_diff_log P hP)

/-- The geometric frame is represented by the computed two-slot residue cocycle. -/
theorem exists_alphaFrame_twoStep (a : Fin 33) :
    let P := frameNumerator a
    let c := geometricGamma P (alphaFrameNumerator_homogeneous a)
    ∃ b : cechObj sX hypersurfaceDivisorData.covZ.open_ 4 0,
      ∃ hc : cechDiff sX hypersurfaceDivisorData.covZ.open_ 3 1 c = 0,
      ∃ hcb : cechDeRhamDH sX hypersurfaceDivisorData.covZ 3 1 c =
        cechDiff sX hypersurfaceDivisorData.covZ.open_ 4 0 b,
      ∃ hb : cechDeRhamDH sX hypersurfaceDivisorData.covZ 4 0 b = 0,
        alphaFrame_HdR a = H_dR_equiv sX hX hypersurfaceDivisorData.covZ 4
          (cechDeRhamLiftClass sX hypersurfaceDivisorData.covZ 3 c b hc hcb hb) := by
  exact frame_twoStep_aux alphaFrameDivisorData hP5 hU hX
    (poleCech (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (primitiveCech (frameNumerator a))
    (poleCech_corrected_log (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (primitiveCech_diff_log (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (poleCech_closed (frameNumerator a) (alphaFrameNumerator_homogeneous a))
    (geometricGamma (frameNumerator a) (alphaFrameNumerator_homogeneous a)) rfl
    (alphaFrame_HdR a) (alphaFrame_residue_poleCech a)

/-- On two Jacobian charts this cochain is the negative Griffiths numerator. -/
lemma geometricGamma_on_jacobian
    (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6)
    (α : Fin 2 → Fin hypersurfaceDivisorData.covM.m)
    (ki kj : Fin (Fintype.card QcrEtaleCharts.ChartIdx))
    (hi : α 0 = ki.succ) (hj : α 1 = kj.succ) :
    geometricGamma P hP α =
      -deRhamMap (hypersurfaceDivisorData.mapZ α) 3
        (jacobianOverlapGamma (hypersurfaceDivisorData.covM.inter_isAffine α)
          ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki)
          ((Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj)
          (ambient_inter_le_jacobian α 0 ki hi) (ambient_inter_le_jacobian α 1 kj hj) P) := by
  let ia := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm ki
  let jb := (Fintype.equivFin QcrEtaleCharts.ChartIdx).symm kj
  let hia := ambient_inter_le_jacobian α 0 ki hi
  let hjb := ambient_inter_le_jacobian α 1 kj hj
  have ht := divisorEquation_on_jacobian α ki hi
  have hlog := jacobianRestrictedPrimitive_difference_log
    (alphaFrameDivisorData.covM.inter_isAffine α) ia jb hia hjb
      (alphaFrameDivisorData.interU_le α) P hP (alphaFrameDivisorData.t α) ht
      (alphaFrameDivisorData.hLoc α).map_unit
  have hξ := primitiveCech_diff_on_jacobian P α ki kj hi hj
  have he : geometricGamma P hP α =
      localRes (alphaFrameDivisorData.mapU α) (alphaFrameDivisorData.mapZ α)
        (alphaFrameDivisorData.t α) (alphaFrameDivisorData.hLoc α)
          (alphaFrameDivisorData.hQuot α) (alphaFrameDivisorData.hSmooth α) 3
            ⟨jacobianRestrictedPrimitive jb hjb (alphaFrameDivisorData.interU_le α) P -
              jacobianRestrictedPrimitive ia hia (alphaFrameDivisorData.interU_le α) P,
              hlog⟩ :=
    residueCech_apply_aux alphaFrameDivisorData
      ⟨cechDiff sU alphaFrameDivisorData.covU.open_ 4 0 (primitiveCech P),
        primitiveCech_diff_log P hP⟩ (geometricGamma P hP)
      (gammaOf_eq alphaFrameDivisorData (primitiveCech P) (primitiveCech_diff_log P hP))
      α _ hξ
  exact he.trans (jacobianRestrictedPrimitive_difference_residue
    (alphaFrameDivisorData.covM.inter_isAffine α) ia jb hia hjb
      (alphaFrameDivisorData.interU_le α) P hP (alphaFrameDivisorData.t α) ht
      (alphaFrameDivisorData.mapZ α) (alphaFrameDivisorData.hLoc α)
      (alphaFrameDivisorData.hQuot α) (alphaFrameDivisorData.hSmooth α))

end QcrAlphaFrameChart

end

end

section

/-!
# Chart comparison for the geometric Griffiths frame

The residue overlap cochain pulls back to the negative Griffiths cochain on the
incidence curve. One unit normalizes all thirty-three geometric frame classes.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham QcrSymbols QcrGriffithsBridge QcrHypersurfaceResidue
open QcrHypersurfaceBridge QcrHypersurfaceFinal

namespace QcrAlphaFrameChart

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] deRhamMap deRhamAlgMap deRhamDiff
attribute [local irreducible] QcrGysinClass.genericCurveToProjective
  QcrGysinClass.genericCurveToX QcrCurveIncidence.genericCurveChart

open QcrCurveIncidence QcrSupportDivisor QcrPfaffianFamily QcrGysinClass QcrTraceForm

lemma affine_chart_fromSpec {A : Type} [CommRing A] {Y : Scheme}
    (ι : Spec (CommRingCat.of A) ⟶ Y) (W : Y.Opens) (hW : IsAffineOpen W)
    (hle : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ι ⁻¹ᵁ W)
    (e : CommRingCat.of A ≅ Γ(Y, W))
    (he : e.inv = ι.appLE W ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom) :
    Spec.map e.hom ≫ ι = hW.fromSpec := by
  have hs : Spec.map e.inv ≫ hW.fromSpec = ι := by
    rw [he, Spec.map_comp, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec ι hW (isAffineOpen_top _) hle,
      ← Category.assoc, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  exact (congrArg (fun f ↦ Spec.map e.hom ≫ f) hs.symm).trans
    (by rw [← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.id_comp])

lemma curveChartSecEquiv_fromSpec (c : Fin 2) :
    Spec.map (CommRingCat.ofHom (curveChartSecEquiv c).toRingHom) ≫ genericCurveChart c =
      (genericCurveOpen_isAffine c).fromSpec := by
  let iso : CommRingCat.of (curveAffineRing c) ≅ Γ(genericCurveScheme, genericCurveOpen c) :=
    (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing c))).symm ≪≫
      IsOpenImmersion.ΓIsoTop (genericCurveChart c) ≪≫
      genericCurveScheme.presheaf.mapIso
        (eqToIso (rfl : genericCurveOpen c = (genericCurveChart c).opensRange)).op
  have he : CommRingCat.ofHom (curveChartSecEquiv c).toRingHom = iso.hom := rfl
  have hinv : iso.inv = (genericCurveChart c).appLE (genericCurveOpen c) ⊤
      (by rw [show genericCurveOpen c = (genericCurveChart c).opensRange from rfl,
        ← Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_image_eq]) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing c))).hom := by
    simp only [iso, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
      IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
      Scheme.Hom.map_appLE_assoc]
    change genericCurveScheme.presheaf.map (𝟙 _) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (congrArg (fun f ↦ Spec.map f ≫ genericCurveChart c) he).trans
    (affine_chart_fromSpec (genericCurveChart c) (genericCurveOpen c)
      (genericCurveOpen_isAffine c) _ iso hinv)

lemma normalizedProjectiveMap_ringHom_congr {B : Type} [CommRing B]
    (f g : GenericSpatialPoly →+* B) (hfg : f = g) (t : GenericSpatialPoly) (v : B)
    (hf : f t * v = 1) (hg : g t * v = 1) {d : ℕ}
    (ht : t ∈ ProjGrad GenericField 5 d) (hd : 0 < d) :
    normalizedProjectiveMap f t v hf ht hd = normalizedProjectiveMap g t v hg ht hd := by
  subst g
  rfl

lemma curveCoordSec_ringHom (c : Fin 2) :
    (MvPolynomial.aeval (curveCoordSec c)).toRingHom =
      (curveChartSecEquiv c).toRingHom.comp (chartMap c) := by
  apply RingHom.ext
  intro P
  exact aeval_curveCoordSec_eq c P

lemma curveCoordSec_normalized (c : Fin 2) :
    MvPolynomial.aeval (curveCoordSec c) (projectionForms (R := GenericField) c) = 1 :=
  (aeval_curveCoordSec_eq c _).trans
    ((congrArg (curveChartSecEquiv c) (chartMap_projectionForms c)).trans (map_one _))

lemma chart_composition {C : Type _} [Category C] {A B X Y : C}
    (e : A ⟶ B) (i : B ⟶ X) (p : X ⟶ Y) (f : A ⟶ X) (q : B ⟶ Y)
    (hiq : i ≫ p = q) (hef : e ≫ i = f) : e ≫ q = f ≫ p := by
  rw [← hiq, ← Category.assoc, hef]

def secFromSpec {K : Type} [CommRing K] {Y : Scheme}
    (s : Y ⟶ Spec (CommRingCat.of K)) {W : Y.Opens} (hW : IsAffineOpen W) :
    Spec (CommRingCat.of (Sec s W)) ⟶ Y := hW.fromSpec

lemma secFromSpec_range {K : Type} [CommRing K] {Y : Scheme}
    (s : Y ⟶ Spec (CommRingCat.of K)) {W : Y.Opens} (hW : IsAffineOpen W) :
    Set.range (secFromSpec s hW) = (W : Set Y) := hW.range_fromSpec

lemma secFromSpec_basicOpen {K : Type} [CommRing K] {Y : Scheme}
    (s : Y ⟶ Spec (CommRingCat.of K)) {W : Y.Opens} (hW : IsAffineOpen W) (t : Sec s W) :
    secFromSpec s hW ⁻¹ᵁ Y.basicOpen t = PrimeSpectrum.basicOpen t :=
  hW.fromSpec_preimage_basicOpen t

lemma secFromSpec_restrict {K : Type} [CommRing K] {Y : Scheme}
    (s : Y ⟶ Spec (CommRingCat.of K)) {V W : Y.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hWV : W ≤ V) :
    Spec.map (CommRingCat.ofHom (secRes s hWV).toRingHom) ≫ secFromSpec s hV =
      secFromSpec s hW := hV.map_fromSpec hW (homOfLE hWV).op

lemma secFromSpec_natural {K : Type} [CommRing K] {X Y : Scheme}
    {sX' : X ⟶ Spec (CommRingCat.of K)} {sY' : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY' = sX') {V : X.Opens} {W : Y.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hVW : V ≤ f ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (secPullback hf hVW).toRingHom) ≫ secFromSpec sY' hW =
      secFromSpec sX' hV ≫ f := IsAffineOpen.SpecMap_appLE_fromSpec f hW hV hVW

lemma normalized_projective_of_chart
    {A B : Type} [CommRing A] [CommRing B]
    (q : A →+* B) (f : GenericSpatialPoly →+* A) (g : GenericSpatialPoly →+* B)
    (hfg : g = q.comp f) (t : GenericSpatialPoly)
    (ht : t ∈ ProjGrad GenericField 5 1) (hf : f t = 1) (hg : g t = 1)
    {Y : Scheme} (j : Spec (CommRingCat.of A) ⟶ Y) (p : Y ⟶ P5_K)
    (η : Spec (CommRingCat.of B) ⟶ Y)
    (hj : j ≫ p = normalizedProjectiveMap f t 1 ((mul_one _).trans hf) ht Nat.zero_lt_one)
    (hq : Spec.map (CommRingCat.ofHom q) ≫ j = η) :
    normalizedProjectiveMap g t 1 ((mul_one _).trans hg) ht Nat.zero_lt_one = η ≫ p := by
  have hqf : (q.comp f) t = 1 :=
    (congrArg q hf).trans (map_one q)
  have hm := normalizedProjectiveMap_ringHom_congr g (q.comp f) hfg t 1
    ((mul_one _).trans hg) ((mul_one _).trans hqf) ht Nat.zero_lt_one
  have hc := normalizedProjectiveMap_comp_one f q t hf hqf ht Nat.zero_lt_one
  exact hm.trans (hc.symm.trans (chart_composition (Spec.map (CommRingCat.ofHom q))
    j p η (normalizedProjectiveMap f t 1 ((mul_one _).trans hf) ht Nat.zero_lt_one) hj hq))

lemma curveCoordSec_projective (c : Fin 2) :
    normalizedProjectiveMap (MvPolynomial.aeval (curveCoordSec c)).toRingHom
      (projectionForms (R := GenericField) c) 1
      ((mul_one _).trans (curveCoordSec_normalized c))
      (projectionForms_mem_grading c) Nat.zero_lt_one =
        secFromSpec curveToK (genericCurveOpen_isAffine c) ≫ genericCurveToProjective := by
  exact @normalized_projective_of_chart (curveAffineRing c)
    (Sec curveToK (genericCurveOpen c)) inferInstance inferInstance
    (curveChartSecEquiv c).toRingHom (chartMap c)
    (MvPolynomial.aeval (curveCoordSec c)).toRingHom (curveCoordSec_ringHom c)
    (projectionForms (R := GenericField) c) (projectionForms_mem_grading c)
    (chartMap_projectionForms c) (curveCoordSec_normalized c) genericCurveScheme
    (genericCurveChart c) genericCurveToProjective
    (secFromSpec curveToK (genericCurveOpen_isAffine c))
    (genericCurveChart_toProjective c) (curveChartSecEquiv_fromSpec c)

lemma curveJacobian_le_projective_preimage (c : Fin 2) (ia : QcrEtaleCharts.ChartIdx) :
    curveJacobianOpenPair c ia ≤ genericCurveToProjective ⁻¹ᵁ jacobianOpen ia := by
  let hC := genericCurveOpen_isAffine c
  let G : GenericSpatialPoly := MvPolynomial.X ia.val.2 *
    MvPolynomial.pderiv ia.val.1 genericF
  have hG : MvPolynomial.aeval (curveCoordSec c) G = curveChartFactorSec c ia :=
    (map_mul (MvPolynomial.aeval (curveCoordSec c)) _ _).trans
      ((congrArg (fun x ↦ x * MvPolynomial.aeval (curveCoordSec c)
        (MvPolynomial.pderiv ia.val.1 genericF)) (MvPolynomial.aeval_X _ _)).trans
        (curveChartFactorSec_eq c ia).symm)
  have hpre : secFromSpec curveToK hC ⁻¹ᵁ (genericCurveToProjective ⁻¹ᵁ jacobianOpen ia) =
      PrimeSpectrum.basicOpen (curveChartFactorSec c ia) := by
    have hp := normalizedProjectiveMap_preimage_basicOpen_one
      (MvPolynomial.aeval (curveCoordSec c)).toRingHom
      (projectionForms (R := GenericField) c) (projectionForms_mem_grading c)
      ((mul_one _).trans (curveCoordSec_normalized c)) G
      ((mem_ProjGrad_X GenericField 5 ia.val.2).mul (genericPartial_homogeneous ia.val.1))
      (by decide : 0 < 1 + 5)
    exact (Scheme.Hom.comp_preimage (secFromSpec curveToK hC) genericCurveToProjective
      (jacobianOpen ia)).symm.trans
      ((congrArg (fun f ↦ f ⁻¹ᵁ jacobianOpen ia) (curveCoordSec_projective c).symm).trans
        (hp.trans (congrArg PrimeSpectrum.basicOpen hG)))
  intro x hx
  have hr : x ∈ Set.range (secFromSpec curveToK hC) := by
    rw [secFromSpec_range curveToK hC]
    exact curveJacobianOpenPair_le c ia hx
  obtain ⟨y, rfl⟩ := hr
  have hy : y ∈ PrimeSpectrum.basicOpen (curveChartFactorSec c ia) :=
    (congrArg (fun O ↦ y ∈ O) (secFromSpec_basicOpen curveToK hC (curveChartFactorSec c ia))).mp hx
  exact (congrArg (fun O ↦ y ∈ O) hpre).mpr hy

def curveRestrictedPolynomialMap {T : genericCurveScheme.Opens}
    (c : Fin 2) (hle : T ≤ genericCurveOpen c) :
    GenericSpatialPoly →ₐ[GenericField] Sec curveToK T :=
  (secRes curveToK hle).comp (MvPolynomial.aeval (curveCoordSec c))

lemma curveRestrictedPolynomialMap_normalized {T : genericCurveScheme.Opens}
    (c : Fin 2) (hle : T ≤ genericCurveOpen c) :
    curveRestrictedPolynomialMap c hle (projectionForms (R := GenericField) c) = 1 :=
  (congrArg (secRes curveToK hle) (curveCoordSec_normalized c)).trans (map_one _)

lemma curveRestrictedPolynomialMap_projective {T : genericCurveScheme.Opens}
    (hT : IsAffineOpen T) (c : Fin 2) (hle : T ≤ genericCurveOpen c) :
    normalizedProjectiveMap (curveRestrictedPolynomialMap c hle).toRingHom
      (projectionForms (R := GenericField) c) 1
      ((mul_one _).trans (curveRestrictedPolynomialMap_normalized c hle))
      (projectionForms_mem_grading c) Nat.zero_lt_one =
      secFromSpec curveToK hT ≫ genericCurveToProjective := by
  have hc := normalizedProjectiveMap_comp_one
    (MvPolynomial.aeval (curveCoordSec c)).toRingHom (secRes curveToK hle).toRingHom
    (projectionForms (R := GenericField) c) (curveCoordSec_normalized c)
    (curveRestrictedPolynomialMap_normalized c hle) (projectionForms_mem_grading c)
    Nat.zero_lt_one
  refine hc.symm.trans ?_
  exact (congrArg (fun f ↦ Spec.map (CommRingCat.ofHom (secRes curveToK hle).toRingHom) ≫ f)
    (curveCoordSec_projective c)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun f ↦ f ≫ genericCurveToProjective)
          (secFromSpec_restrict curveToK (genericCurveOpen_isAffine c) hT hle)))

lemma curveProjective_comp_sP5 : genericCurveToProjective ≫ sP5 = curveToK :=
  (congrArg (fun f ↦ f ≫ sP5) genericCurveToX_comp_iX.symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun f ↦ genericCurveToX ≫ f) iX_comp_sP5).trans
        QcrGysinBT.curveToX_comp_sX))

open QcrCurveIncidence QcrSupportDivisor QcrPfaffianFamily QcrGysinClass QcrTraceForm

lemma normalized_coordinates_eq
    {B : Type} [CommRing B] [Algebra GenericField B]
    (f g : GenericSpatialPoly →ₐ[GenericField] B) (a : Fin 6) (u : Bˣ)
    (hfu : f (MvPolynomial.X a) = (u : B)) (hga : g (MvPolynomial.X a) = 1)
    (t : GenericSpatialPoly) (ht : t ∈ ProjGrad GenericField 5 1) (hft : f t = 1)
    (hproj : normalizedProjectiveMap g.toRingHom (MvPolynomial.X a) 1
      ((mul_one _).trans hga) (mem_ProjGrad_X GenericField 5 a) Nat.zero_lt_one =
      normalizedProjectiveMap f.toRingHom t 1 ((mul_one _).trans hft) ht Nat.zero_lt_one) :
    ∀ k, g (MvPolynomial.X k) = (↑u⁻¹ : B) * f (MvPolynomial.X k) := by
  let z := fun k ↦ f (MvPolynomial.X k)
  let e : GenericSpatialPoly →ₐ[GenericField] B := MvPolynomial.aeval
    (fun k ↦ (↑u⁻¹ : B) * z k)
  have he : e (MvPolynomial.X a) = 1 :=
    (MvPolynomial.aeval_X _ _).trans
      ((congrArg (fun x ↦ (↑u⁻¹ : B) * x) hfu).trans (Units.inv_mul u))
  have hf : f (MvPolynomial.X a) * (↑u⁻¹ : B) = 1 :=
    (congrArg (fun x ↦ x * (↑u⁻¹ : B)) hfu).trans (Units.mul_inv u)
  have hae : MvPolynomial.aeval z = f := (MvPolynomial.aeval_unique f).symm
  have hscale : ∀ n P, P ∈ ProjGrad GenericField 5 n →
      e P = (↑u⁻¹ : B) ^ n * f P := by
    intro n P hP
    exact (homogeneous_aeval_scale hP z (↑u⁻¹ : B)).trans
      (congrArg (fun x ↦ (↑u⁻¹ : B) ^ n * x) (AlgHom.congr_fun hae P))
  have hs := normalizedProjectiveMap_eq_of_rescaling f.toRingHom e.toRingHom
    (MvPolynomial.X a) (↑u⁻¹ : B) 1 hf ((mul_one _).trans he)
    (mem_ProjGrad_X GenericField 5 a) Nat.zero_lt_one (↑u⁻¹ : B) hscale
  have hd := normalizedProjectiveMap_unit_denominators f.toRingHom
    (MvPolynomial.X a) t (↑u⁻¹ : B) 1 hf ((mul_one _).trans hft)
    (mem_ProjGrad_X GenericField 5 a) ht Nat.zero_lt_one Nat.zero_lt_one
  obtain ⟨w, hw⟩ := normalizedProjectiveCoordinates_rescale g.toRingHom e.toRingHom a a hga he
    (hproj.trans (hs.trans hd).symm)
  have hw1 : (w : B) = 1 := by
    have hwa := hw a
    change e (MvPolynomial.X a) = (w : B) * g (MvPolynomial.X a) at hwa
    simpa only [he, hga, mul_one] using hwa.symm
  intro k
  have hk : g (MvPolynomial.X k) = e (MvPolynomial.X k) := by
    have h := hw k
    change e (MvPolynomial.X k) = (w : B) * g (MvPolynomial.X k) at h
    simpa only [hw1, one_mul] using h.symm
  exact hk.trans (MvPolynomial.aeval_X _ _)

lemma Griffiths_fraction_pullback
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {F : MvPolynomial (Fin 6) R}
    (r : A →ₐ[R] B) (g : (MvPolynomial (Fin 6) R) →ₐ[R] A)
    (ia jb : QcrEtaleCharts.ChartIdx) (P : (MvPolynomial (Fin 6) R)) (vi vj : A)
    (hvi : vi * g (MvPolynomial.pderiv ia.val.1 F) = 1)
    (hvj : vj * g (MvPolynomial.pderiv jb.val.1 F) = 1)
    (hui : IsUnit (g (MvPolynomial.pderiv ia.val.1 F)))
    (huj : IsUnit (g (MvPolynomial.pderiv jb.val.1 F)))
    (φ : QcrEtaleCharts.overlapRing F ia jb →ₐ[R] B)
    (hcoord : ∀ k, r (g (MvPolynomial.X k)) = φ (QcrEtaleCharts.overlapCoord F ia jb k)) :
    deRhamMap r 3 ((g P * vi * vj) • QcrHodgeFrame.evaluatedEulerTwo R
      (fun k ↦ g (MvPolynomial.X k)) ia.val.1 jb.val.1) =
    deRhamMap φ 3 (QcrHodgeFrame.gamma F P ia jb) := by
  have hpoly : r.comp g = φ.comp
      (MvPolynomial.aeval (QcrEtaleCharts.overlapCoord F ia jb)) := by
    ext k
    exact (hcoord k).trans
      (congrArg φ (MvPolynomial.aeval_X _ _)).symm
  have heval (Q : (MvPolynomial (Fin 6) R)) :
      φ (MvPolynomial.aeval (QcrEtaleCharts.overlapCoord F ia jb) Q) = r (g Q) :=
    (AlgHom.congr_fun hpoly Q).symm
  have hz : (fun k ↦ φ (QcrEtaleCharts.overlapCoord F ia jb k)) =
      (fun k ↦ r (g (MvPolynomial.X k))) := funext fun k ↦ (hcoord k).symm
  have hγ : (r (g (MvPolynomial.pderiv ia.val.1 F)) *
      r (g (MvPolynomial.pderiv jb.val.1 F))) •
      deRhamMap φ 3 (QcrHodgeFrame.gamma F P ia jb) =
      r (g P) • QcrHodgeFrame.evaluatedEulerTwo R
        (fun k ↦ r (g (MvPolynomial.X k))) ia.val.1 jb.val.1 := by
    have hl := congrArg₂ (fun x y : B ↦ x * y)
      (heval (MvPolynomial.pderiv ia.val.1 F))
      (heval (MvPolynomial.pderiv jb.val.1 F))
    have hr := congrArg₂
      (fun (x : B) (ω : deRhamModule R B 3) ↦ x • ω) (heval P)
      (congrArg (fun z ↦ QcrHodgeFrame.evaluatedEulerTwo R z ia.val.1 jb.val.1) hz)
    exact (congrArg (fun x : B ↦ x • deRhamMap φ 3 (QcrHodgeFrame.gamma F P ia jb))
      hl.symm).trans
        ((QcrHodgeFrame.gamma_pullback_denominator_clears F P ia jb φ).trans hr)
  apply QcrHodgeFrame.unit_scalar_injective
    (M := deRhamModule R B 3) ((hui.map r).mul (huj.map r))
  refine Eq.trans ?_ hγ.symm
  have hscalar : (g (MvPolynomial.pderiv ia.val.1 F) *
      g (MvPolynomial.pderiv jb.val.1 F)) * (g P * vi * vj) = g P := by
    calc
      _ = g P * (vi * g (MvPolynomial.pderiv ia.val.1 F)) *
        (vj * g (MvPolynomial.pderiv jb.val.1 F)) := by ring
      _ = g P := by rw [hvi, hvj, mul_one, mul_one]
  rw [deRhamMap_smul, QcrHodgeFrame.evaluatedEulerTwo_natural]
  change (r (g (MvPolynomial.pderiv ia.val.1 F)) *
      r (g (MvPolynomial.pderiv jb.val.1 F))) •
      (r (g P * vi * vj) • QcrHodgeFrame.evaluatedEulerTwo R
        (fun k ↦ r (g (MvPolynomial.X k))) ia.val.1 jb.val.1) = _
  rw [smul_smul, ← map_mul, ← map_mul, hscalar]

lemma jacobianPolynomialMap_pullback_projective
    {W : P5_K.Opens} {T : genericCurveScheme.Opens}
    (hW : IsAffineOpen W) (hT : IsAffineOpen T)
    (ia : QcrEtaleCharts.ChartIdx) (hia : W ≤ jacobianOpen ia)
    (hTW : T ≤ genericCurveToProjective ⁻¹ᵁ W) :
    let g := (secPullback curveProjective_comp_sP5 hTW).comp
      (jacobianRestrictedPolynomialMap ia hia)
    normalizedProjectiveMap g.toRingHom (MvPolynomial.X ia.val.2) 1
      ((mul_one _).trans ((congrArg (secPullback curveProjective_comp_sP5 hTW)
        (jacobianRestrictedPolynomialMap_normalized ia hia)).trans (map_one _)))
      (mem_ProjGrad_X GenericField 5 ia.val.2) Nat.zero_lt_one =
      secFromSpec curveToK hT ≫ genericCurveToProjective := by
  have hn := (congrArg (secPullback curveProjective_comp_sP5 hTW)
    (jacobianRestrictedPolynomialMap_normalized ia hia)).trans (map_one _)
  have hc := normalizedProjectiveMap_comp_one
    (jacobianRestrictedPolynomialMap ia hia).toRingHom
    (secPullback curveProjective_comp_sP5 hTW).toRingHom (MvPolynomial.X ia.val.2)
    (jacobianRestrictedPolynomialMap_normalized ia hia) hn
    (mem_ProjGrad_X GenericField 5 ia.val.2) Nat.zero_lt_one
  refine hc.symm.trans ?_
  have hj : normalizedProjectiveMap (jacobianRestrictedPolynomialMap ia hia).toRingHom
      (MvPolynomial.X ia.val.2) 1
      ((mul_one _).trans (jacobianRestrictedPolynomialMap_normalized ia hia))
      (mem_ProjGrad_X GenericField 5 ia.val.2) Nat.zero_lt_one = secFromSpec sP5 hW :=
    jacobianRestrictedPolynomialMap_projective hW ia hia
  exact (congrArg (fun f : Spec (CommRingCat.of (Sec sP5 W)) ⟶ P5_K ↦ Spec.map
    (CommRingCat.ofHom (secPullback curveProjective_comp_sP5 hTW).toRingHom) ≫ f) hj).trans
      (secFromSpec_natural curveProjective_comp_sP5 hT hW hTW)

/-- Send each of the sixty curve charts to its Jacobian chart on the hypersurface. -/
def curveToDivisorIndex (k : Fin curveJacobianCover.m) :
    Fin hypersurfaceDivisorData.covZ.m :=
  ((Fintype.equivFin QcrEtaleCharts.ChartIdx) (curveCoverEquiv k).2).succ

lemma curveToDivisorIndex_open (k : Fin curveJacobianCover.m) :
    hypersurfaceDivisorData.covZ.open_ (curveToDivisorIndex k) =
      QcrHypersurfaceBridge.iX ⁻¹ᵁ jacobianOpen (curveCoverEquiv k).2 := by
  change QcrHypersurfaceBridge.iX ⁻¹ᵁ jacobianAmbientOpens
    (((Fintype.equivFin QcrEtaleCharts.ChartIdx) (curveCoverEquiv k).2).succ) = _
  simp only [jacobianAmbientOpens, Fin.cases_succ, Equiv.symm_apply_apply]

lemma curveToDivisorIndex_ambient (k : Fin curveJacobianCover.m) :
    hypersurfaceDivisorData.covM.open_ (curveToDivisorIndex k) =
      jacobianOpen (curveCoverEquiv k).2 := by
  change jacobianAmbientOpens
    (((Fintype.equivFin QcrEtaleCharts.ChartIdx) (curveCoverEquiv k).2).succ) = _
  simp only [jacobianAmbientOpens, Fin.cases_succ, Equiv.symm_apply_apply]

lemma curveToDivisorIndex_le (k : Fin curveJacobianCover.m) :
    curveJacobianCover.open_ k ≤
      genericCurveToX ⁻¹ᵁ hypersurfaceDivisorData.covZ.open_ (curveToDivisorIndex k) := by
  have he : genericCurveToX ⁻¹ᵁ
      hypersurfaceDivisorData.covZ.open_ (curveToDivisorIndex k) =
      genericCurveToProjective ⁻¹ᵁ jacobianOpen (curveCoverEquiv k).2 :=
    (congrArg (fun W ↦ genericCurveToX ⁻¹ᵁ W) (curveToDivisorIndex_open k)).trans
      ((Scheme.Hom.comp_preimage genericCurveToX QcrHypersurfaceBridge.iX _).symm.trans
        (congrArg (fun f ↦ f ⁻¹ᵁ jacobianOpen (curveCoverEquiv k).2)
          genericCurveToX_comp_iX))
  exact (curveJacobian_le_projective_preimage (curveCoverEquiv k).1
    (curveCoverEquiv k).2).trans he.symm.le

lemma curveOverlap_to_ambient (α : Fin 2 → Fin curveJacobianCover.m) :
    curveJacobianCover.inter α ≤ genericCurveToProjective ⁻¹ᵁ
      hypersurfaceDivisorData.covM.inter (curveToDivisorIndex ∘ α) := by
  intro x hx
  change genericCurveToProjective x ∈ opensInter jacobianAmbientCover.open_
    (curveToDivisorIndex ∘ α)
  rw [mem_opensInter]
  intro r
  have hr := (curveJacobian_le_projective_preimage (curveCoverEquiv (α r)).1
    (curveCoverEquiv (α r)).2) ((mem_opensInter curveJacobianCover.open_ α x).mp hx r)
  exact (congrArg (fun W ↦ genericCurveToProjective x ∈ W)
    (curveToDivisorIndex_ambient (α r))).mpr hr

lemma curveOverlapJacobianBound (α : Fin 2 → Fin curveJacobianCover.m) (r : Fin 2) :
    hypersurfaceDivisorData.covM.inter (curveToDivisorIndex ∘ α) ≤
      jacobianOpen (curveCoverEquiv (α r)).2 :=
  (opensInter_le hypersurfaceDivisorData.covM.open_ (curveToDivisorIndex ∘ α) r).trans
    (curveToDivisorIndex_ambient (α r)).le

def curveOverlapPolynomialMap (α : Fin 2 → Fin curveJacobianCover.m) :
    GenericSpatialPoly →ₐ[GenericField]
      Sec sP5 (hypersurfaceDivisorData.covM.inter (curveToDivisorIndex ∘ α)) :=
  jacobianRestrictedPolynomialMap (curveCoverEquiv (α 0)).2 (curveOverlapJacobianBound α 0)

def curveOverlapAmbientPullback (α : Fin 2 → Fin curveJacobianCover.m) :
    Sec sP5 (hypersurfaceDivisorData.covM.inter (curveToDivisorIndex ∘ α)) →ₐ[GenericField]
      Sec curveToK (curveJacobianCover.inter α) :=
  secPullback curveProjective_comp_sP5 (curveOverlap_to_ambient α)

lemma curveOverlap_coordinates (α : Fin 2 → Fin curveJacobianCover.m) :
    ∀ k, curveOverlapAmbientPullback α (curveOverlapPolynomialMap α (MvPolynomial.X k)) =
      (curvePairPoint α).overlapMap Euler.genericF_homogeneous
        (QcrEtaleCharts.overlapCoord genericF (curveCoverEquiv (α 0)).2
          (curveCoverEquiv (α 1)).2 k) := by
  let T := curveJacobianCover.inter α
  let W := hypersurfaceDivisorData.covM.inter (curveToDivisorIndex ∘ α)
  let ia := (curveCoverEquiv (α 0)).2
  let c := (curveCoverEquiv (α 0)).1
  let hT := curveJacobianCover.inter_isAffine α
  let hW := hypersurfaceDivisorData.covM.inter_isAffine (curveToDivisorIndex ∘ α)
  let hle : T ≤ genericCurveOpen c :=
    (opensInter_le curveJacobianCover.open_ α 0).trans (curveJacobianOpenPair_le c ia)
  let f := curveRestrictedPolynomialMap c hle
  let g := (curveOverlapAmbientPullback α).comp (curveOverlapPolynomialMap α)
  let pt := curvePairPoint α
  have hfx (k : Fin 6) : f (MvPolynomial.X k) = pt.coord k :=
    congrArg (secRes curveToK hle) (MvPolynomial.aeval_X (curveCoordSec c) k)
  have hfu : f (MvPolynomial.X ia.val.2) = (pt.leftUnit : Sec curveToK T) :=
    (hfx ia.val.2).trans pt.left_spec
  have hga : g (MvPolynomial.X ia.val.2) = 1 :=
    (congrArg (curveOverlapAmbientPullback α)
      (jacobianRestrictedPolynomialMap_normalized ia (curveOverlapJacobianBound α 0))).trans
        (map_one _)
  have hp := (jacobianPolynomialMap_pullback_projective hW hT ia
    (curveOverlapJacobianBound α 0) (curveOverlap_to_ambient α)).trans
      (curveRestrictedPolynomialMap_projective hT c hle).symm
  have hcoords := normalized_coordinates_eq f g ia.val.2 pt.leftUnit hfu hga
    (projectionForms (R := GenericField) c) (projectionForms_mem_grading c)
    (curveRestrictedPolynomialMap_normalized c hle) hp
  intro k
  exact (hcoords k).trans
    ((congrArg (fun x ↦ (↑pt.leftUnit⁻¹ : Sec curveToK T) * x) (hfx k)).trans
      (pt.overlapMap_coord Euler.genericF_homogeneous k).symm)

lemma curveOverlap_to_X (α : Fin 2 → Fin curveJacobianCover.m) :
    curveJacobianCover.inter α ≤ genericCurveToX ⁻¹ᵁ
      hypersurfaceDivisorData.covZ.inter (curveToDivisorIndex ∘ α) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  intro r
  exact curveToDivisorIndex_le (α r)
    ((mem_opensInter curveJacobianCover.open_ α x).mp hx r)

def curveOverlapXPullback (α : Fin 2 → Fin curveJacobianCover.m) :
    Sec QcrHypersurfaceBridge.sX
      (hypersurfaceDivisorData.covZ.inter (curveToDivisorIndex ∘ α)) →ₐ[GenericField]
      Sec curveToK (curveJacobianCover.inter α) :=
  secPullback QcrGysinBT.curveToX_comp_sX (curveOverlap_to_X α)

lemma curveOverlapAmbientPullback_comp (α : Fin 2 → Fin curveJacobianCover.m) :
    (curveOverlapXPullback α).comp
      (hypersurfaceDivisorData.mapZ (curveToDivisorIndex ∘ α)) =
      curveOverlapAmbientPullback α :=
  sectionPullback_comp genericCurveToX QcrHypersurfaceBridge.iX genericCurveToProjective
    genericCurveToX_comp_iX QcrGysinBT.curveToX_comp_sX iX_comp_sP5
    curveProjective_comp_sP5 (hypersurfaceDivisorData.interZ_le (curveToDivisorIndex ∘ α))
    (curveOverlap_to_X α) (curveOverlap_to_ambient α)

lemma pulledThreeCochain_apply
    (c : cechObj QcrHypersurfaceBridge.sX hypersurfaceDivisorData.covZ.open_ 3 1)
    (α : Fin 2 → Fin curveJacobianCover.m) :
    QcrGysinBT.pulledThreeCochain QcrGysinBT.curveToX_comp_sX
      hypersurfaceDivisorData.covZ curveJacobianCover curveToDivisorIndex
        curveToDivisorIndex_le c α =
      deRhamMap (curveOverlapXPullback α) 3 (c (curveToDivisorIndex ∘ α)) := rfl

lemma geometricGamma_pullback (P : GenericSpatialPoly) (hP : P.IsHomogeneous 6) :
    QcrGysinBT.pulledThreeCochain QcrGysinBT.curveToX_comp_sX
      hypersurfaceDivisorData.covZ curveJacobianCover curveToDivisorIndex curveToDivisorIndex_le
        (geometricGamma P hP) = (-1 : GenericField) • pullbackGammaOf P := by
  funext α
  let β := curveToDivisorIndex ∘ α
  let ia := (curveCoverEquiv (α 0)).2
  let jb := (curveCoverEquiv (α 1)).2
  let ki := (Fintype.equivFin QcrEtaleCharts.ChartIdx) ia
  let kj := (Fintype.equivFin QcrEtaleCharts.ChartIdx) jb
  let hW := hypersurfaceDivisorData.covM.inter_isAffine β
  let hia := curveOverlapJacobianBound α 0
  let hjb := curveOverlapJacobianBound α 1
  let γ := jacobianOverlapGamma hW ia jb hia hjb P
  have hc : geometricGamma P hP β = -deRhamMap (hypersurfaceDivisorData.mapZ β) 3 γ := by
    have h := geometricGamma_on_jacobian P hP β ki kj rfl rfl
    simpa only [ki, kj, Equiv.symm_apply_apply] using h
  have hγ : deRhamMap (curveOverlapAmbientPullback α) 3 γ =
      deRhamMap ((curvePairPoint α).overlapMap Euler.genericF_homogeneous) 3
        (QcrHodgeFrame.gamma genericF P ia jb) :=
    Griffiths_fraction_pullback (R := GenericField) (F := genericF)
      (curveOverlapAmbientPullback α) (curveOverlapPolynomialMap α)
      ia jb P (jacobianRestrictedGradientInverse ia hia)
      (jacobianOverlapRightInverse hW ia jb hia hjb)
      (jacobianRestrictedGradientInverse_spec ia hia)
      (jacobianOverlapRightInverse_spec hW ia jb hia hjb)
      (jacobianRestrictedGradient_unit ia hia)
      (jacobianRestrictedGradient_unit_other hW ia jb hia hjb)
      ((curvePairPoint α).overlapMap Euler.genericF_homogeneous) (curveOverlap_coordinates α)
  calc
    _ = deRhamMap (curveOverlapXPullback α) 3 (geometricGamma P hP β) :=
      pulledThreeCochain_apply _ α
    _ = deRhamMap (curveOverlapXPullback α) 3
        (-deRhamMap (hypersurfaceDivisorData.mapZ β) 3 γ) :=
      congrArg (deRhamMap (curveOverlapXPullback α) 3) hc
    _ = -deRhamMap (curveOverlapAmbientPullback α) 3 γ :=
      ((deRhamMap (curveOverlapXPullback α) 3).map_neg _).trans
        (congrArg Neg.neg ((deRhamMap_comp_apply (curveOverlapXPullback α)
          (hypersurfaceDivisorData.mapZ β) 3 γ).symm.trans
            (congrArg (fun f ↦ deRhamMap f 3 γ) (curveOverlapAmbientPullback_comp α))))
    _ = -deRhamMap ((curvePairPoint α).overlapMap Euler.genericF_homogeneous) 3
        (QcrHodgeFrame.gamma genericF P ia jb) := congrArg Neg.neg hγ
    _ = _ := (neg_one_smul GenericField (pullbackGammaOf P α)).symm

/-- A single unit normalizes the pullback of all thirty-three geometric frame classes. -/
theorem exists_unit_pullback_alphaFrame_HdR :
    ∃ c₁ : GenericFieldˣ, ∀ a : Fin 33,
      H_dR_pullback QcrGysinBT.curveToX_comp_sX QcrGysinBinding.hCurve
        QcrHypersurfaceBridge.hX 4 (QcrHypersurfaceFinal.alphaFrame_HdR a) =
        (c₁ : GenericField) • QcrGysinBinding.curveFrameClass a := by
  refine ⟨-1, ?_⟩
  intro a
  obtain ⟨b, hc, hcb, hb, hrep⟩ := exists_alphaFrame_twoStep a
  have hchart := geometricGamma_pullback
    (frameNumerator a) (alphaFrameNumerator_homogeneous a)
  exact QcrGysinBT.pullback_frame_of_chart_formula hypersurfaceDivisorData.covZ
    curveToDivisorIndex curveToDivisorIndex_le a (alphaFrame_HdR a) (-1 : GenericField)
    _ b hc hcb hb hrep hchart

end QcrAlphaFrameChart

end

end
