import Proposal.QcrSeedTraceComplete

/-!
# Comparison of the integral overlap with the concrete Griffiths class

This module transports the integral hyperplane identities to the actual generic
curve charts and builds the comparison with the frozen Čech cocycle.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceSealed

open CategoryTheory AlgebraicGeometry TopologicalSpace
open QcrMonomials QcrSymbols QcrPfaffianSeed QcrPfaffianFamily QcrCurveIncidence
open QcrEtaleCharts QcrHodgeFrame QcrTraceForm QcrTraceFormInstance
open QcrSeedBindingConcrete QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

/-- The local homogeneous curve maps to either of the frozen generic affine charts. -/
def localCurveToGenericChart (c : Fin 2) : LocalCurve →+* curveAffineRing c :=
  Ideal.Quotient.lift _
    ((curveAffineQuotient c).toRingHom.comp (MvPolynomial.map seedLocalToField)) (by
      intro p hp
      apply curveAffineQuotient_curve
      rw [← localCurveIdeal_toField]
      exact Ideal.mem_map_of_mem _ hp)

theorem localCurveToGenericChart_mk (c : Fin 2) (p : MvPolynomial (Fin 6) SeedLocalRing) :
    localCurveToGenericChart c (localCurveMap p) =
      curveAffineQuotient c (MvPolynomial.map seedLocalToField p) := rfl

theorem localSextic_toField : MvPolynomial.map seedLocalToField localSextic =
    pfaffianGenericF := by
  rw [localSextic, map_family_sextic]
  simp only [localParameters_toField]
  exact generic_incidence_equation.symm

theorem localJacobian_toField (i : Fin 6) :
    MvPolynomial.map seedLocalToField (localJacobian i) = MvPolynomial.pderiv i pfaffianGenericF := by
  rw [localJacobian, ← MvPolynomial.pderiv_map, localSextic_toField]

def localHyperplaneLift (c : Fin 2) (i : Fin 6) : localCurveGrading 20 :=
  ![localHyperplaneLift0, localHyperplaneLift1] c i

def localProjectionForm (c : Fin 2) : LocalCurve := ![localEll0, localEll1] c

theorem localHyperplaneLift_identity (c : Fin 2) :
    localProjectionForm c ^ 25 =
      ∑ i, (localHyperplaneLift c i).val * localCurveMap (localJacobian i) := by
  fin_cases c
  · exact localHyperplaneLift0_identity
  · exact localHyperplaneLift1_identity

theorem localProjectionForm_toGeneric (c d : Fin 2) :
    localCurveToGenericChart c (localProjectionForm d) = curveAffineQuotient c (projectionForms d) := by
  fin_cases d
  · change localCurveToGenericChart c (localCurveMap QcrSeedTrace.ell0) = _
    rw [localCurveToGenericChart_mk]
    simp [QcrSeedTrace.ell0, projectionForms]
  · change localCurveToGenericChart c (localCurveMap QcrSeedTrace.ell1) = _
    rw [localCurveToGenericChart_mk]
    simp [QcrSeedTrace.ell1, projectionForms]

def localHyperplanePolynomial (c : Fin 2) (i : Fin 6) : MvPolynomial (Fin 6) SeedLocalRing :=
  Classical.choose (localHyperplaneLift c i).property

theorem localHyperplanePolynomial_homogeneous (c : Fin 2) (i : Fin 6) :
    (localHyperplanePolynomial c i).IsHomogeneous 20 :=
  (Classical.choose_spec (localHyperplaneLift c i).property).1

theorem localHyperplanePolynomial_mk (c : Fin 2) (i : Fin 6) :
    localCurveMap (localHyperplanePolynomial c i) = (localHyperplaneLift c i).val :=
  (Classical.choose_spec (localHyperplaneLift c i).property).2

/-- Fixed homogeneous polynomials representing the lifted hyperplane coefficients. -/
def genericHyperplanePolynomial (c : Fin 2) (i : Fin 6) : MvPolynomial (Fin 6) PfaffianField :=
  MvPolynomial.map seedLocalToField (localHyperplanePolynomial c i)

theorem genericHyperplanePolynomial_homogeneous (c : Fin 2) (i : Fin 6) :
    (genericHyperplanePolynomial c i).IsHomogeneous 20 :=
  (localHyperplanePolynomial_homogeneous c i).map seedLocalToField

theorem genericHyperplanePolynomial_quotient (c d : Fin 2) (i : Fin 6) :
    curveAffineQuotient c (genericHyperplanePolynomial d i) =
      localCurveToGenericChart c (localHyperplaneLift d i).val := by
  rw [← localHyperplanePolynomial_mk, localCurveToGenericChart_mk]
  rfl

theorem genericHyperplane_identity (c d : Fin 2) :
    curveAffineQuotient c (projectionForms d) ^ 25 =
      ∑ i, curveAffineQuotient c (genericHyperplanePolynomial d i) *
        curveAffineQuotient c (MvPolynomial.pderiv i pfaffianGenericF) := by
  have h := congrArg (localCurveToGenericChart c) (localHyperplaneLift_identity d)
  simpa only [map_pow, map_sum, map_mul, localProjectionForm_toGeneric,
    localCurveToGenericChart_mk, localJacobian_toField,
    genericHyperplanePolynomial_quotient] using h

theorem genericHyperplane_chart_identity (c : Fin 2) :
    (1 : curveAffineRing c) =
      ∑ i, curveAffineQuotient c (genericHyperplanePolynomial c i) *
        curveAffineQuotient c (MvPolynomial.pderiv i pfaffianGenericF) := by
  simpa only [curveAffineQuotient_normalization, one_pow] using genericHyperplane_identity c c

theorem aeval_rescale {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (P : MvPolynomial (Fin 6) K) {d : ℕ} (hP : P.IsHomogeneous d)
    (u : A) (z : Fin 6 → A) :
    MvPolynomial.aeval (fun i ↦ u * z i) P = u ^ d * MvPolynomial.aeval z P := by
  have hz : (u • z : Fin 6 → A) = fun i ↦ u * z i := rfl
  simpa only [hz, MvPolynomial.eval_map, MvPolynomial.aeval_def] using
    (hP.map (algebraMap K A)).eval_smul u z

/-- The cleared Griffiths identity is unchanged by a unit rescaling of projective coordinates. -/
theorem gamma_rescaled_clears {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (F P : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6)
    (ia jb : ChartIdx) (f : overlapRing F ia jb →ₐ[K] A) (z : Fin 6 → A)
    (u : Aˣ) (hz : ∀ i, f (overlapCoord F ia jb i) = (u : A) * z i) :
    (MvPolynomial.aeval z (MvPolynomial.pderiv ia.1.1 F) *
        MvPolynomial.aeval z (MvPolynomial.pderiv jb.1.1 F)) •
        deRhamMap f 3 (gamma F P ia jb) =
      MvPolynomial.aeval z P • evaluatedEulerTwo K z ia.1.1 jb.1.1 := by
  have heval (Q : MvPolynomial (Fin 6) K) {d : ℕ} (hQ : Q.IsHomogeneous d) :
      f (MvPolynomial.aeval (overlapCoord F ia jb) Q) =
        (u : A) ^ d * MvPolynomial.aeval z Q := by
    have hcomp : f.comp (MvPolynomial.aeval (overlapCoord F ia jb)) =
        MvPolynomial.aeval (fun i ↦ (u : A) * z i) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hz]
    exact (AlgHom.congr_fun hcomp Q).trans (aeval_rescale Q hQ (u : A) z)
  have heuler : evaluatedEulerTwo K (fun i ↦ f (overlapCoord F ia jb i)) ia.1.1 jb.1.1 =
      (u : A) ^ 4 • evaluatedEulerTwo K z ia.1.1 jb.1.1 := by
    simp only [hz]
    exact evaluatedEulerTwo_rescale (u : A) z ia.1.1 jb.1.1
  have h := gamma_pullback_denominator_clears F P ia jb f
  rw [heval _ hF.pderiv, heval _ hF.pderiv, heval P hP, heuler, smul_smul] at h
  have hl (a b : A) : ((u : A) ^ 5 * a) * ((u : A) ^ 5 * b) =
      (u : A) ^ 10 * (a * b) := by ring
  have hr (a : A) : ((u : A) ^ 6 * a) * (u : A) ^ 4 = (u : A) ^ 10 * a := by ring
  rw [hl, hr] at h
  apply unit_scalar_injective (u.isUnit.pow 10)
  simpa only [smul_smul] using h

private theorem secRes_comp_apply {U V W : genericCurveScheme.Opens}
    (hUV : U ≤ V) (hVW : V ≤ W) (a : Sec curveToK W) :
    secRes curveToK hUV (secRes curveToK hVW a) = secRes curveToK (hUV.trans hVW) a :=
  AlgHom.congr_fun (secRes_comp curveToK hUV hVW) a

def restrictedCurveCoord {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) : Sec curveToK W :=
  secRes curveToK h (curveCoordSec c i)

theorem restrictedCurveCoord_aeval {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (P : MvPolynomial (Fin 6) GenericField) :
    MvPolynomial.aeval (restrictedCurveCoord c h) P =
      secRes curveToK h (MvPolynomial.aeval (curveCoordSec c) P) := by
  have he : (secRes curveToK h).comp (MvPolynomial.aeval (curveCoordSec c)) =
      MvPolynomial.aeval (restrictedCurveCoord c h) := by
    ext i
    simp [restrictedCurveCoord]
  exact (AlgHom.congr_fun he P).symm

/-- The frozen Čech cochain has its expected denominator in either hyperplane chart. -/
theorem pullbackGammaOf_clears_on_chart (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) (α : Fin 2 → Fin 60) {W : genericCurveScheme.Opens}
    (hW : W ≤ opensInter curveJacobianCover.open_ α) (c : Fin 2)
    (hc : W ≤ genericCurveOpen c) :
    (MvPolynomial.aeval (restrictedCurveCoord c hc)
          (MvPolynomial.pderiv (curveCoverEquiv (α 0)).2.1.1 QcrSymbols.genericF) *
        MvPolynomial.aeval (restrictedCurveCoord c hc)
          (MvPolynomial.pderiv (curveCoverEquiv (α 1)).2.1.1 QcrSymbols.genericF)) •
        deRhamSecRes curveToK hW 3 (pullbackGammaOf P α) =
      MvPolynomial.aeval (restrictedCurveCoord c hc) P •
        evaluatedEulerTwo GenericField (restrictedCurveCoord c hc)
          (curveCoverEquiv (α 0)).2.1.1 (curveCoverEquiv (α 1)).2.1.1 := by
  let h₀ : W ≤ genericCurveOpen (curveCoverEquiv (α 0)).1 :=
    hW.trans ((opensInter_le curveJacobianCover.open_ α 0).trans
      (curveJacobianOpenPair_le _ _))
  obtain ⟨w, hw⟩ := curveCoordSec_rescale hc h₀
  let r := secRes curveToK hW
  let p := curvePairPoint α
  let f := r.comp (p.overlapMap genericF_homogeneous)
  let u : (Sec curveToK W)ˣ := Units.map r.toMonoidHom p.leftUnit⁻¹ * w
  have hz (i : Fin 6) : f (overlapCoord QcrSymbols.genericF
      (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2 i) =
      (u : Sec curveToK W) * restrictedCurveCoord c hc i := by
    change r (p.overlapMap genericF_homogeneous _) = _
    rw [p.overlapMap_coord, map_mul]
    have hh : r (p.coord i) = (w : Sec curveToK W) * restrictedCurveCoord c hc i := by
      change secRes curveToK hW (secRes curveToK _ (curveCoordSec _ i)) = _
      rw [secRes_comp_apply]
      exact hw i
    rw [hh, ← mul_assoc]
    rfl
  have h := gamma_rescaled_clears QcrSymbols.genericF P genericF_homogeneous hP
    (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2 f (restrictedCurveCoord c hc) u hz
  change _ • deRhamMap r 3 (deRhamMap (p.overlapMap genericF_homogeneous) 3 _) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp]
  exact h

private theorem isUnit_secRes_of_le_basicOpen {U V : genericCurveScheme.Opens}
    (hU : IsAffineOpen U) (f : Sec curveToK U) (hle : V ≤ genericCurveScheme.basicOpen f) :
    IsUnit (secRes curveToK (hle.trans (genericCurveScheme.basicOpen_le f)) f) := by
  let g : Γ(genericCurveScheme, U) := f
  have : IsLocalization.Away g Γ(genericCurveScheme, genericCurveScheme.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have hu : IsUnit (secRes curveToK (genericCurveScheme.basicOpen_le f) f) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(genericCurveScheme,
      genericCurveScheme.basicOpen g)) g
  have hv := hu.map (secRes curveToK hle).toRingHom
  change IsUnit (secRes curveToK hle (secRes curveToK _ f)) at hv
  simpa only [secRes_comp_apply] using hv

theorem restrictedJacobian_isUnit {W : genericCurveScheme.Opens} (k : Fin 60)
    (hW : W ≤ curveJacobianCover.open_ k) (c : Fin 2) (hc : W ≤ genericCurveOpen c) :
    IsUnit (MvPolynomial.aeval (restrictedCurveCoord c hc)
      (MvPolynomial.pderiv (curveCoverEquiv k).2.1.1 QcrSymbols.genericF)) := by
  let d := (curveCoverEquiv k).1
  let ia := (curveCoverEquiv k).2
  let hd : W ≤ genericCurveOpen d := hW.trans (curveJacobianOpenPair_le d ia)
  have hu := isUnit_secRes_of_le_basicOpen (genericCurveOpen_isAffine d)
    (curveChartFactorSec d ia) hW
  have hfac : IsUnit (restrictedCurveCoord d hd ia.1.2 *
      MvPolynomial.aeval (restrictedCurveCoord d hd) (MvPolynomial.pderiv ia.1.1
        QcrSymbols.genericF)) := by
    simpa only [curveChartFactorSec_eq, map_mul, restrictedCurveCoord_aeval,
      restrictedCurveCoord] using hu
  have hj := (IsUnit.mul_iff.mp hfac).2
  obtain ⟨u, hu⟩ := curveCoordSec_rescale hc hd
  have hz : restrictedCurveCoord d hd = fun i ↦ (u : Sec curveToK W) *
      restrictedCurveCoord c hc i := funext hu
  rw [hz, aeval_rescale _ genericF_homogeneous.pderiv] at hj
  exact (IsUnit.mul_iff.mp hj).2

def chartHyperplaneCoefficient {W : genericCurveScheme.Opens} (c d : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) : Sec curveToK W :=
  secRes curveToK h (curveChartSecEquiv c (curveAffineQuotient c (genericHyperplanePolynomial d i)))

def chartJacobian {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) : Sec curveToK W :=
  MvPolynomial.aeval (restrictedCurveCoord c h) (MvPolynomial.pderiv i QcrSymbols.genericF)

theorem chartJacobian_eq {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) (i : Fin 6) :
    chartJacobian c h i = secRes curveToK h
      (curveChartSecEquiv c (curveAffineQuotient c (MvPolynomial.pderiv i pfaffianGenericF))) := by
  rw [chartJacobian, restrictedCurveCoord_aeval, aeval_curveCoordSec_eq,
    ← MvPolynomial.pderiv_map]
  rfl

theorem chartHyperplane_identity {W : genericCurveScheme.Opens} (c : Fin 2)
    (h : W ≤ genericCurveOpen c) :
    ∑ i, chartHyperplaneCoefficient c c h i * chartJacobian c h i = 1 := by
  have he := congrArg (fun x ↦ secRes curveToK h (curveChartSecEquiv c x))
    (genericHyperplane_chart_identity c)
  simpa only [map_one, map_sum, map_mul, chartHyperplaneCoefficient, chartJacobian_eq] using he.symm

def chartCocycle (P : MvPolynomial (Fin 6) GenericField) {W : genericCurveScheme.Opens}
    (c : Fin 2) (h : W ≤ genericCurveOpen c) (i j : Fin 6) : deRhamSec curveToK W 3 :=
  MvPolynomial.aeval (restrictedCurveCoord c h) P •
    evaluatedEulerTwo GenericField (restrictedCurveCoord c h) i j

theorem chartCocycle_gradient (P : MvPolynomial (Fin 6) GenericField)
    {W : genericCurveScheme.Opens} (c : Fin 2) (h : W ≤ genericCurveOpen c) (i j k : Fin 6) :
    chartJacobian c h i • chartCocycle P c h j k -
      chartJacobian c h j • chartCocycle P c h i k +
      chartJacobian c h k • chartCocycle P c h i j = 0 := by
  have he : MvPolynomial.aeval (restrictedCurveCoord c h) QcrSymbols.genericF = 0 := by
    rw [restrictedCurveCoord_aeval, aeval_curveCoordSec_genericF, map_zero]
  have hg := hypersurface_evaluatedEulerTwo_gradient (restrictedCurveCoord c h)
    QcrSymbols.genericF genericF_homogeneous he i j k
  have hp := congrArg (MvPolynomial.aeval (restrictedCurveCoord c h) P • ·) hg
  simpa only [chartJacobian, chartCocycle, smul_add, smul_sub, smul_zero,
    smul_comm (MvPolynomial.aeval (restrictedCurveCoord c h) P)] using hp

def chartWeightedPrimitive (P : MvPolynomial (Fin 6) GenericField)
    {W : genericCurveScheme.Opens} (c : Fin 2) (h : W ≤ genericCurveOpen c) (i : Fin 6) :
    deRhamSec curveToK W 3 :=
  weightedCocyclePrimitive (chartHyperplaneCoefficient c c h) (chartCocycle P c h) i

def chartPrimitive (P : MvPolynomial (Fin 6) GenericField) {W : genericCurveScheme.Opens}
    (k : Fin 60) (hW : W ≤ curveJacobianCover.open_ k) (c : Fin 2)
    (hc : W ≤ genericCurveOpen c) : deRhamSec curveToK W 3 :=
  (↑((restrictedJacobian_isUnit k hW c hc).unit⁻¹) : Sec curveToK W) •
    chartWeightedPrimitive P c hc (curveCoverEquiv k).2.1.1

theorem chartPrimitive_clears (P : MvPolynomial (Fin 6) GenericField)
    {W : genericCurveScheme.Opens} (k : Fin 60) (hW : W ≤ curveJacobianCover.open_ k)
    (c : Fin 2) (hc : W ≤ genericCurveOpen c) :
    chartJacobian c hc (curveCoverEquiv k).2.1.1 • chartPrimitive P k hW c hc =
      chartWeightedPrimitive P c hc (curveCoverEquiv k).2.1.1 := by
  rw [chartPrimitive, smul_smul]
  exact (congrArg (· • chartWeightedPrimitive P c hc (curveCoverEquiv k).2.1.1)
    (restrictedJacobian_isUnit k hW c hc).unit.mul_inv).trans (one_smul _ _)

theorem restrictedCurveCoord_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (c : Fin 2) (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    secRes curveToK hUV (restrictedCurveCoord c hV i) =
      restrictedCurveCoord c (hUV.trans hV) i :=
  secRes_comp_apply hUV hV _

theorem chartHyperplaneCoefficient_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (c d : Fin 2) (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    secRes curveToK hUV (chartHyperplaneCoefficient c d hV i) =
      chartHyperplaneCoefficient c d (hUV.trans hV) i :=
  secRes_comp_apply hUV hV _

theorem chartJacobian_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (c : Fin 2) (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    secRes curveToK hUV (chartJacobian c hV i) =
      chartJacobian c (hUV.trans hV) i := by
  simp only [chartJacobian_eq, secRes_comp_apply]

theorem chartCocycle_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (c : Fin 2)
    (hV : V ≤ genericCurveOpen c) (i j : Fin 6) :
    deRhamSecRes curveToK hUV 3 (chartCocycle P c hV i j) =
      chartCocycle P c (hUV.trans hV) i j := by
  rw [chartCocycle, deRhamSecRes_smul, restrictedCurveCoord_aeval, secRes_comp_apply,
    ← restrictedCurveCoord_aeval]
  change _ • deRhamMap (secRes curveToK hUV) 3 _ = _
  rw [evaluatedEulerTwo_natural]
  simp only [restrictedCurveCoord_res, chartCocycle]

theorem chartWeightedPrimitive_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (c : Fin 2)
    (hV : V ≤ genericCurveOpen c) (i : Fin 6) :
    deRhamSecRes curveToK hUV 3 (chartWeightedPrimitive P c hV i) =
      chartWeightedPrimitive P c (hUV.trans hV) i := by
  simp only [chartWeightedPrimitive, weightedCocyclePrimitive, map_sum,
    deRhamSecRes_smul, chartHyperplaneCoefficient_res, chartCocycle_res]

theorem chartPrimitive_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (k : Fin 60)
    (hV : V ≤ curveJacobianCover.open_ k) (c : Fin 2) (hc : V ≤ genericCurveOpen c) :
    deRhamSecRes curveToK hUV 3 (chartPrimitive P k hV c hc) =
      chartPrimitive P k (hUV.trans hV) c (hUV.trans hc) := by
  apply unit_scalar_injective (restrictedJacobian_isUnit k (hUV.trans hV) c (hUV.trans hc))
  have he := congrArg (deRhamSecRes curveToK hUV 3) (chartPrimitive_clears P k hV c hc)
  rw [deRhamSecRes_smul, chartJacobian_res, chartWeightedPrimitive_res] at he
  exact he.trans (chartPrimitive_clears P k (hUV.trans hV) c (hUV.trans hc)).symm

private theorem difference_of_cleared_primitives {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {f g : R} (hf : IsUnit f) (hg : IsUnit g)
    {b₀ b₁ q₀ q₁ q γ : M} (hb₀ : f • b₀ = q₀) (hb₁ : g • b₁ = q₁)
    (hq : f • q₁ - g • q₀ = q) (hγ : (f * g) • γ = q) : b₁ - b₀ = γ := by
  apply unit_scalar_injective (hf.mul hg)
  change (f * g) • (b₁ - b₀) = (f * g) • γ
  rw [smul_sub, mul_smul, hb₁, mul_smul, smul_comm f g, hb₀, hq, hγ]

/-- The explicit chart primitives trivialize the frozen Griffiths cocycle. -/
theorem chartPrimitive_difference (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) (α : Fin 2 → Fin 60) {W : genericCurveScheme.Opens}
    (hW : W ≤ opensInter curveJacobianCover.open_ α) (c : Fin 2)
    (hc : W ≤ genericCurveOpen c) :
    chartPrimitive P (α 1) (hW.trans (opensInter_le _ α 1)) c hc -
        chartPrimitive P (α 0) (hW.trans (opensInter_le _ α 0)) c hc =
      deRhamSecRes curveToK hW 3 (pullbackGammaOf P α) := by
  let i := (curveCoverEquiv (α 0)).2.1.1
  let j := (curveCoverEquiv (α 1)).2.1.1
  have hw := weightedCocyclePrimitive_clears (chartJacobian c hc)
    (chartHyperplaneCoefficient c c hc) (chartCocycle P c hc)
    (chartCocycle_gradient P c hc) i j
  rw [chartHyperplane_identity, one_smul] at hw
  exact difference_of_cleared_primitives
    (restrictedJacobian_isUnit (α 0) (hW.trans (opensInter_le _ α 0)) c hc)
    (restrictedJacobian_isUnit (α 1) (hW.trans (opensInter_le _ α 1)) c hc)
    (chartPrimitive_clears P (α 0) (hW.trans (opensInter_le _ α 0)) c hc)
    (chartPrimitive_clears P (α 1) (hW.trans (opensInter_le _ α 1)) c hc)
    hw (pullbackGammaOf_clears_on_chart P hP α hW c hc)

def chartPrimitiveCochain (P : MvPolynomial (Fin 6) GenericField) (c : Fin 2) :
    cechObj curveToK (fun k : Fin 60 ↦ curveJacobianCover.open_ k ⊓ genericCurveOpen c) 3 0 :=
  fun α ↦ chartPrimitive P (α 0) ((opensInter_le _ α 0).trans inf_le_left) c
    ((opensInter_le _ α 0).trans inf_le_right)

theorem chartPrimitiveCochain_diff (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) (c : Fin 2) :
    cechDiff curveToK (fun k : Fin 60 ↦ curveJacobianCover.open_ k ⊓ genericCurveOpen c) 3 0
      (chartPrimitiveCochain P c) =
      cechRes curveToK (fun _ : Fin 60 ↦ inf_le_left) 3 1 (pullbackGammaOf P) := by
  funext α
  let V : Fin 60 → genericCurveScheme.Opens := fun k ↦
    curveJacobianCover.open_ k ⊓ genericCurveOpen c
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes curveToK
    (opensInter_le_face V α k) 3 (chartPrimitiveCochain P c (α ∘ k.succAbove))) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    neg_smul, chartPrimitiveCochain, Function.comp_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one]
  simp only [chartPrimitive_res]
  erw [chartPrimitive_res]
  simp only [Fin.succAbove_ne_zero_zero (by decide : (1 : Fin 2) ≠ 0), ← sub_eq_add_neg]
  change chartPrimitive P (α 1) _ c _ - chartPrimitive P (α 0) _ c _ = _
  exact chartPrimitive_difference P hP α (iInf_mono fun _ ↦ inf_le_left) c
    ((opensInter_le V α 0).trans inf_le_right)

def curveOverlapInverseUnit : curveOverlapRingˣ where
  val := curveOverlapInverse 0
  inv := curveOverlapLocalizationMap 0 (curveAffineOtherCoordinate 0)
  val_inv := (mul_comm (curveOverlapInverse 0) _).trans (curveOverlapInverse_mul 0)
  inv_val := curveOverlapInverse_mul 0

def overlapChangeUnit {W : genericCurveScheme.Opens} (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    (Sec curveToK W)ˣ :=
  Units.map (secRes curveToK h).toMonoidHom
    (Units.map curveOverlapSecEquiv.toMonoidHom curveOverlapInverseUnit)

theorem overlapPolynomial_rescale (P : MvPolynomial (Fin 6) PfaffianField)
    {d : ℕ} (hP : P.IsHomogeneous d) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    secRes curveToK (h.trans inf_le_right) (curveChartSecEquiv 1 (curveAffineQuotient 1 P)) =
      (overlapChangeUnit h : Sec curveToK W) ^ d *
        secRes curveToK (h.trans inf_le_left) (curveChartSecEquiv 0 (curveAffineQuotient 0 P)) := by
  have he : curveOverlapChart1Map (curveAffineQuotient 1 P) =
      (curveOverlapInverseUnit : curveOverlapRing) ^ d * curveOverlapMap0 (curveAffineQuotient 0 P) := by
    change curveOverlapTransition 0 (curveOverlapLocalizationMap 1 (curveAffineQuotient 1 P)) =
      curveOverlapInverse 0 ^ d * curveOverlapPolynomialMap 0 P
    exact (curveOverlapTransition_base 0 (curveAffineQuotient 1 P)).trans
      ((curveOverlapChartMap_quotient 0 P).trans (curveOverlapScale_homogeneous 0 P d hP))
  rw [← secRes_comp_apply h inf_le_right, ← secRes_comp_apply h inf_le_left,
    curveOverlapSecEquiv_res1, curveOverlapSecEquiv_res0, he, map_mul, map_pow, map_mul, map_pow]
  rfl

theorem chartHyperplaneCoefficient_rescale {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (c : Fin 2) (i : Fin 6) :
    chartHyperplaneCoefficient 1 c (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) ^ 20 *
        chartHyperplaneCoefficient 0 c (h.trans inf_le_left) i :=
  overlapPolynomial_rescale _ (genericHyperplanePolynomial_homogeneous c i) h

theorem overlapCoordinate_rescale {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i : Fin 6) :
    restrictedCurveCoord 1 (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) *
        restrictedCurveCoord 0 (h.trans inf_le_left) i := by
  simpa only [pow_one, restrictedCurveCoord, curveCoordSec, curveCoord] using
    overlapPolynomial_rescale (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X PfaffianField i) h

theorem chartJacobian_rescale {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i : Fin 6) :
    chartJacobian 1 (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) ^ 5 *
        chartJacobian 0 (h.trans inf_le_left) i := by
  simp only [chartJacobian, funext (overlapCoordinate_rescale h)]
  exact aeval_rescale _ genericF_homogeneous.pderiv _ _

theorem chartCocycle_rescale (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i j : Fin 6) :
    chartCocycle P 1 (h.trans inf_le_right) i j =
      (overlapChangeUnit h : Sec curveToK W) ^ 10 •
        chartCocycle P 0 (h.trans inf_le_left) i j := by
  have he : evaluatedEulerTwo GenericField
      (fun k ↦ (overlapChangeUnit h : Sec curveToK W) * restrictedCurveCoord 0 (h.trans inf_le_left) k)
      i j = (overlapChangeUnit h : Sec curveToK W) ^ 4 •
        evaluatedEulerTwo GenericField (restrictedCurveCoord 0 (h.trans inf_le_left)) i j :=
    evaluatedEulerTwo_rescale _ _ i j
  simp only [chartCocycle, funext (overlapCoordinate_rescale h), aeval_rescale P hP, he, smul_smul]
  congr 1
  ring

theorem chartWeightedPrimitive_rescale (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) (i : Fin 6) :
    chartWeightedPrimitive P 1 (h.trans inf_le_right) i =
      (overlapChangeUnit h : Sec curveToK W) ^ 30 •
        weightedCocyclePrimitive (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
          (chartCocycle P 0 (h.trans inf_le_left)) i := by
  simp only [chartWeightedPrimitive, weightedCocyclePrimitive,
    chartHyperplaneCoefficient_rescale h, chartCocycle_rescale P hP h, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

theorem chartPrimitive_other_clears (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens} (k : Fin 60)
    (hW : W ≤ curveJacobianCover.open_ k) (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    chartJacobian 0 (h.trans inf_le_left) (curveCoverEquiv k).2.1.1 •
        chartPrimitive P k hW 1 (h.trans inf_le_right) =
      (overlapChangeUnit h : Sec curveToK W) ^ 25 •
        weightedCocyclePrimitive (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
          (chartCocycle P 0 (h.trans inf_le_left)) (curveCoverEquiv k).2.1.1 := by
  have he := chartPrimitive_clears P k hW 1 (h.trans inf_le_right)
  rw [chartJacobian_rescale h, chartWeightedPrimitive_rescale P hP h] at he
  apply unit_scalar_injective ((overlapChangeUnit h).isUnit.pow 5)
  change _ ^ 5 • (_ • _) = _ ^ 5 • (_ ^ 25 • _)
  rw [← mul_smul, ← mul_smul, ← pow_add]
  exact he

theorem otherHyperplane_normalization {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    (overlapChangeUnit h : Sec curveToK W) ^ 25 *
        (∑ i, chartHyperplaneCoefficient 0 1 (h.trans inf_le_left) i *
          chartJacobian 0 (h.trans inf_le_left) i) = 1 := by
  have he := chartHyperplane_identity 1 (h.trans inf_le_right)
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [chartHyperplaneCoefficient_rescale h, chartJacobian_rescale h]
  ring

/-- The weighted hyperplane overlap on the actual generic curve. -/
def chartOverlap (P : MvPolynomial (Fin 6) GenericField) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) : deRhamSec curveToK W 3 :=
  (overlapChangeUnit h : Sec curveToK W) ^ 25 •
    weightedCocycleOverlap (chartHyperplaneCoefficient 0 0 (h.trans inf_le_left))
      (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
      (chartCocycle P 0 (h.trans inf_le_left))

theorem overlapChangeUnit_res {U V : genericCurveScheme.Opens} (hUV : U ≤ V)
    (hV : V ≤ curveOpen0 ⊓ curveOpen1) :
    secRes curveToK hUV (overlapChangeUnit hV : Sec curveToK V) =
      (overlapChangeUnit (hUV.trans hV) : Sec curveToK U) :=
  secRes_comp_apply hUV hV _

theorem chartOverlap_res (P : MvPolynomial (Fin 6) GenericField)
    {U V : genericCurveScheme.Opens} (hUV : U ≤ V) (hV : V ≤ curveOpen0 ⊓ curveOpen1) :
    deRhamSecRes curveToK hUV 3 (chartOverlap P hV) = chartOverlap P (hUV.trans hV) := by
  simp only [chartOverlap, deRhamSecRes_smul, map_pow, overlapChangeUnit_res,
    weightedCocycleOverlap, map_sum, map_mul, chartHyperplaneCoefficient_res, chartCocycle_res]

theorem chartOverlap_difference (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens} (k : Fin 60)
    (hW : W ≤ curveJacobianCover.open_ k) (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    chartOverlap P h = chartPrimitive P k hW 0 (h.trans inf_le_left) -
      chartPrimitive P k hW 1 (h.trans inf_le_right) := by
  have he := weightedCocycleOverlap_clears (chartJacobian 0 (h.trans inf_le_left))
    (chartHyperplaneCoefficient 0 0 (h.trans inf_le_left))
    (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
    (chartCocycle P 0 (h.trans inf_le_left)) (chartCocycle_gradient P 0 (h.trans inf_le_left))
    (curveCoverEquiv k).2.1.1
  rw [chartHyperplane_identity, one_smul] at he
  apply unit_scalar_injective (restrictedJacobian_isUnit k hW 0 (h.trans inf_le_left))
  change chartJacobian 0 (h.trans inf_le_left) (curveCoverEquiv k).2.1.1 • chartOverlap P h =
    chartJacobian 0 (h.trans inf_le_left) (curveCoverEquiv k).2.1.1 • (_ - _)
  rw [smul_sub, chartPrimitive_clears, chartPrimitive_other_clears P hP k hW h,
    chartOverlap, smul_comm, he, smul_sub, smul_smul, otherHyperplane_normalization, one_smul]
  rfl

/-- A two-chart lift of the actual pulled-back Griffiths cochain, with explicit overlap form. -/
def pullbackGammaOfTwoOpenLift (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) :
    TwoOpenLift curveToK curveOpen0 curveOpen1 curveJacobianCover.open_ 3 (pullbackGammaOf P) where
  b₀ := chartPrimitiveCochain P 0
  binf := chartPrimitiveCochain P 1
  θ₀inf := chartOverlap P le_rfl
  hb₀ := chartPrimitiveCochain_diff P hP 0
  hbinf := chartPrimitiveCochain_diff P hP 1
  hθ := by
    funext α
    change deRhamSecRes curveToK _ 3 (chartOverlap P le_rfl) =
      deRhamSecRes curveToK _ 3 (chartPrimitive P (α 0) _ 0 _) -
        deRhamSecRes curveToK _ 3 (chartPrimitive P (α 0) _ 1 _)
    rw [chartOverlap_res]
    erw [chartPrimitive_res, chartPrimitive_res]
    exact chartOverlap_difference P hP (α 0)
      ((opensInter_le _ α 0).trans inf_le_left)
      ((opensInter_le _ α 0).trans inf_le_right)

def pullbackGammaTwoOpenLift (a : Fin 33) :
    TwoOpenLift curveToK curveOpen0 curveOpen1 curveJacobianCover.open_ 3 (pullbackGamma a) :=
  pullbackGammaOfTwoOpenLift (orbitPoly GenericField (B6 a))
    (numeratorSector_homogeneous _ (frameNumerator_sector a))

/-- The explicit weighted overlap computes the frozen concrete trace, with its fixed sign. -/
theorem concreteTraceForm_eq_chartOverlap (a : Fin 33) :
    concreteTraceForm a =
      concreteCurveResidue.residue (chartOverlap (orbitPoly GenericField (B6 a)) le_rfl) :=
  concreteCurveResidue.mapH_mkH curveOpen0_isAffine curveOpen1_isAffine curveJacobianCover
    (pullbackGamma a) (pullbackGamma_closed a) (pullbackGammaTwoOpenLift a)

/-- The same overlap written in the chart used by the integral specialization engine. -/
theorem chartOverlap_eq_chart1 (P : MvPolynomial (Fin 6) GenericField)
    (hP : P.IsHomogeneous 6) {W : genericCurveScheme.Opens}
    (h : W ≤ curveOpen0 ⊓ curveOpen1) :
    chartOverlap P h =
      (↑(overlapChangeUnit h)⁻¹ : Sec curveToK W) ^ 25 •
        weightedCocycleOverlap (chartHyperplaneCoefficient 1 0 (h.trans inf_le_right))
          (chartHyperplaneCoefficient 1 1 (h.trans inf_le_right))
          (chartCocycle P 1 (h.trans inf_le_right)) := by
  have he : weightedCocycleOverlap (chartHyperplaneCoefficient 1 0 (h.trans inf_le_right))
      (chartHyperplaneCoefficient 1 1 (h.trans inf_le_right))
      (chartCocycle P 1 (h.trans inf_le_right)) =
      (overlapChangeUnit h : Sec curveToK W) ^ 50 •
        weightedCocycleOverlap (chartHyperplaneCoefficient 0 0 (h.trans inf_le_left))
          (chartHyperplaneCoefficient 0 1 (h.trans inf_le_left))
          (chartCocycle P 0 (h.trans inf_le_left)) := by
    simp only [weightedCocycleOverlap, chartHyperplaneCoefficient_rescale h,
      chartCocycle_rescale P hP h, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hu : (↑(overlapChangeUnit h)⁻¹ : Sec curveToK W) ^ 25 *
      (overlapChangeUnit h : Sec curveToK W) ^ 50 = (overlapChangeUnit h : Sec curveToK W) ^ 25 := by
    calc
      _ = ((↑(overlapChangeUnit h)⁻¹ : Sec curveToK W) ^ 25 *
          (overlapChangeUnit h : Sec curveToK W) ^ 25) *
          (overlapChangeUnit h : Sec curveToK W) ^ 25 := by ring
      _ = _ := by rw [← mul_pow, (overlapChangeUnit h).inv_mul, one_pow, one_mul]
  rw [he, smul_smul, hu]
  rfl

theorem concreteTraceCoeff_eq_chartOverlap (a : Fin 33) :
    concreteTraceCoeff a = pfaffianTopCoord
      (concreteCurveResidue.residue (chartOverlap (orbitPoly GenericField (B6 a)) le_rfl)) :=
  congrArg pfaffianTopCoord (concreteTraceForm_eq_chartOverlap a)

section DifferentialBaseProjection

variable (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

def differentialBaseProjection (n : ℕ) : deRhamModule R A n →ₗ[A] deRhamModule S A n :=
  exteriorPower.map n (KaehlerDifferential.map R S A A)

theorem differentialBaseProjection_iota (n : ℕ) (x : Fin n → A) :
    differentialBaseProjection R S A n
        (exteriorPower.ιMulti A n (fun j ↦ KaehlerDifferential.D R A (x j))) =
      exteriorPower.ιMulti A n (fun j ↦ KaehlerDifferential.D S A (x j)) := by
  simp only [differentialBaseProjection, exteriorPower.map_apply_ιMulti,
    Function.comp_def, KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

/-- Changing the constant ring preserves the contracted Euler form. -/
theorem differentialBaseProjection_euler (z : Fin 6 → A) (i j : Fin 6) :
    differentialBaseProjection R S A 3 (evaluatedEulerTwo R z i j) =
      evaluatedEulerTwo S z i j := by
  have hc : (KaehlerDifferential.map R S A A).comp (coordinateDifferentialMap R z) =
      coordinateDifferentialMap S z := by
    apply (Pi.basisFun A (Fin 6)).ext
    intro k
    simp only [LinearMap.comp_apply, coordinateDifferentialMap, Module.Basis.constr_basis,
      KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  rw [differentialBaseProjection, evaluatedEulerTwo, ← LinearMap.comp_apply,
    ← exteriorPower.map_comp, hc]
  rfl

end DifferentialBaseProjection

/-- The relative integral overlap keeps the same spatial Euler expression. -/
theorem integralGriffithsRatio_relative_formula (a : Fin 33) :
    integralGriffithsRatio a • integralRelativeTopForm =
      ((↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
        integralCurveMap (localCurveMap (orbitPoly SeedLocalRing (B6 a)))) •
      ∑ i : Fin 6, ∑ j : Fin 6,
        (integralCurveMap (localHyperplaneLift0 i).val *
          integralCurveMap (localHyperplaneLift1 j).val) •
        evaluatedEulerTwo SeedCoefficientRing integralSpatialCoordinate i j := by
  rw [integralGriffithsRatio_spec]
  change differentialBaseProjection ℤ SeedCoefficientRing IntegralRationalCurve 3
    (integralGriffithsOverlap a) = _
  simp only [integralGriffithsOverlap, map_smul, map_sum, differentialBaseProjection_euler]

def integralToGeneric : IntegralRationalCurve →+* GenericProjectionFiber :=
  seedRationalCurveToGenericFiber.toRingHom

theorem integralToGeneric_curveMap (a : LocalCurve) :
    integralToGeneric (integralCurveMap a) = genericChart1Map (localCurveToGenericChart 1 a) := by
  have he : integralToGeneric (integralCurveMap a) =
      localAffineToGenericFiber (Ideal.Quotient.mk _ a) := by
    change (1 : SeedRationalRing) • localAffineToGenericFiber (Ideal.Quotient.mk _ a) = _
    exact one_smul _ _
  rw [he]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change genericChart1Map (localAffineToGeneric (Ideal.Quotient.mk _ (localCurveMap p))) = _
  rw [localAffineToGeneric_mk]
  rfl

theorem integralToGeneric_hyperplane (c : Fin 2) (i : Fin 6) :
    integralToGeneric (integralCurveMap (localHyperplaneLift c i).val) =
      genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial c i)) := by
  rw [integralToGeneric_curveMap, genericHyperplanePolynomial_quotient]

theorem integralToGeneric_coordinate (i : Fin 6) :
    integralToGeneric (integralSpatialCoordinate i) = genericChart1Map (curveCoord 1 i) := by
  rw [integralSpatialCoordinate, integralToGeneric_curveMap, localCurveToGenericChart_mk,
    MvPolynomial.map_X]
  rfl

theorem integralToGeneric_projection :
    integralToGeneric (integralProjectionUnit : IntegralRationalCurve) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X) := by
  rw [integralProjectionUnit_val, ← integralCurveMap_ell0, integralToGeneric_curveMap]
  change genericChart1Map (localCurveToGenericChart 1 (localProjectionForm 0)) = _
  rw [localProjectionForm_toGeneric]
  exact genericChart1Map_coordinate

theorem integerPhi_map (R : Type*) [CommRing R] (i : Fin 40) :
    MvPolynomial.map (Int.castRingHom R) (Phi ℤ i) = Phi R i := by
  have hs (j : Fin 40) : MvPolynomial.map (Int.castRingHom R) (seedCoordinate ℤ j) =
      seedCoordinate R j := by
    simpa only [seedCoordinate, MvPolynomial.map_X] using
      (map_phiCoords (MvPolynomial.map (Int.castRingHom R))
        (MvPolynomial.X : Fin 42 → MvPolynomial (Fin 42) ℤ) j).symm
  simp only [Phi, map_orbitCoordinates, hs]

def coefficientToGeneric : SeedCoefficientRing →+* GenericField :=
  (algebraMap ParamPoly GenericField).comp (MvPolynomial.map (Int.castRingHom ℂ))

theorem seedCoefficient_localMap (p : SeedCoefficientRing) :
    algebraMap SeedCoefficientRing SeedLocalRing p =
      algebraMap SeedBase SeedLocalRing (PhiAlgHom ℤ p) := by
  change algebraMap (SpreadU ℤ) SeedLocalRing
    (algebraMap SeedBase (SpreadU ℤ) (PhiAlgHom ℤ p)) = _
  exact (IsScalarTower.algebraMap_apply SeedBase (SpreadU ℤ) SeedLocalRing _).symm

theorem seedLocalToField_coefficient (p : SeedCoefficientRing) :
    seedLocalToField (algebraMap SeedCoefficientRing SeedLocalRing p) =
      genericToPfaffian (coefficientToGeneric p) := by
  have he : seedLocalToField.comp (algebraMap SeedCoefficientRing SeedLocalRing) =
      genericToPfaffian.comp coefficientToGeneric := by
    apply MvPolynomial.ringHom_ext
    · intro z
      have hc : MvPolynomial.C z = (z : SeedCoefficientRing) := map_intCast MvPolynomial.C z
      simp only [hc, map_intCast]
    · intro i
      change seedLocalToField (algebraMap SeedCoefficientRing SeedLocalRing (MvPolynomial.X i)) =
        genericToPfaffian (algebraMap ParamPoly GenericField
          (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.X i)))
      rw [seedCoefficient_localMap, seedLocalToField_algebraMap, genericToPfaffian_algebraMap,
        MvPolynomial.map_X]
      simp only [seedBaseToField, RingHom.comp_apply, PhiAlgHom, MvPolynomial.aeval_X, integerPhi_map]
  exact RingHom.congr_fun he p

private theorem deRhamMap_ιMulti {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (p : ℕ)
    (v : Fin p → KaehlerDifferential K A) :
    deRhamMap f p (exteriorPower.ιMulti A p v) =
      exteriorPower.ιMulti B p (fun i ↦ kaehlerMap f (v i)) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A p v) =
    ExteriorAlgebra.ιMulti B p (fun i ↦ kaehlerMap f (v i))
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1

section DifferentialMapOver

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

def differentialMapOver (f : A →ₐ[R] B) (n : ℕ) :
    deRhamModule R A n →ₗ[R] deRhamModule S B n :=
  ((differentialBaseProjection R S B n).restrictScalars R).comp (deRhamMap f n)

theorem differentialMapOver_smul (f : A →ₐ[R] B) (n : ℕ) (a : A) (ω : deRhamModule R A n) :
    differentialMapOver (S := S) f n (a • ω) = f a • differentialMapOver (S := S) f n ω := by
  simp only [differentialMapOver, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    deRhamMap_smul, map_smul]

theorem differentialMapOver_euler (f : A →ₐ[R] B) (z : Fin 6 → A) (i j : Fin 6) :
    differentialMapOver (S := S) f 3 (evaluatedEulerTwo R z i j) =
      evaluatedEulerTwo S (fun k ↦ f (z k)) i j := by
  simp only [differentialMapOver, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    evaluatedEulerTwo_natural, differentialBaseProjection_euler]

theorem differentialMapOver_iota (f : A →ₐ[R] B) (n : ℕ) (x : Fin n → A) :
    differentialMapOver (S := S) f n
        (exteriorPower.ιMulti A n (fun j ↦ KaehlerDifferential.D R A (x j))) =
      exteriorPower.ιMulti B n (fun j ↦ KaehlerDifferential.D S B (f (x j))) := by
  simp only [differentialMapOver, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    deRhamMap_ιMulti, kaehlerMap_D, differentialBaseProjection_iota]

end DifferentialMapOver

instance coefficientGenericAlgebra : Algebra SeedCoefficientRing GenericField :=
  coefficientToGeneric.toAlgebra

instance genericFunctionFieldAlgebra : Algebra GenericField GenericFunctionField :=
  inferInstanceAs (Algebra GenericField (RatFunc PfaffianField))

instance genericFiberFieldAlgebra : Algebra GenericField GenericProjectionFiber :=
  ((algebraMap GenericFunctionField GenericProjectionFiber).comp
    (algebraMap GenericField GenericFunctionField)).toAlgebra

instance genericFiberFieldTower : IsScalarTower GenericField GenericFunctionField GenericProjectionFiber :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance coefficientGenericFiberAlgebra : Algebra SeedCoefficientRing GenericProjectionFiber :=
  ((algebraMap GenericField GenericProjectionFiber).comp coefficientToGeneric).toAlgebra

instance coefficientGenericFiberTower :
    IsScalarTower SeedCoefficientRing GenericField GenericProjectionFiber :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem integralToGeneric_local (c : SeedLocalRing) :
    integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve c) =
      algebraMap GenericFunctionField GenericProjectionFiber
        (algebraMap (Polynomial PfaffianField) GenericFunctionField (Polynomial.C (seedLocalToField c))) := by
  have he : integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve c) =
      algebraMap SeedRationalRing GenericProjectionFiber (algebraMap SeedLocalRing SeedRationalRing c) :=
    seedRationalCurveToGenericFiber.commutes (algebraMap SeedLocalRing SeedRationalRing c)
  rw [he]
  change algebraMap GenericFunctionField GenericProjectionFiber
    (seedRationalToGeneric (algebraMap (Polynomial SeedLocalRing) SeedRationalRing (Polynomial.C c))) = _
  rw [seedRationalToGeneric_algebraMap]
  change algebraMap GenericFunctionField GenericProjectionFiber
    (algebraMap (Polynomial PfaffianField) GenericFunctionField
      (Polynomial.map seedLocalToField (Polynomial.C c))) = _
  rw [Polynomial.map_C]

def integralToGenericCoefficientHom : IntegralRationalCurve →ₐ[SeedCoefficientRing] GenericProjectionFiber where
  __ := integralToGeneric
  commutes' p := by
    change integralToGeneric (algebraMap SeedCoefficientRing IntegralRationalCurve p) = _
    rw [IsScalarTower.algebraMap_apply SeedCoefficientRing SeedLocalRing IntegralRationalCurve,
      integralToGeneric_local, seedLocalToField_coefficient]
    rfl

def genericFreeCoordinate : Fin 3 → GenericFunctionField :=
  ![algebraMap (Polynomial PfaffianField) GenericFunctionField (Polynomial.C (genericParameters 40)),
    algebraMap (Polynomial PfaffianField) GenericFunctionField (Polynomial.C (genericParameters 41)),
    algebraMap (Polynomial PfaffianField) GenericFunctionField Polynomial.X]

theorem integralToGeneric_freeCoordinate (i : Fin 3) :
    integralToGeneric (integralFreeCoordinate i) =
      algebraMap GenericFunctionField GenericProjectionFiber (genericFreeCoordinate i) := by
  fin_cases i
  · change integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve (localParameters 40)) = _
    rw [integralToGeneric_local, localParameters_toField]
    rfl
  · change integralToGeneric (algebraMap SeedLocalRing IntegralRationalCurve (localParameters 41)) = _
    rw [integralToGeneric_local, localParameters_toField]
    rfl
  · change integralToGeneric (algebraMap (Polynomial SeedLocalRing) IntegralRationalCurve Polynomial.X) = _
    rw [← integralProjectionUnit_val]
    exact integralToGeneric_projection

def genericFiberTopForm : deRhamModule GenericField GenericProjectionFiber 3 :=
  deRhamMap (IsScalarTower.toAlgHom GenericField GenericFunctionField GenericProjectionFiber) 3
    (show deRhamModule GenericField GenericFunctionField 3 from ratFuncTopForm)

theorem genericFiberTopForm_eq_iota :
    genericFiberTopForm = exteriorPower.ιMulti GenericProjectionFiber 3
      (fun i ↦ KaehlerDifferential.D GenericField GenericProjectionFiber
        (algebraMap GenericFunctionField GenericProjectionFiber (genericFreeCoordinate i))) := by
  have he : (show deRhamModule GenericField GenericFunctionField 3 from ratFuncTopForm) =
      exteriorPower.ιMulti GenericFunctionField 3
        (fun i ↦ KaehlerDifferential.D GenericField GenericFunctionField (genericFreeCoordinate i)) := by
    rw [ratFuncTopForm_eq_iota]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [genericFiberTopForm, he, deRhamMap_ιMulti]
  simp only [kaehlerMap_D]
  rfl

theorem integralRelativeTopForm_toGeneric :
    differentialMapOver (S := GenericField) integralToGenericCoefficientHom 3 integralRelativeTopForm =
      genericFiberTopForm := by
  rw [integralRelativeTopForm_eq_iota]
  change differentialMapOver (S := GenericField) integralToGenericCoefficientHom 3
    (exteriorPower.ιMulti IntegralRationalCurve 3
      (fun j ↦ KaehlerDifferential.D SeedCoefficientRing IntegralRationalCurve (integralFreeCoordinate j))) = _
  rw [differentialMapOver_iota, genericFiberTopForm_eq_iota]
  congr 1
  funext i
  exact congrArg (KaehlerDifferential.D GenericField GenericProjectionFiber)
    (integralToGeneric_freeCoordinate i)

/-- The integral coordinate specializes to the actual generic differential coordinate. -/
theorem integralGriffithsRatio_generic_formula (a : Fin 33) :
    integralToGeneric (integralGriffithsRatio a) • genericFiberTopForm =
      (integralToGeneric (↑(integralProjectionUnit⁻¹) : IntegralRationalCurve) ^ 25 *
        integralToGeneric (integralCurveMap (localCurveMap (orbitPoly SeedLocalRing (B6 a))))) •
      ∑ i : Fin 6, ∑ j : Fin 6,
        (genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial 0 i)) *
          genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial 1 j))) •
        evaluatedEulerTwo GenericField (fun k ↦ genericChart1Map (curveCoord 1 k)) i j := by
  have he := congrArg (differentialMapOver (S := GenericField) integralToGenericCoefficientHom 3)
    (integralGriffithsRatio_relative_formula a)
  simp only [differentialMapOver_smul, integralRelativeTopForm_toGeneric, map_mul, map_pow, map_sum,
    differentialMapOver_euler] at he
  change integralToGeneric _ • genericFiberTopForm =
    (integralToGeneric _ ^ 25 * integralToGeneric _) •
      ∑ i, ∑ j, (integralToGeneric (integralCurveMap (localHyperplaneLift 0 i).val) *
        integralToGeneric (integralCurveMap (localHyperplaneLift 1 j).val)) •
        evaluatedEulerTwo GenericField (fun k ↦ integralToGeneric (integralSpatialCoordinate k)) i j at he
  simpa only [integralToGeneric_hyperplane, integralToGeneric_coordinate] using he

attribute [local instance] curveOverlapAlgK

def genericOverlapHom : curveOverlapRing →ₐ[GenericField] GenericProjectionFiber where
  toRingHom := genericOverlap0Map
  commutes' k := genericChart0Map_constant (genericToPfaffian k)

def genericOverlapSecHom : Sec curveToK (curveOpen0 ⊓ curveOpen1) →ₐ[GenericField]
    GenericProjectionFiber :=
  genericOverlapHom.comp curveOverlapSecEquiv.symm.toAlgHom

theorem genericOverlapSecHom_chart1 (a : curveAffineRing1) :
    genericOverlapSecHom (secRes curveToK inf_le_right (curveChartSecEquiv 1 a)) =
      genericChart1Map a := by
  change genericOverlap0Map (curveOverlapSecEquiv.symm (secRes curveToK inf_le_right
    (curveChartSecEquiv 1 a))) = _
  rw [curveOverlapSecEquiv_res1, AlgEquiv.symm_apply_apply]
  change genericOverlap1Map (curveOverlapEquiv (curveOverlapEquiv.symm (curveOverlapMap1 a))) = _
  rw [AlgEquiv.apply_symm_apply, genericOverlap1Map_base]

theorem genericOverlapSecHom_coordinate (i : Fin 6) :
    genericOverlapSecHom (restrictedCurveCoord 1
      (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1) i) =
      genericChart1Map (curveCoord 1 i) :=
  genericOverlapSecHom_chart1 _

theorem genericOverlapSecHom_hyperplane (c : Fin 2) (i : Fin 6) :
    genericOverlapSecHom (chartHyperplaneCoefficient 1 c
      (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1) i) =
      genericChart1Map (curveAffineQuotient 1 (genericHyperplanePolynomial c i)) :=
  genericOverlapSecHom_chart1 _

theorem genericOverlapSecHom_projection :
    genericOverlapSecHom (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) =
      integralToGeneric (integralProjectionUnit : IntegralRationalCurve) := by
  have hu : secRes curveToK inf_le_right (curveChartSecEquiv 1 curveAffineCoordinate1) =
      (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _) :
        Sec curveToK (curveOpen0 ⊓ curveOpen1)) := by
    rw [curveOverlapSecEquiv_res1]
    change curveOverlapSecEquiv (curveOverlapChart1Map curveAffineCoordinate1) =
      secRes curveToK le_rfl (curveOverlapSecEquiv (curveOverlapInverse 0))
    rw [secRes_id]
    apply congrArg curveOverlapSecEquiv
    exact (curveOverlapTransition_base 0 curveAffineCoordinate1).trans
      (curveOverlapChartMap_coordinate 0)
  rw [← hu, genericOverlapSecHom_chart1, integralToGeneric_projection]
  exact genericChart1Map_coordinate

theorem genericOverlapSecHom_projection_inv :
    genericOverlapSecHom (↑(overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _))⁻¹ :
      Sec curveToK (curveOpen0 ⊓ curveOpen1)) =
      integralToGeneric (↑integralProjectionUnit⁻¹ : IntegralRationalCurve) := by
  have he : Units.map genericOverlapSecHom.toMonoidHom
      (overlapChangeUnit (le_rfl : curveOpen0 ⊓ curveOpen1 ≤ _)) =
      Units.map integralToGeneric.toMonoidHom integralProjectionUnit :=
    Units.ext genericOverlapSecHom_projection
  exact congrArg (fun u : GenericProjectionFiberˣ ↦ (u⁻¹ : GenericProjectionFiberˣ).val) he

theorem integralToGeneric_numerator (a : Fin 33) :
    integralToGeneric (integralCurveMap (localCurveMap (orbitPoly SeedLocalRing (B6 a)))) =
      genericChart1Map (curveAffineQuotient 1 (orbitPoly PfaffianField (B6 a))) := by
  rw [integralToGeneric_curveMap, localCurveToGenericChart_mk, orbitPoly_map]

theorem genericOverlapSecHom_cocycle (a : Fin 33) (i j : Fin 6) :
    deRhamMap genericOverlapSecHom 3 (chartCocycle (orbitPoly GenericField (B6 a)) 1
      (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1) i j) =
      genericChart1Map (curveAffineQuotient 1 (orbitPoly PfaffianField (B6 a))) •
        evaluatedEulerTwo GenericField (fun k ↦ genericChart1Map (curveCoord 1 k)) i j := by
  rw [chartCocycle, deRhamMap_smul, restrictedCurveCoord_aeval, aeval_curveCoordSec_eq,
    genericOverlapSecHom_chart1, orbitPoly_map, evaluatedEulerTwo_natural]
  simp only [genericOverlapSecHom_coordinate]

/-- The explicit two-open lift has precisely the integral Griffiths ratio on the generic fiber. -/
theorem pullbackGammaTwoOpenLift_generic (a : Fin 33) :
    deRhamMap genericOverlapSecHom 3 (pullbackGammaTwoOpenLift a).θ₀inf =
      integralToGeneric (integralGriffithsRatio a) • genericFiberTopForm := by
  change deRhamMap genericOverlapSecHom 3 (chartOverlap (orbitPoly GenericField (B6 a)) le_rfl) = _
  rw [chartOverlap_eq_chart1 _ (numeratorSector_homogeneous _ (frameNumerator_sector a)),
    deRhamMap_smul, map_pow, genericOverlapSecHom_projection_inv, integralGriffithsRatio_generic_formula,
    integralToGeneric_numerator]
  simp only [weightedCocycleOverlap, map_sum, deRhamMap_smul, map_mul,
    genericOverlapSecHom_hyperplane, genericOverlapSecHom_cocycle, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

end QcrSeedTraceSealed
