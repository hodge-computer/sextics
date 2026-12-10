import Proposal.QcrCartierSealed

/-!
# Reduced Jacobian pullbacks and their curve traces

The ambient Jacobian charts give a sixty-open affine cover of the actual curve.
Griffiths cocycles and their closed Cartier lifts pull back to this cover, with
the same coherent cohomology class. Their two-open representatives define the
geometric trace forms below.

The uniform comparison with `ConcreteSpreadModel` and the Cartier-residue
commutation needed for `HasCartierReductions` remain to be established.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierTheorem

open QcrCartierSealed QcrCartierFinal QcrCartierCurveModP QcrCartierNonexact
open QcrTraceForm QcrTraceFormInstance QcrCurveIncidence QcrPfaffianFamily QcrPfaffianSeed
open QcrEtaleCharts QcrCartierLift QcrMonomials
open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped BigOperators TensorProduct

section JacobianCover

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L) (F : MvPolynomial (Fin 6) K)

def curveChartFactor (i : Fin 2) (ia : ChartIdx) : Family.AffineRing t i :=
  Family.quotient t i (X ia.1.2 * pderiv ia.1.1 (MvPolynomial.map (algebraMap K L) F))

def curveChartFactorSec (i : Fin 2) (ia : ChartIdx) :
    Sec (curveStructure (K := K) t) (Family.chartOpen t i) :=
  chartSecEquiv (K := K) t i (curveChartFactor t F i ia)

theorem curveChartFactor_span (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t) (i : Fin 2) :
    Ideal.span (Set.range (curveChartFactor t F i)) = ⊤ := by
  by_contra hproper
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hproper
  let P : Ideal (MvPolynomial (Fin 6) L) := Ideal.comap (Family.quotient t i) m
  have : m.IsMaximal := hm
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hFP : MvPolynomial.map (algebraMap K L) F ∈ P := by
    change Family.quotient t i (MvPolynomial.map (algebraMap K L) F) ∈ m
    rw [Family.quotient_curve t i _ hcurve]
    exact m.zero_mem
  have hproj : ∃ k : Fin 6, X k ∉ P := by
    by_contra hall
    push Not at hall
    have hform : projectionForms i ∈ P := by
      fin_cases i <;> exact P.add_mem (P.add_mem (hall _) (hall _)) (hall _)
    have h1 : (1 : Family.AffineRing t i) ∈ m := by
      simpa only [P, Ideal.mem_comap, Family.quotient_normalization] using hform
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨ia, hia⟩ := exists_chart_of_prime _ (hF.map _) (smoothWitness_map _ hs) P hFP hproj
  exact hia (hle (Ideal.subset_span (Set.mem_range_self ia)))

theorem curveChartFactorSec_span (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t) (i : Fin 2) :
    Ideal.span (Set.range (curveChartFactorSec t F i)) = ⊤ := by
  have h := congrArg (Ideal.map (chartSecEquiv (K := K) t i).toRingHom)
    (curveChartFactor_span t F hF hs hcurve i)
  rw [Ideal.map_span, ← Set.range_comp, Ideal.map_top] at h
  exact h

def curveJacobianOpen (i : Fin 2) (ia : ChartIdx) : (Family.curveScheme t).Opens :=
  (Family.curveScheme t).basicOpen (curveChartFactorSec t F i ia)

theorem curveJacobianOpen_le (i : Fin 2) (ia : ChartIdx) :
    curveJacobianOpen t F i ia ≤ Family.chartOpen t i :=
  (Family.curveScheme t).basicOpen_le _

theorem curveJacobianOpen_isAffine (i : Fin 2) (ia : ChartIdx) :
    IsAffineOpen (curveJacobianOpen t F i ia) :=
  (Family.chartOpen_isAffine t i).basicOpen _

theorem curveJacobianOpen_cover_chart (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t) (i : Fin 2) :
    ⨆ ia : ChartIdx, curveJacobianOpen t F i ia = Family.chartOpen t i := by
  exact (iSup_range (f := curveChartFactorSec t F i)
    (g := fun f ↦ (Family.curveScheme t).basicOpen f)).symm.trans
    (iSup_basicOpen_of_span_eq_top (Family.chartOpen t i)
      (Set.range (curveChartFactorSec t F i)) (curveChartFactorSec_span t F hF hs hcurve i))

def curveJacobianCover (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t) :
    FinAffineCover (Family.curveScheme t) where
  m := 60
  open_ j := curveJacobianOpen t F (curveCoverEquiv j).1 (curveCoverEquiv j).2
  isAffine j := curveJacobianOpen_isAffine t F _ _
  covers := by
    apply le_antisymm le_top
    rw [← Family.chartOpen_cover t]
    refine iSup_le fun i ↦ ?_
    rw [← curveJacobianOpen_cover_chart t F hF hs hcurve i]
    exact iSup_le fun ia ↦ le_iSup_of_le (curveCoverEquiv.symm (i, ia)) (by simp)

end JacobianCover

section ReducedAmbient

variable (p : ℕ) [Fact p.Prime]

def genericFModP : MvPolynomial (Fin 6) (GenericFieldModP p) :=
  MvPolynomial.map (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p))
    (universalF (ZMod p))

theorem genericFModP_homogeneous : (genericFModP p).IsHomogeneous 6 :=
  (universalF_homogeneous (ZMod p)).map _

theorem genericFModP_smooth (h6 : (6 : ZMod p) ≠ 0) : SmoothWitness (genericFModP p) := by
  apply smoothWitness_of_isUnit_smoothFactor _ (genericFModP_homogeneous p)
  apply IsUnit.mk0
  rw [genericFModP, smoothFactor_map]
  intro hz
  have hpoly := IsFractionRing.injective (MvPolynomial (Fin 40) (ZMod p))
    (GenericFieldModP p) (hz.trans (map_zero _).symm)
  have hev := congrArg (MvPolynomial.eval (fermatPoint (ZMod p))) hpoly
  rw [map_zero, ← smoothFactor_map, map_universalF_fermat, smoothFactor_fermat] at hev
  exact pow_ne_zero _ h6 hev

variable [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

theorem genericFModP_map :
    MvPolynomial.map (algebraMap (GenericFieldModP p) (PfaffianFieldModP p)) (genericFModP p) =
      phiMap (parametersModP p 0) (paramN (parametersModP p)) (paramR (parametersModP p))
        (parametersModP p 41) := by
  have hm : (algebraMap (GenericFieldModP p) (PfaffianFieldModP p)).comp
      (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)) =
      (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).comp
        (PhiAlgHom (ZMod p) : MvPolynomial (Fin 40) (ZMod p) →+*
          MvPolynomial (Fin 42) (ZMod p)) := by
    exact (IsScalarTower.algebraMap_eq (MvPolynomial (Fin 40) (ZMod p))
      (GenericFieldModP p) (PfaffianFieldModP p)).symm
  rw [genericFModP, MvPolynomial.map_map, hm, ← MvPolynomial.map_map, map_universalF]
  have h := map_family_sextic
    (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
    (X : Fin 42 → MvPolynomial (Fin 42) (ZMod p))
  have ht : (fun j ↦ algebraMap (MvPolynomial (Fin 42) (ZMod p))
      (PfaffianFieldModP p) (X j)) = parametersModP p := rfl
  rw [ht] at h
  exact h

omit [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] in
theorem parametersModP_zero_isUnit : IsUnit (parametersModP p 0) := by
  apply IsUnit.mk0
  exact (map_ne_zero_iff (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
    (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)

theorem genericFModP_mem_incidence :
    MvPolynomial.map (algebraMap (GenericFieldModP p) (PfaffianFieldModP p)) (genericFModP p) ∈
      incidenceIdeal (parametersModP p) := by
  rw [genericFModP_map]
  exact sextic_mem_incidenceIdeal _ (parametersModP_zero_isUnit p)

def curveJacobianCoverModP (h6 : (6 : ZMod p) ≠ 0) :
    FinAffineCover (Family.curveScheme (parametersModP p)) :=
  curveJacobianCover (parametersModP p) (genericFModP p)
    (genericFModP_homogeneous p) (genericFModP_smooth p h6) (genericFModP_mem_incidence p)

end ReducedAmbient

section CurveChartPullback

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L)

def curveCoordSec (i : Fin 2) (k : Fin 6) :
    Sec (curveStructure (K := K) t) (Family.chartOpen t i) :=
  chartSecEquiv (K := K) t i (Family.quotient t i (X k))

theorem aeval_curveCoordSec (i : Fin 2) (P : MvPolynomial (Fin 6) K) :
    MvPolynomial.aeval (curveCoordSec (K := K) t i) P =
      chartSecEquiv (K := K) t i (Family.quotient t i (MvPolynomial.map (algebraMap K L) P)) := by
  have h : (MvPolynomial.aeval (curveCoordSec (K := K) t i)).toRingHom =
      ((chartSecEquiv (K := K) t i).toRingHom.comp (Family.quotient t i).toRingHom).comp
        (MvPolynomial.map (algebraMap K L)) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply,
        MvPolynomial.aeval_C, MvPolynomial.map_C]
      exact ((chartSecEquiv (K := K) t i).commutes k).symm
    · intro k
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply,
        MvPolynomial.aeval_X, MvPolynomial.map_X]
      rfl
  exact RingHom.congr_fun h P

theorem curveCoordSec_equation (F : MvPolynomial (Fin 6) K)
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t) (i : Fin 2) :
    MvPolynomial.aeval (curveCoordSec (K := K) t i) F = 0 := by
  rw [aeval_curveCoordSec, Family.quotient_curve t i _ hcurve, map_zero]

theorem curveChartFactorSec_eq (F : MvPolynomial (Fin 6) K) (i : Fin 2) (ia : ChartIdx) :
    curveChartFactorSec t F i ia = curveCoordSec (K := K) t i ia.1.2 *
      MvPolynomial.aeval (curveCoordSec (K := K) t i) (pderiv ia.1.1 F) := by
  rw [aeval_curveCoordSec, curveChartFactorSec, curveChartFactor,
    MvPolynomial.pderiv_map, map_mul, map_mul]
  rfl

theorem secRes_comp_apply {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Sec sX U) :
    secRes sX h₁ (secRes sX h₂ x) = secRes sX (h₁.trans h₂) x := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op).hom x =
    (X.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x
  rw [← X.presheaf.map_comp]
  rfl

theorem isUnit_secRes_of_le_basicOpen {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hU : IsAffineOpen U) (f : Sec sX U) (hle : V ≤ X.basicOpen f) :
    IsUnit (secRes sX (hle.trans (X.basicOpen_le f)) f) := by
  let g : Γ(X, U) := f
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen g)) g
  rw [← secRes_comp_apply sX hle (X.basicOpen_le f) f]
  exact hu.map (secRes sX hle).toRingHom

theorem curveCoordSec_overlap_unit :
    ∃ u : (Sec (curveStructure (K := K) t) (Family.chartOpen t 0 ⊓ Family.chartOpen t 1))ˣ,
      ∀ k : Fin 6,
        secRes (curveStructure (K := K) t) inf_le_right (curveCoordSec (K := K) t 1 k) =
          u.val * secRes (curveStructure (K := K) t) inf_le_left
            (curveCoordSec (K := K) t 0 k) := by
  let u : (Family.OverlapRing t 0)ˣ :=
    ⟨Family.inverse t 0, Family.localize t 0 (Family.coordinate t 0),
      by rw [mul_comm, Family.coordinate_mul_inverse], Family.coordinate_mul_inverse t 0⟩
  refine ⟨Units.map (overlapSecEquiv (K := K) t).toMonoidHom u, fun k ↦ ?_⟩
  rw [curveCoordSec, curveCoordSec, overlapSecEquiv_res1, overlapSecEquiv_res0]
  have h : Family.overlapRight t (Family.quotient t 1 (X k)) =
      Family.inverse t 0 * Family.localize t 0 (Family.quotient t 0 (X k)) := by
    change Family.changeChart t 0 (Family.quotient t (oppositeChart 0) (X k)) = _
    rw [Family.changeChart_quotient]
    exact MvPolynomial.aeval_X _ _
  rw [h, map_mul]
  rfl

theorem curveCoordSec_rescale {W : (Family.curveScheme t).Opens} {i j : Fin 2}
    (hi : W ≤ Family.chartOpen t i) (hj : W ≤ Family.chartOpen t j) :
    ∃ u : (Sec (curveStructure (K := K) t) W)ˣ, ∀ k : Fin 6,
      secRes (curveStructure (K := K) t) hj (curveCoordSec (K := K) t j k) =
        u.val * secRes (curveStructure (K := K) t) hi (curveCoordSec (K := K) t i k) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, fun _ ↦ by simp⟩
  · obtain ⟨u, hu⟩ := curveCoordSec_overlap_unit (K := K) t
    have hW : W ≤ Family.chartOpen t 0 ⊓ Family.chartOpen t 1 := le_inf hi hj
    refine ⟨Units.map (secRes (curveStructure (K := K) t) hW).toMonoidHom u, fun k ↦ ?_⟩
    have hres := congrArg (secRes (curveStructure (K := K) t) hW) (hu k)
    simpa [secRes_comp_apply, map_mul] using hres
  · obtain ⟨u, hu⟩ := curveCoordSec_overlap_unit (K := K) t
    have hW : W ≤ Family.chartOpen t 0 ⊓ Family.chartOpen t 1 := le_inf hj hi
    refine ⟨Units.map (secRes (curveStructure (K := K) t) hW).toMonoidHom u⁻¹, fun k ↦ ?_⟩
    have hres := congrArg (secRes (curveStructure (K := K) t) hW) (hu k)
    simp only [secRes_comp_apply, map_mul] at hres
    have hmul := congrArg (secRes (curveStructure (K := K) t) hW (↑u⁻¹) * ·) hres
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
    exact hmul.symm
  · exact ⟨1, fun _ ↦ by simp⟩

end CurveChartPullback

section OverlapPullback

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L) (F : MvPolynomial (Fin 6) K)

theorem aeval_secRes {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U W : X.Opens} (h : W ≤ U) (z : Fin 6 → Sec sX U) (P : MvPolynomial (Fin 6) K) :
    MvPolynomial.aeval (fun k ↦ secRes sX h (z k)) P =
      secRes sX h (MvPolynomial.aeval z P) := by
  have hc : (secRes sX h).comp (MvPolynomial.aeval z) =
      MvPolynomial.aeval (fun k ↦ secRes sX h (z k)) := by
    ext k
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  exact (AlgHom.congr_fun hc P).symm

theorem aeval_mul_const_homogeneous {B : Type} [CommRing B] [Algebra K B]
    (u : B) (z : Fin 6 → B) (P : MvPolynomial (Fin 6) K) {d : ℕ} (hP : P.IsHomogeneous d) :
    MvPolynomial.aeval (fun k ↦ u * z k) P = u ^ d * MvPolynomial.aeval z P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.sum (fun _ n ↦ n) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hs)
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  have hpow : ∏ x ∈ s.support, u ^ s x = u ^ d := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact congrArg (u ^ ·) hdeg
  rw [hpow]
  ring

def restrictedCoord {W : (Family.curveScheme t).Opens} {i : Fin 2}
    (h : W ≤ Family.chartOpen t i) (k : Fin 6) : Sec (curveStructure (K := K) t) W :=
  secRes (curveStructure (K := K) t) h (curveCoordSec (K := K) t i k)

theorem restrictedCoord_equation
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t)
    {W : (Family.curveScheme t).Opens} {i : Fin 2} (h : W ≤ Family.chartOpen t i) :
    MvPolynomial.aeval (restrictedCoord (K := K) t h) F = 0 := by
  change MvPolynomial.aeval
    (fun k ↦ secRes (curveStructure (K := K) t) h (curveCoordSec (K := K) t i k)) F = 0
  rw [aeval_secRes, curveCoordSec_equation t F hcurve, map_zero]

theorem restrictedCoord_factor_isUnit {W : (Family.curveScheme t).Opens}
    {i : Fin 2} {ia : ChartIdx} (h : W ≤ curveJacobianOpen t F i ia) :
    IsUnit (restrictedCoord (K := K) t (h.trans (curveJacobianOpen_le t F i ia)) ia.1.2 *
      MvPolynomial.aeval (restrictedCoord (K := K) t
        (h.trans (curveJacobianOpen_le t F i ia))) (pderiv ia.1.1 F)) := by
  have hu := isUnit_secRes_of_le_basicOpen (curveStructure (K := K) t)
    (Family.chartOpen_isAffine t i) (curveChartFactorSec t F i ia) h
  have hw : W ≤ Family.chartOpen t i := h.trans (curveJacobianOpen_le t F i ia)
  change IsUnit (secRes (curveStructure (K := K) t) hw (curveChartFactorSec t F i ia)) at hu
  rw [curveChartFactorSec_eq, map_mul] at hu
  change IsUnit (secRes (curveStructure (K := K) t) hw (curveCoordSec (K := K) t i ia.1.2) *
    MvPolynomial.aeval (fun k ↦ secRes (curveStructure (K := K) t) hw
      (curveCoordSec (K := K) t i k)) (pderiv ia.1.1 F))
  rw [aeval_secRes]
  exact hu

theorem restrictedCoord_other_factor_isUnit (hF : F.IsHomogeneous 6)
    {W : (Family.curveScheme t).Opens} {i j : Fin 2} {jb : ChartIdx}
    (hi : W ≤ Family.chartOpen t i) (hj : W ≤ curveJacobianOpen t F j jb) :
    IsUnit (restrictedCoord (K := K) t hi jb.1.2 *
      MvPolynomial.aeval (restrictedCoord (K := K) t hi) (pderiv jb.1.1 F)) := by
  let hj' := hj.trans (curveJacobianOpen_le t F j jb)
  obtain ⟨u, hu⟩ := curveCoordSec_rescale (K := K) t hi hj'
  have hz : restrictedCoord (K := K) t hj' =
      fun k ↦ u.val * restrictedCoord (K := K) t hi k := funext hu
  have he : restrictedCoord (K := K) t hj' jb.1.2 *
      MvPolynomial.aeval (restrictedCoord (K := K) t hj') (pderiv jb.1.1 F) =
      u.val ^ 6 * (restrictedCoord (K := K) t hi jb.1.2 *
        MvPolynomial.aeval (restrictedCoord (K := K) t hi) (pderiv jb.1.1 F)) := by
    rw [hz, aeval_mul_const_homogeneous _ _ _ hF.pderiv]
    ring
  have hunit := restrictedCoord_factor_isUnit t F hj
  change IsUnit (restrictedCoord (K := K) t hj' jb.1.2 *
    MvPolynomial.aeval (restrictedCoord (K := K) t hj') (pderiv jb.1.1 F)) at hunit
  rw [he] at hunit
  exact (IsUnit.mul_iff.mp hunit).2

def curveOverlapPoint (hF : F.IsHomogeneous 6)
    (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t)
    {W : (Family.curveScheme t).Opens} {i j : Fin 2} {ia jb : ChartIdx}
    (hi : W ≤ curveJacobianOpen t F i ia) (hj : W ≤ curveJacobianOpen t F j jb) :
    PairPoint F ia jb (Sec (curveStructure (K := K) t) W) where
  coord := restrictedCoord (K := K) t (hi.trans (curveJacobianOpen_le t F i ia))
  equation := restrictedCoord_equation t F hcurve _
  leftUnit := (IsUnit.mul_iff.mp (restrictedCoord_factor_isUnit t F hi)).1.unit
  rightUnit := (IsUnit.mul_iff.mp (restrictedCoord_other_factor_isUnit t F hF
    (hi.trans (curveJacobianOpen_le t F i ia)) hj)).1.unit
  left_spec := (IsUnit.mul_iff.mp (restrictedCoord_factor_isUnit t F hi)).1.unit_spec.symm
  right_spec := (IsUnit.mul_iff.mp (restrictedCoord_other_factor_isUnit t F hF
    (hi.trans (curveJacobianOpen_le t F i ia)) hj)).1.unit_spec.symm
  left_partial := (IsUnit.mul_iff.mp (restrictedCoord_factor_isUnit t F hi)).2
  right_partial := (IsUnit.mul_iff.mp (restrictedCoord_other_factor_isUnit t F hF
    (hi.trans (curveJacobianOpen_le t F i ia)) hj)).2

end OverlapPullback

section GriffithsPullback

open QcrHodgeFrame

private lemma cancel_rescaled_smul {B E : Type*} [CommRing B] [AddCommGroup E] [Module B E]
    {S : Submodule B E} (u : B) (hu : IsUnit u) (fi fj p : B) (g ω : S)
    (h : ((u ^ 5 * fi) * (u ^ 5 * fj)) • g = (u ^ 6 * p) • (u ^ 4 • ω)) :
    (fi * fj) • g = p • ω := by
  apply Subtype.ext
  apply unit_scalar_injective (M := E) (hu.pow 10)
  have h' : ((u ^ 5 * fi) * (u ^ 5 * fj)) • g.1 = (u ^ 6 * p) • (u ^ 4 • ω.1) :=
    congrArg Subtype.val h
  have hlhs : (u ^ 5 * fi) * (u ^ 5 * fj) = u ^ 10 * (fi * fj) := by ring
  have hrhs : (u ^ 6 * p) * u ^ 4 = u ^ 10 * p := by ring
  change u ^ 10 • ((fi * fj) • g.1) = u ^ 10 • (p • ω.1)
  calc
    u ^ 10 • ((fi * fj) • g.1) = (u ^ 10 * (fi * fj)) • g.1 := smul_smul _ _ _
    _ = ((u ^ 5 * fi) * (u ^ 5 * fj)) • g.1 := by rw [hlhs]
    _ = (u ^ 6 * p) • (u ^ 4 • ω.1) := h'
    _ = ((u ^ 6 * p) * u ^ 4) • ω.1 := smul_smul _ _ _
    _ = (u ^ 10 * p) • ω.1 := by rw [hrhs]
    _ = u ^ 10 • (p • ω.1) := (smul_smul _ _ _).symm

private lemma triple_smul_vanish {B E : Type*} [CommRing B] [AddCommGroup E] [Module B E]
    {S : Submodule B E}
    (fi fj fk p : B) (hfi : IsUnit fi) (hfj : IsUnit fj) (hfk : IsUnit fk)
    (ω₀ ω₁ ω₂ e₀ e₁ e₂ : S)
    (h₀ : (fj * fk) • ω₀ = p • e₀)
    (h₁ : (fi * fk) • ω₁ = p • e₁)
    (h₂ : (fi * fj) • ω₂ = p • e₂)
    (hgrad : fi • e₀ - fj • e₁ + fk • e₂ = 0) :
    ω₀ - ω₁ + ω₂ = 0 := by
  apply Subtype.ext
  apply unit_scalar_injective (M := E) ((hfi.mul hfj).mul hfk)
  have h₀' : (fj * fk) • ω₀.1 = p • e₀.1 := congrArg Subtype.val h₀
  have h₁' : (fi * fk) • ω₁.1 = p • e₁.1 := congrArg Subtype.val h₁
  have h₂' : (fi * fj) • ω₂.1 = p • e₂.1 := congrArg Subtype.val h₂
  have hgrad' : fi • e₀.1 - fj • e₁.1 + fk • e₂.1 = 0 := congrArg Subtype.val hgrad
  change (fi * fj * fk) • (ω₀.1 - ω₁.1 + ω₂.1) = (fi * fj * fk) • (0 : E)
  rw [smul_zero]
  have h1 : (fi * fj * fk) • (ω₀.1 - ω₁.1 + ω₂.1) =
      fi • ((fj * fk) • ω₀.1) - fj • ((fi * fk) • ω₁.1) + fk • ((fi * fj) • ω₂.1) := by
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      · rw [mul_assoc]
      · rw [show fi * fj * fk = fj * (fi * fk) by ring]
    · rw [show fi * fj * fk = fk * (fi * fj) by ring]
  have h2 : fi • (p • e₀.1) - fj • (p • e₁.1) + fk • (p • e₂.1) =
      p • (fi • e₀.1 - fj • e₁.1 + fk • e₂.1) := by
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm fi, mul_comm fj, mul_comm fk]
  rw [h1, h₀', h₁', h₂', h2, hgrad', smul_zero]

/-- Abstract cleared Griffiths identity for any `PairPoint` whose coordinates are a unit multiple
of a reference tuple `z₀`. -/
private lemma pairPoint_gamma_clears_abstract
    {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (F P : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6)
    (ia jb : ChartIdx) (p : PairPoint F ia jb A) (r : A →ₐ[K] B)
    (z₀ : Fin 6 → B) (w : Bˣ) (hw : ∀ k : Fin 6, r (p.coord k) = (w : B) * z₀ k) :
    (MvPolynomial.aeval z₀ (pderiv ia.1.1 F) * MvPolynomial.aeval z₀ (pderiv jb.1.1 F)) •
        deRhamMap r 3 (deRhamMap (p.overlapMap hF) 3 (gamma F P ia jb)) =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ ia.1.1 jb.1.1 := by
  let f : overlapRing F ia jb →ₐ[K] B := r.comp (p.overlapMap hF)
  have hcomp : deRhamMap r 3 (deRhamMap (p.overlapMap hF) 3 (gamma F P ia jb)) =
      deRhamMap f 3 (gamma F P ia jb) :=
    (LinearMap.congr_fun (deRhamMap_comp r (p.overlapMap hF) 3) (gamma F P ia jb)).symm
  let u : Bˣ := Units.map r.toMonoidHom p.leftUnit⁻¹ * w
  have hf_coord : ∀ k : Fin 6, f (overlapCoord F ia jb k) = (u : B) * z₀ k := by
    intro k
    change r (p.overlapMap hF (overlapCoord F ia jb k)) = _
    rw [p.overlapMap_coord hF k, map_mul, hw k, ← mul_assoc]
    rfl
  have hf_aeval : ∀ Q : MvPolynomial (Fin 6) K,
      f (MvPolynomial.aeval (overlapCoord F ia jb) Q) =
        MvPolynomial.aeval (fun k ↦ (u : B) * z₀ k) Q := by
    intro Q
    have hc : f.comp (MvPolynomial.aeval (overlapCoord F ia jb)) =
        MvPolynomial.aeval (fun k ↦ (u : B) * z₀ k) := by
      ext k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact hf_coord k
    exact AlgHom.congr_fun hc Q
  have hdi : MvPolynomial.aeval (fun k ↦ (u : B) * z₀ k) (pderiv ia.1.1 F) =
      (u : B) ^ 5 * MvPolynomial.aeval z₀ (pderiv ia.1.1 F) :=
    aeval_mul_const_homogeneous (u : B) z₀ (pderiv ia.1.1 F) hF.pderiv
  have hdj : MvPolynomial.aeval (fun k ↦ (u : B) * z₀ k) (pderiv jb.1.1 F) =
      (u : B) ^ 5 * MvPolynomial.aeval z₀ (pderiv jb.1.1 F) :=
    aeval_mul_const_homogeneous (u : B) z₀ (pderiv jb.1.1 F) hF.pderiv
  have hdP : MvPolynomial.aeval (fun k ↦ (u : B) * z₀ k) P =
      (u : B) ^ 6 * MvPolynomial.aeval z₀ P :=
    aeval_mul_const_homogeneous (u : B) z₀ P hP
  have hlhs_eq :
      f (MvPolynomial.aeval (overlapCoord F ia jb) (pderiv ia.1.1 F)) *
        f (MvPolynomial.aeval (overlapCoord F ia jb) (pderiv jb.1.1 F)) =
      ((u : B) ^ 5 * MvPolynomial.aeval z₀ (pderiv ia.1.1 F)) *
        ((u : B) ^ 5 * MvPolynomial.aeval z₀ (pderiv jb.1.1 F)) :=
    congrArg₂ (· * ·) ((hf_aeval (pderiv ia.1.1 F)).trans hdi)
      ((hf_aeval (pderiv jb.1.1 F)).trans hdj)
  have hrhs_eq :
      f (MvPolynomial.aeval (overlapCoord F ia jb) P) =
      (u : B) ^ 6 * MvPolynomial.aeval z₀ P :=
    (hf_aeval P).trans hdP
  have hcoord_fun : (fun k ↦ f (overlapCoord F ia jb k)) = (u : B) • z₀ := funext hf_coord
  have heuler_eq :
      evaluatedEulerTwo K (fun k ↦ f (overlapCoord F ia jb k)) ia.1.1 jb.1.1 =
      (u : B) ^ 4 • evaluatedEulerTwo K z₀ ia.1.1 jb.1.1 :=
    (congrArg (fun g ↦ evaluatedEulerTwo K g ia.1.1 jb.1.1) hcoord_fun).trans
      (evaluatedEulerTwo_rescale (u : B) z₀ ia.1.1 jb.1.1)
  have hclear' :
      (((u : B) ^ 5 * MvPolynomial.aeval z₀ (pderiv ia.1.1 F)) *
        ((u : B) ^ 5 * MvPolynomial.aeval z₀ (pderiv jb.1.1 F))) •
          deRhamMap f 3 (gamma F P ia jb) =
      ((u : B) ^ 6 * MvPolynomial.aeval z₀ P) •
        ((u : B) ^ 4 • evaluatedEulerTwo K z₀ ia.1.1 jb.1.1) :=
    (congrArg (fun c : B ↦ c • deRhamMap f 3 (gamma F P ia jb)) hlhs_eq.symm).trans
      ((gamma_pullback_denominator_clears F P ia jb f).trans
        (congrArg₂ (fun (c : B) (w : deRhamModule K B 3) ↦ c • w) hrhs_eq heuler_eq))
  have hres := cancel_rescaled_smul (u : B) u.isUnit _ _ _ _ _ hclear'
  exact (congrArg
      (fun w : deRhamModule K B 3 ↦
        (MvPolynomial.aeval z₀ (pderiv ia.1.1 F) * MvPolynomial.aeval z₀ (pderiv jb.1.1 F)) • w)
      hcomp).trans hres

/-- Abstract cocycle vanishing from the three cleared Griffiths identities. -/
private lemma triple_cleared_vanish
    {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (F P : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6)
    (z₀ : Fin 6 → B) (heq : MvPolynomial.aeval z₀ F = 0)
    (i j k : Fin 6)
    (hfi : IsUnit (MvPolynomial.aeval z₀ (pderiv i F)))
    (hfj : IsUnit (MvPolynomial.aeval z₀ (pderiv j F)))
    (hfk : IsUnit (MvPolynomial.aeval z₀ (pderiv k F)))
    (ω₀ ω₁ ω₂ : deRhamModule K B 3)
    (h₀ : (MvPolynomial.aeval z₀ (pderiv j F) * MvPolynomial.aeval z₀ (pderiv k F)) • ω₀ =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ j k)
    (h₁ : (MvPolynomial.aeval z₀ (pderiv i F) * MvPolynomial.aeval z₀ (pderiv k F)) • ω₁ =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ i k)
    (h₂ : (MvPolynomial.aeval z₀ (pderiv i F) * MvPolynomial.aeval z₀ (pderiv j F)) • ω₂ =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ i j) :
    ω₀ - ω₁ + ω₂ = 0 :=
  triple_smul_vanish _ _ _ _ hfi hfj hfk ω₀ ω₁ ω₂ _ _ _ h₀ h₁ h₂
    (hypersurface_evaluatedEulerTwo_gradient z₀ F hF heq i j k)

private lemma cleared_idx_cast {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (F P : MvPolynomial (Fin 6) K) (z₀ : Fin 6 → B) {i i' j j' : Fin 6}
    (hi : i = i') (hj : j = j') (ω : deRhamModule K B 3)
    (h : (MvPolynomial.aeval z₀ (pderiv i F) * MvPolynomial.aeval z₀ (pderiv j F)) • ω =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ i j) :
    (MvPolynomial.aeval z₀ (pderiv i' F) * MvPolynomial.aeval z₀ (pderiv j' F)) • ω =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ i' j' := by
  subst hi; subst hj; exact h

private lemma fin3_alt_sum {M : Type*} [AddCommGroup M] (f : Fin 3 → M) :
    (∑ k : Fin 3, (-1 : ℤ) ^ k.1 • f k) = f 0 - f 1 + f 2 := by
  rw [Fin.sum_univ_three]
  simp [sub_eq_add_neg]

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L) (F : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6)
variable (hs : SmoothWitness F)
variable (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t)

local notation "sC" => curveStructure (K := K) t
local notation "VC" => curveJacobianCover t F hF hs hcurve

def curvePairPoint (α : Fin 2 → Fin 60) :
    PairPoint F (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2
      (Sec sC (opensInter (VC).open_ α)) :=
  curveOverlapPoint t F hF hcurve (opensInter_le (VC).open_ α 0) (opensInter_le (VC).open_ α 1)

def pullbackGammaOf (P : MvPolynomial (Fin 6) K) : cechObj sC (VC).open_ 3 1 :=
  fun α ↦ deRhamMap ((curvePairPoint t F hF hs hcurve α).overlapMap hF) 3
    (gamma F P (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2)

theorem pullbackGammaOf_closed (P : MvPolynomial (Fin 6) K) (hP : P.IsHomogeneous 6) :
    cechDiff sC (VC).open_ 3 1 (pullbackGammaOf t F hF hs hcurve P) = 0 := by
  funext β
  let V := opensInter (VC).open_ β
  let c0 := (curveCoverEquiv (β 0)).1
  let ia := (curveCoverEquiv (β 0)).2
  let jb := (curveCoverEquiv (β 1)).2
  let kc := (curveCoverEquiv (β 2)).2
  have hle0 : V ≤ Family.chartOpen t c0 :=
    (opensInter_le (VC).open_ β 0).trans (curveJacobianOpen_le t F c0 ia)
  let z₀ : Fin 6 → Sec sC V := fun k ↦ secRes sC hle0 (curveCoordSec (K := K) t c0 k)
  have hface0 : V ≤ opensInter (VC).open_ (β ∘ (0 : Fin 3).succAbove) :=
    opensInter_le_face (VC).open_ β 0
  have hface1 : V ≤ opensInter (VC).open_ (β ∘ (1 : Fin 3).succAbove) :=
    opensInter_le_face (VC).open_ β 1
  have hface2 : V ≤ opensInter (VC).open_ (β ∘ (2 : Fin 3).succAbove) :=
    opensInter_le_face (VC).open_ β 2
  have hV_c1 : V ≤ Family.chartOpen t (curveCoverEquiv (β 1)).1 :=
    (opensInter_le (VC).open_ β 1).trans (curveJacobianOpen_le t F _ _)
  obtain ⟨w1, hw1⟩ := curveCoordSec_rescale (K := K) t hle0 hV_c1
  have h00 : (β ∘ (0 : Fin 3).succAbove) 0 = β 1 := rfl
  have h01 : (β ∘ (0 : Fin 3).succAbove) 1 = β 2 := rfl
  have h10 : (β ∘ (1 : Fin 3).succAbove) 0 = β 0 := rfl
  have h11 : (β ∘ (1 : Fin 3).succAbove) 1 = β 2 := rfl
  have h20 : (β ∘ (2 : Fin 3).succAbove) 0 = β 0 := rfl
  have h21 : (β ∘ (2 : Fin 3).succAbove) 1 = β 1 := rfl
  have hclear0 : (MvPolynomial.aeval z₀ (pderiv jb.1.1 F) *
      MvPolynomial.aeval z₀ (pderiv kc.1.1 F)) •
        deRhamSecRes sC hface0 3 (pullbackGammaOf t F hF hs hcurve P (β ∘ (0 : Fin 3).succAbove)) =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ jb.1.1 kc.1.1 :=
    cleared_idx_cast F P z₀ (congrArg (fun x ↦ (curveCoverEquiv x).2.1.1) h00)
      (congrArg (fun x ↦ (curveCoverEquiv x).2.1.1) h01) _
      (pairPoint_gamma_clears_abstract F P hF hP
        _ _ (curvePairPoint t F hF hs hcurve (β ∘ (0 : Fin 3).succAbove)) (secRes sC hface0) z₀ w1
        (fun k ↦ by
          change secRes sC hface0 (secRes sC _ (curveCoordSec (K := K) t (curveCoverEquiv _).1 k)) = _
          rw [secRes_comp_apply]
          exact hw1 k))
  have hclear1 : (MvPolynomial.aeval z₀ (pderiv ia.1.1 F) *
      MvPolynomial.aeval z₀ (pderiv kc.1.1 F)) •
        deRhamSecRes sC hface1 3 (pullbackGammaOf t F hF hs hcurve P (β ∘ (1 : Fin 3).succAbove)) =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ ia.1.1 kc.1.1 :=
    cleared_idx_cast F P z₀ (congrArg (fun x ↦ (curveCoverEquiv x).2.1.1) h10)
      (congrArg (fun x ↦ (curveCoverEquiv x).2.1.1) h11) _
      (pairPoint_gamma_clears_abstract F P hF hP
        _ _ (curvePairPoint t F hF hs hcurve (β ∘ (1 : Fin 3).succAbove)) (secRes sC hface1) z₀ 1
        (fun k ↦ by
          change secRes sC hface1 (secRes sC _ (curveCoordSec (K := K) t (curveCoverEquiv _).1 k)) = _
          rw [secRes_comp_apply, Units.val_one, one_mul]
          rfl))
  have hclear2 : (MvPolynomial.aeval z₀ (pderiv ia.1.1 F) *
      MvPolynomial.aeval z₀ (pderiv jb.1.1 F)) •
        deRhamSecRes sC hface2 3 (pullbackGammaOf t F hF hs hcurve P (β ∘ (2 : Fin 3).succAbove)) =
      MvPolynomial.aeval z₀ P • evaluatedEulerTwo K z₀ ia.1.1 jb.1.1 :=
    cleared_idx_cast F P z₀ (congrArg (fun x ↦ (curveCoverEquiv x).2.1.1) h20)
      (congrArg (fun x ↦ (curveCoverEquiv x).2.1.1) h21) _
      (pairPoint_gamma_clears_abstract F P hF hP
        _ _ (curvePairPoint t F hF hs hcurve (β ∘ (2 : Fin 3).succAbove)) (secRes sC hface2) z₀ 1
        (fun k ↦ by
          change secRes sC hface2 (secRes sC _ (curveCoordSec (K := K) t (curveCoverEquiv _).1 k)) = _
          rw [secRes_comp_apply, Units.val_one, one_mul]
          rfl))
  have hfi : IsUnit (MvPolynomial.aeval z₀ (pderiv ia.1.1 F)) := by
    have hp := (curvePairPoint t F hF hs hcurve (β ∘ (2 : Fin 3).succAbove)).left_partial.map
      (secRes sC hface2).toRingHom
    have hc : ((secRes sC hface2).comp
        (MvPolynomial.aeval (curvePairPoint t F hF hs hcurve (β ∘ (2 : Fin 3).succAbove)).coord)) =
        MvPolynomial.aeval z₀ := by
      ext k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      change secRes sC hface2 (secRes sC _ (curveCoordSec (K := K) t (curveCoverEquiv _).1 k)) = z₀ k
      rw [secRes_comp_apply]
      rfl
    have hev := AlgHom.congr_fun hc (pderiv ia.1.1 F)
    rw [← hev]
    exact hp
  have hfj : IsUnit (MvPolynomial.aeval z₀ (pderiv jb.1.1 F)) := by
    have hp := (curvePairPoint t F hF hs hcurve (β ∘ (2 : Fin 3).succAbove)).right_partial.map
      (secRes sC hface2).toRingHom
    have hc : ((secRes sC hface2).comp
        (MvPolynomial.aeval (curvePairPoint t F hF hs hcurve (β ∘ (2 : Fin 3).succAbove)).coord)) =
        MvPolynomial.aeval z₀ := by
      ext k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      change secRes sC hface2 (secRes sC _ (curveCoordSec (K := K) t (curveCoverEquiv _).1 k)) = z₀ k
      rw [secRes_comp_apply]
      rfl
    have hev := AlgHom.congr_fun hc (pderiv jb.1.1 F)
    rw [← hev]
    exact hp
  have hfk : IsUnit (MvPolynomial.aeval z₀ (pderiv kc.1.1 F)) := by
    have hp := (curvePairPoint t F hF hs hcurve (β ∘ (1 : Fin 3).succAbove)).right_partial.map
      (secRes sC hface1).toRingHom
    have hc : ((secRes sC hface1).comp
        (MvPolynomial.aeval (curvePairPoint t F hF hs hcurve (β ∘ (1 : Fin 3).succAbove)).coord)) =
        MvPolynomial.aeval z₀ := by
      ext k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      change secRes sC hface1 (secRes sC _ (curveCoordSec (K := K) t (curveCoverEquiv _).1 k)) = z₀ k
      rw [secRes_comp_apply]
      rfl
    have hev := AlgHom.congr_fun hc (pderiv kc.1.1 F)
    rw [← hev]
    exact hp
  have hdiff_eq : (cechDiff sC (VC).open_ 3 1 (pullbackGammaOf t F hF hs hcurve P)) β =
      deRhamSecRes sC hface0 3 (pullbackGammaOf t F hF hs hcurve P (β ∘ (0 : Fin 3).succAbove)) -
      deRhamSecRes sC hface1 3 (pullbackGammaOf t F hF hs hcurve P (β ∘ (1 : Fin 3).succAbove)) +
      deRhamSecRes sC hface2 3 (pullbackGammaOf t F hF hs hcurve P (β ∘ (2 : Fin 3).succAbove)) :=
    fin3_alt_sum fun k : Fin 3 ↦
      deRhamSecRes sC (opensInter_le_face (VC).open_ β k) 3
        (pullbackGammaOf t F hF hs hcurve P (β ∘ k.succAbove))
  exact hdiff_eq.trans (triple_cleared_vanish F P hF z₀
    (by
      have hc : ((secRes sC hle0).comp (MvPolynomial.aeval (curveCoordSec (K := K) t c0))) =
          MvPolynomial.aeval z₀ := by ext k; simp [z₀]
      rw [← AlgHom.congr_fun hc, AlgHom.comp_apply, curveCoordSec_equation t F hcurve, map_zero])
    ia.1.1 jb.1.1 kc.1.1 hfi hfj hfk _ _ _ hclear0 hclear1 hclear2)

end GriffithsPullback

section PrimitivePullback

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

theorem etalePointMap_rescale (F : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6)
    (f : A →ₐ[K] B) (z : Fin 6 → A) (z' : Fin 6 → B)
    (hz : aeval z F = 0) (hz' : aeval z' F = 0) (ia : ChartIdx)
    (v : Aˣ) (w : Bˣ) (hv : z ia.1.2 = v) (hw : z' ia.1.2 = w)
    (hi : IsUnit (aeval z (pderiv ia.1.1 F)))
    (hi' : IsUnit (aeval z' (pderiv ia.1.1 F)))
    (u : Bˣ) (hu : ∀ k, f (z k) = (u : B) * z' k) :
    f.comp (etalePointMap F hF z hz ia v hv hi) =
      etalePointMap F hF z' hz' ia w hw hi' := by
  have huv : Units.map f.toMonoidHom v = u * w := by
    apply Units.ext
    change f (v : A) = (u : B) * (w : B)
    rw [← hv, hu, hw]
  have hinv : f (↑v⁻¹ : A) = (↑(u * w)⁻¹ : B) :=
    congrArg (fun x : Bˣ ↦ (↑x⁻¹ : B)) huv
  apply etaleCoord_hom_ext
  intro k
  simp only [AlgHom.comp_apply, etalePointMap_coord, map_mul, hu, hinv,
    mul_inv_rev, Units.val_mul]
  calc
    _ = (↑w⁻¹ : B) * (((↑u⁻¹ : B) * (u : B)) * z' k) := by ring
    _ = _ := by simp

end PrimitivePullback

section ChartRestriction

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L) (F : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6)
variable (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t)

local notation "sC" => curveStructure (K := K) t

def curveChartMap {W : (Family.curveScheme t).Opens} {i : Fin 2} {ia : ChartIdx}
    (h : W ≤ curveJacobianOpen t F i ia) : etaleChartRing F ia →ₐ[K] Sec sC W :=
  (curveOverlapPoint t F hF hcurve h h).leftEtale hF

theorem curveChartMap_restrict {W V : (Family.curveScheme t).Opens}
    {i : Fin 2} {ia : ChartIdx} (h : W ≤ V) (hv : V ≤ curveJacobianOpen t F i ia) :
    (secRes sC h).comp (curveChartMap t F hF hcurve hv) =
      curveChartMap t F hF hcurve (h.trans hv) := by
  refine etalePointMap_rescale F hF _ _ _ _ _ _ _ _ _ _
    (curveOverlapPoint t F hF hcurve hv hv).left_partial
    (curveOverlapPoint t F hF hcurve (h.trans hv) (h.trans hv)).left_partial 1 ?_
  intro k
  change secRes sC h (secRes sC _ (curveCoordSec (K := K) t i k)) =
    (↑(1 : (Sec sC W)ˣ) : Sec sC W) * secRes sC _ (curveCoordSec (K := K) t i k)
  rw [secRes_comp_apply, Units.val_one, one_mul]

theorem curveChartMap_eq_right {W : (Family.curveScheme t).Opens}
    {i j : Fin 2} {ia jb : ChartIdx}
    (hi : W ≤ curveJacobianOpen t F i ia) (hj : W ≤ curveJacobianOpen t F j jb) :
    curveChartMap t F hF hcurve hj = (curveOverlapPoint t F hF hcurve hi hj).rightEtale hF := by
  obtain ⟨u, hu⟩ := curveCoordSec_rescale (K := K) t
    (hi.trans (curveJacobianOpen_le t F i ia))
    (hj.trans (curveJacobianOpen_le t F j jb))
  exact etalePointMap_rescale F hF (AlgHom.id K (Sec sC W)) _ _ _ _ _ _ _ _ _
    (curveOverlapPoint t F hF hcurve hj hj).left_partial
    (curveOverlapPoint t F hF hcurve hi hj).right_partial u hu

end ChartRestriction

section CochainPullback

open QcrHodgeFrame

private lemma fin2_alt_sum {M : Type*} [AddCommGroup M] (f : Fin 2 → M) :
    (∑ k : Fin 2, (-1 : ℤ) ^ k.1 • f k) = f 0 - f 1 := by
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg]

private lemma sub_sub_first {M : Type*} [AddCommGroup M] (x y : M) :
    (x - y) - x = -y := by abel

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L) (F : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6)
variable (hs : SmoothWitness F)
variable (hcurve : MvPolynomial.map (algebraMap K L) F ∈ incidenceIdeal t)

local notation "sC" => curveStructure (K := K) t
local notation "VC" => curveJacobianCover t F hF hs hcurve

theorem curveChartMap_eq_left {W : (Family.curveScheme t).Opens}
    {i j : Fin 2} {ia jb : ChartIdx}
    (hi : W ≤ curveJacobianOpen t F i ia) (hj : W ≤ curveJacobianOpen t F j jb) :
    curveChartMap t F hF hcurve hi = (curveOverlapPoint t F hF hcurve hi hj).leftEtale hF := by
  dsimp only [curveChartMap, PairPoint.leftEtale, curveOverlapPoint]

def curveCechZeroPullback (r : ℕ) : Cech0 K F r →ₗ[K] cechObj sC (VC).open_ r 0 where
  toFun ξ α := deRhamMap
    (curveChartMap t F hF hcurve
      (i := (curveCoverEquiv (α 0)).1) (ia := (curveCoverEquiv (α 0)).2)
      (opensInter_le (VC).open_ α 0)) r
    (ξ (curveCoverEquiv (α 0)).2)
  map_add' ξ ζ := funext fun α ↦ map_add _ _ _
  map_smul' a ξ := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
    rfl

def curveCechOnePullback (r : ℕ) : Cech1 K F r →ₗ[K] cechObj sC (VC).open_ r 1 where
  toFun c α := deRhamMap ((curvePairPoint t F hF hs hcurve α).overlapMap hF) r
    (c (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2)
  map_add' c e := funext fun α ↦ map_add _ _ _
  map_smul' a c := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]
    rfl

theorem curveCechPullback_coboundary (r : ℕ) (ξ : Cech0 K F r) :
    cechDiff sC (VC).open_ r 0 (curveCechZeroPullback t F hF hs hcurve r ξ) =
      curveCechOnePullback t F hF hs hcurve r (cechDelta0 K F hF r ξ) := by
  funext α
  let a := curvePairPoint t F hF hs hcurve α
  have hleft :=
    (curveChartMap_restrict t F hF hcurve
      (W := opensInter (VC).open_ α)
      (V := opensInter (VC).open_ (α ∘ (1 : Fin 2).succAbove))
      (i := (curveCoverEquiv (α 0)).1) (ia := (curveCoverEquiv (α 0)).2)
      (opensInter_le_face (VC).open_ α 1)
      (opensInter_le (VC).open_ (α ∘ (1 : Fin 2).succAbove) 0)).trans
      (curveChartMap_eq_left t F hF hcurve
        (W := opensInter (VC).open_ α)
        (i := (curveCoverEquiv (α 0)).1) (ia := (curveCoverEquiv (α 0)).2)
        (j := (curveCoverEquiv (α 1)).1) (jb := (curveCoverEquiv (α 1)).2)
        (opensInter_le (VC).open_ α 0)
        (opensInter_le (VC).open_ α 1))
  have hright :=
    (curveChartMap_restrict t F hF hcurve
      (W := opensInter (VC).open_ α)
      (V := opensInter (VC).open_ (α ∘ (0 : Fin 2).succAbove))
      (i := (curveCoverEquiv (α 1)).1) (ia := (curveCoverEquiv (α 1)).2)
      (opensInter_le_face (VC).open_ α 0)
      (opensInter_le (VC).open_ (α ∘ (0 : Fin 2).succAbove) 0)).trans
      (curveChartMap_eq_right t F hF hcurve
        (W := opensInter (VC).open_ α)
        (i := (curveCoverEquiv (α 0)).1) (ia := (curveCoverEquiv (α 0)).2)
        (j := (curveCoverEquiv (α 1)).1) (jb := (curveCoverEquiv (α 1)).2)
        (opensInter_le (VC).open_ α 0)
        (opensInter_le (VC).open_ α 1))
  have hleftForm :=
    (deRhamMap_comp_apply (secRes sC (opensInter_le_face (VC).open_ α 1))
      (curveChartMap t F hF hcurve
        (W := opensInter (VC).open_ (α ∘ (1 : Fin 2).succAbove))
        (i := (curveCoverEquiv (α 0)).1) (ia := (curveCoverEquiv (α 0)).2)
        (opensInter_le (VC).open_ (α ∘ (1 : Fin 2).succAbove) 0)) r
      (ξ (curveCoverEquiv (α 0)).2)).symm.trans
      ((congrArg (fun f ↦ deRhamMap f r (ξ (curveCoverEquiv (α 0)).2))
        (hleft.trans (a.resLeft_square hF).symm)).trans
        (deRhamMap_comp_apply (a.overlapMap hF)
          (resLeft F (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2) r
          (ξ (curveCoverEquiv (α 0)).2)))
  have hrightForm :=
    (deRhamMap_comp_apply (secRes sC (opensInter_le_face (VC).open_ α 0))
      (curveChartMap t F hF hcurve
        (W := opensInter (VC).open_ (α ∘ (0 : Fin 2).succAbove))
        (i := (curveCoverEquiv (α 1)).1) (ia := (curveCoverEquiv (α 1)).2)
        (opensInter_le (VC).open_ (α ∘ (0 : Fin 2).succAbove) 0)) r
      (ξ (curveCoverEquiv (α 1)).2)).symm.trans
      ((congrArg (fun f ↦ deRhamMap f r (ξ (curveCoverEquiv (α 1)).2))
        (hright.trans (a.resRight_square hF).symm)).trans
        (deRhamMap_comp_apply (a.overlapMap hF)
          (resRight F hF (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2) r
          (ξ (curveCoverEquiv (α 1)).2)))
  exact (fin2_alt_sum fun k : Fin 2 ↦
    deRhamSecRes sC (opensInter_le_face (VC).open_ α k) r
      ((curveCechZeroPullback t F hF hs hcurve r ξ) (α ∘ k.succAbove))).trans
    ((congrArg₂ (· - ·) hrightForm hleftForm).trans
      (map_sub (deRhamMap (a.overlapMap hF) r) _ _).symm)

theorem curveCechOnePullback_deRham_closed (r : ℕ) (c : Cech1 K F r)
    (hc : ∀ ia jb, deRhamDiff K (overlapRing F ia jb) r (c ia jb) = 0) :
    cechDeRhamDH sC (VC) r 1 (curveCechOnePullback t F hF hs hcurve r c) = 0 := by
  funext α
  let f := (curvePairPoint t F hF hs hcurve α).overlapMap hF
  change deRhamDiff K (Sec sC (opensInter (VC).open_ α)) r
    (deRhamMap f r (c (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2)) = 0
  exact (deRhamMap_diff f r (c (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2)).symm.trans
    ((congrArg (deRhamMap f (r + 1))
      (hc (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2)).trans
        (map_zero (deRhamMap f (r + 1))))

/-- Pullback of the ambient corrected lift as a cochain of closed forms. -/
def pulledCartierLift {P : MvPolynomial (Fin 6) K} (hP : P.IsHomogeneous 6)
    (Λ : ClosedCartierLift F hF P) : closedFormCechObj sC (VC) 3 1 :=
  ⟨curveCechOnePullback t F hF hs hcurve 3 Λ.val,
    curveCechOnePullback_deRham_closed t F hF hs hcurve 3 Λ.val (Λ.deRham_closed hP)⟩

theorem curveCechOnePullback_lift {P : MvPolynomial (Fin 6) K}
    (Λ : ClosedCartierLift F hF P) :
    curveCechOnePullback t F hF hs hcurve 3 Λ.val =
      pullbackGammaOf t F hF hs hcurve P -
        cechDiff sC (VC).open_ 3 0 (curveCechZeroPullback t F hF hs hcurve 3 Λ.primitive) := by
  change curveCechOnePullback t F hF hs hcurve 3
    (gamma F P - cechDelta0 K F hF 3 Λ.primitive) = _
  exact (map_sub (curveCechOnePullback t F hF hs hcurve 3)
    (gamma F P) (cechDelta0 K F hF 3 Λ.primitive)).trans
    (congrArg (fun z : cechObj sC (VC).open_ 3 1 ↦
      pullbackGammaOf t F hF hs hcurve P - z)
      (curveCechPullback_coboundary t F hF hs hcurve 3 Λ.primitive).symm)

/-- The actual ambient closed lift pulled back to the curve Jacobian cover. -/
def closedPullbackGammaOf {P : MvPolynomial (Fin 6) K} (hP : P.IsHomogeneous 6)
    (Λ : ClosedCartierLift F hF P) : ClosedCechOne sC (VC) 3 where
  val := curveCechOnePullback t F hF hs hcurve 3 Λ.val
  cech_closed := by
    have hdd := LinearMap.congr_fun (cechDiff_comp_cechDiff sC (VC).open_ 3 0)
      (curveCechZeroPullback t F hF hs hcurve 3 Λ.primitive)
    change cechDiff sC (VC).open_ 3 1
      (cechDiff sC (VC).open_ 3 0 (curveCechZeroPullback t F hF hs hcurve 3 Λ.primitive)) = 0
      at hdd
    exact (congrArg (cechDiff sC (VC).open_ 3 1)
      (curveCechOnePullback_lift t F hF hs hcurve Λ)).trans
      ((map_sub (cechDiff sC (VC).open_ 3 1) _ _).trans
        ((congrArg₂ (fun x y : cechObj sC (VC).open_ 3 2 ↦ x - y)
          (pullbackGammaOf_closed t F hF hs hcurve P hP) hdd).trans (sub_self 0)))
  deRham_closed :=
    curveCechOnePullback_deRham_closed t F hF hs hcurve 3 Λ.val (Λ.deRham_closed hP)

def pullbackGammaClassOf (P : MvPolynomial (Fin 6) K) (hP : P.IsHomogeneous 6) :
    H_cech sC (VC) 3 1 :=
  (cechFormComplex sC (VC) 3).mkH 1 (pullbackGammaOf t F hF hs hcurve P)
    (pullbackGammaOf_closed t F hF hs hcurve P hP)

theorem closedPullbackGammaOf_toH_cech {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 6) (Λ : ClosedCartierLift F hF P) :
    (closedPullbackGammaOf t F hF hs hcurve hP Λ).toH_cech =
      pullbackGammaClassOf t F hF hs hcurve P hP := by
  apply ((cechFormComplex sC (VC) 3).mkH_eq_mkH_iff 1 _ _ _ _).mpr
  apply ((cechFormComplex sC (VC) 3).mem_boundaries_succ_iff 0 _).mpr
  refine ⟨-curveCechZeroPullback t F hF hs hcurve 3 Λ.primitive, ?_⟩
  change cechDiff sC (VC).open_ 3 0 (-curveCechZeroPullback t F hF hs hcurve 3 Λ.primitive) =
    curveCechOnePullback t F hF hs hcurve 3 Λ.val - pullbackGammaOf t F hF hs hcurve P
  exact (map_neg (cechDiff sC (VC).open_ 3 0)
    (curveCechZeroPullback t F hF hs hcurve 3 Λ.primitive)).trans
    ((congrArg (fun z : cechObj sC (VC).open_ 3 1 ↦
      z - pullbackGammaOf t F hF hs hcurve P)
      (curveCechOnePullback_lift t F hF hs hcurve Λ)).trans (sub_sub_first _ _)).symm

/-- An ordinary two-open representative of the corrected Čech cocycle. -/
def closedLiftTwoOpenRepresentative {P : MvPolynomial (Fin 6) K}
    (hP : P.IsHomogeneous 6) (Λ : ClosedCartierLift F hF P) :
    TwoOpenLift sC (Family.chartOpen t 0) (Family.chartOpen t 1) (VC).open_ 3
      (closedPullbackGammaOf t F hF hs hcurve hP Λ).val :=
  Classical.choice (exists_twoOpen_overlap_form sC
    (Family.chartOpen_isAffine t 0) (Family.chartOpen_isAffine t 1)
    (VC).open_ (VC).isAffine (VC).covers 3
    (closedPullbackGammaOf t F hF hs hcurve hP Λ).val
    (closedPullbackGammaOf t F hF hs hcurve hP Λ).cech_closed)

end CochainPullback

section ReducedCocycles

open QcrHodgeFrame

variable (p : ℕ) [Fact p.Prime]

theorem genericFModP_tau : tauPolynomial (GenericFieldModP p) (genericFModP p) =
    genericFModP p := by
  rw [genericFModP, tauPolynomial_map, tauPolynomial_universal]

theorem genericTwo_isUnit (h6 : (6 : ZMod p) ≠ 0) : IsUnit (2 : GenericFieldModP p) := by
  have hu : IsUnit (6 : GenericFieldModP p) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr h6).map (algebraMap (ZMod p) (GenericFieldModP p))
  have hm : (2 : GenericFieldModP p) * 3 = 6 := by norm_num
  exact isUnit_of_mul_isUnit_left (hm.symm ▸ hu)

/-- The unconditional ambient matrix on the exact generic coefficient field. -/
theorem exists_genericFModP_cartierMatrix (q : ℕ) (hq : p = 6 * q + 1) :
    ∃ (hs : SmoothWitness (genericFModP p))
      (hτ : tauPolynomial (GenericFieldModP p) (genericFModP p) = genericFModP p)
      (h2 : IsUnit (2 : GenericFieldModP p))
      (C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p)),
      HasCartierMatrix p (genericFModP p) (genericFModP_homogeneous p) hs hτ h2 C ∧
        IsUnit C.det := by
  simpa only [localizedToGenericModP_localizedF hq, genericFModP] using
    genericInvertibleCartierMatrix.exists_field p q hq

variable [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (h6 : (6 : ZMod p) ≠ 0)

local notation "Kp" => GenericFieldModP p
local notation "tp" => parametersModP p
local notation "VC" => curveJacobianCoverModP p h6

def pullbackGammaModP (a : Fin 33) : cechObj (curveToKModP p) (VC).open_ 3 1 :=
  pullbackGammaOf tp (genericFModP p) (genericFModP_homogeneous p)
    (genericFModP_smooth p h6) (genericFModP_mem_incidence p) (orbitPoly Kp (B6 a))

theorem pullbackGammaModP_closed (a : Fin 33) :
    cechDiff (curveToKModP p) (VC).open_ 3 1 (pullbackGammaModP p h6 a) = 0 :=
  pullbackGammaOf_closed tp (genericFModP p) (genericFModP_homogeneous p)
    (genericFModP_smooth p h6) (genericFModP_mem_incidence p) (orbitPoly Kp (B6 a))
    (numeratorSector_homogeneous _ (frameNumerator_sector a))

def pullbackGammaClassModP (a : Fin 33) : H_cech (curveToKModP p) (VC) 3 1 :=
  (cechFormComplex (curveToKModP p) (VC) 3).mkH 1 (pullbackGammaModP p h6 a)
    (pullbackGammaModP_closed p h6 a)

def ambientLiftModP (a : Fin 33) :
    ClosedCartierLift (genericFModP p) (genericFModP_homogeneous p) (orbitPoly Kp (B6 a)) :=
  Classical.choice (exists_closedCartierLift_frame p (genericFModP p)
    (genericFModP_homogeneous p) (genericFModP_smooth p h6) (genericFModP_tau p)
    (genericTwo_isUnit p h6) a)

def closedPullbackGammaModP (a : Fin 33) : ClosedCechOne (curveToKModP p) (VC) 3 :=
  closedPullbackGammaOf tp (genericFModP p) (genericFModP_homogeneous p)
    (genericFModP_smooth p h6) (genericFModP_mem_incidence p)
    (numeratorSector_homogeneous _ (frameNumerator_sector a)) (ambientLiftModP p h6 a)

theorem closedPullbackGammaModP_toH_cech (a : Fin 33) :
    (closedPullbackGammaModP p h6 a).toH_cech = pullbackGammaClassModP p h6 a :=
  closedPullbackGammaOf_toH_cech tp (genericFModP p) (genericFModP_homogeneous p)
    (genericFModP_smooth p h6) (genericFModP_mem_incidence p)
    (numeratorSector_homogeneous _ (frameNumerator_sector a)) (ambientLiftModP p h6 a)

/-- Two-open representatives of the pulled-back ambient closed lifts. -/
def twoOpenRepresentativeModP (a : Fin 33) :
    TwoOpenLift (curveToKModP p) (Family.chartOpen tp 0) (Family.chartOpen tp 1) (VC).open_ 3
      (closedPullbackGammaModP p h6 a).val :=
  closedLiftTwoOpenRepresentative tp (genericFModP p) (genericFModP_homogeneous p)
    (genericFModP_smooth p h6) (genericFModP_mem_incidence p)
    (numeratorSector_homogeneous _ (frameNumerator_sector a)) (ambientLiftModP p h6 a)

end ReducedCocycles

section GeometricTrace

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
variable (h6 : (6 : ZMod p) ≠ 0) (hgood : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)

local notation "tp" => parametersModP p
local notation "VC" => curveJacobianCoverModP p h6

/-- Curve trace of the actual pulled-back Griffiths class. -/
def geometricTraceModP (a : Fin 33) :
    deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2 :=
  curveTrace (curveToKModP p) (Family.chartOpen_isAffine tp 0)
    (Family.chartOpen_isAffine tp 1) (VC) 2 (ordinaryTwoOpenResidueModP p hgood)
    (pullbackGammaClassModP p h6 a)

theorem geometricTraceModP_closed (a : Fin 33) :
    deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 2
      (geometricTraceModP p h6 hgood a) = 0 :=
  pfaffianDeRhamModP_eq_zero p 3 le_rfl _

/-- The chosen corrected representative computes the same curve trace. -/
theorem geometricTraceModP_eq_overlapResidue (a : Fin 33) :
    geometricTraceModP p h6 hgood a =
      overlapResidueModP p (twoOpenRepresentativeModP p h6 a).θ₀inf := by
  let tr := curveTrace (curveToKModP p) (Family.chartOpen_isAffine tp 0)
    (Family.chartOpen_isAffine tp 1) (VC) 2 (ordinaryTwoOpenResidueModP p hgood)
  exact (congrArg tr (closedPullbackGammaModP_toH_cech p h6 a).symm).trans
    ((ordinaryTwoOpenResidueModP p hgood).mapH_mkH
      (Family.chartOpen_isAffine tp 0) (Family.chartOpen_isAffine tp 1) (VC)
      (closedPullbackGammaModP p h6 a).val (closedPullbackGammaModP p h6 a).cech_closed
      (twoOpenRepresentativeModP p h6 a))

/-- Frobenius base change of this ordinary overlap representative has the
Frobenius base change of its geometric trace as its twisted residue. -/
theorem geometricTraceModP_frobenius_residue (a : Fin 33) :
    twistedOverlapResidueModP p
      (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 a).θ₀inf) =
      frobeniusFormMap (GenericFieldModP p) p (PfaffianFieldModP p) 2
        (geometricTraceModP p h6 hgood a) :=
  (twistedOverlapResidueModP_baseChange p (twoOpenRepresentativeModP p h6 a).θ₀inf).trans
    (congrArg (frobeniusFormMap (GenericFieldModP p) p (PfaffianFieldModP p) 2)
      (geometricTraceModP_eq_overlapResidue p h6 hgood a).symm)

end GeometricTrace

end QcrCartierTheorem
