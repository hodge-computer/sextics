import Proposal.QcrHypersurfaceFinal
import Proposal.QcrGysinBT
import Proposal.QcrAlphaFrameResidue

/-!
# Chart comparison for the geometric Griffiths frame

The residue overlap cochain pulls back to the negative Griffiths cochain on the
incidence curve. One unit normalizes all thirty-three geometric frame classes.
-/

set_option autoImplicit false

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
