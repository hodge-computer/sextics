import Proposal.QcrCartierCurveModP
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Curve sections and Frobenius overlap maps

The chart identifications below use the actual two-chart incidence curve and
its coefficient algebra. They do not require a perfect coefficient field.
The module also proves top-degree vanishing on the finite étale generic fiber.
The projection-line Laurent expansion is constructed in arbitrary characteristic,
with polynomial regularity at zero and the coefficient bound at infinity.
Laurent regularity on the curve charts and the comparison with the concrete
spread coefficients remain to be established before constructing Cartier reductions.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierFinal

open QcrCartierCurveModP QcrCartierNonexact QcrTraceFormInstance QcrTraceForm
open QcrPfaffianFamily QcrPfaffianSeed QcrCurveIncidence QcrSymbols QcrCurveSmooth
open HodgeComputer.CechDeRham MvPolynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators TensorProduct

/-- For any open immersion `ι : Spec A ⟶ X` over `Spec K` and open `U = ι.opensRange`,
`Sec sX U` is canonically `K`-algebra isomorphic to `A`. -/
private def openImmersionSpecSecEquiv
    {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (U : X.Opens) (hU : U = ι.opensRange)
    (hstr : ι ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    A ≃ₐ[K] Sec sX U := by
  let iso : CommRingCat.of A ≅ Γ(X, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫
      IsOpenImmersion.ΓIsoTop ι ≪≫
      X.presheaf.mapIso (eqToIso hU).op
  refine AlgEquiv.ofRingEquiv (f := iso.commRingCatIsoToRingEquiv) fun k ↦ ?_
  have h1 : sX.appLE ⊤ U (le_preimage_top sX U) ≫
      X.presheaf.map (eqToHom hU.symm).op ≫
      (IsOpenImmersion.ΓIsoTop ι).inv = (ι ≫ sX).appTop := by
    simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
      eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom',
      Scheme.Hom.appLE_map_assoc]
    rw [Scheme.Hom.appLE_comp_appLE]
    rfl
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      sX.appLE ⊤ U (le_preimage_top sX U)) ≫ iso.inv =
      CommRingCat.ofHom (algebraMap K A) := by
    have hinv : iso.inv = X.presheaf.map (eqToHom hU.symm).op ≫
        (IsOpenImmersion.ΓIsoTop ι).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).hom := by
      simp [iso, Category.assoc]
    rw [hinv, Category.assoc, ← Category.assoc (sX.appLE ..)]
    have h1' : (sX.appLE ⊤ U (le_preimage_top sX U) ≫ X.presheaf.map (eqToHom hU.symm).op) ≫
        (IsOpenImmersion.ΓIsoTop ι).inv = (ι ≫ sX).appTop := by
      rw [Category.assoc, h1]
    rw [← Category.assoc (sX.appLE ⊤ U _ ≫ _), h1', hstr]
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K A))
    rw [← Iso.inv_comp_eq, ← Category.assoc] at hnat
    rw [← Category.assoc]
    exact hnat
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      sX.appLE ⊤ U (le_preimage_top sX U) =
      CommRingCat.ofHom (algebraMap K A) ≫ iso.hom := by
    rw [← h2, Category.assoc, iso.inv_hom_id, Category.comp_id]
  exact (congrArg (fun φ : CommRingCat.of K ⟶ Γ(X, U) ↦ φ.hom k) h3).symm

/-- Naturality of `openImmersionSpecSecEquiv` along `Spec f ≫ ιA = ιB`. -/
private lemma openImmersionSpecSecEquiv_res
    {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (ιB : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ιB]
    (UA UB : X.Opens) (hUA : UA = ιA.opensRange) (hUB : UB = ιB.opensRange)
    (hstrA : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hstrB : ιB ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (f : A →+* B) (hcomp : Spec.map (CommRingCat.ofHom f) ≫ ιA = ιB)
    (hle : UB ≤ UA) (a : A) :
    secRes sX hle (openImmersionSpecSecEquiv sX ιA UA hUA hstrA a) =
      openImmersionSpecSecEquiv sX ιB UB hUB hstrB (f a) := by
  let isoA : CommRingCat.of A ≅ Γ(X, UA) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫
      IsOpenImmersion.ΓIsoTop ιA ≪≫ X.presheaf.mapIso (eqToIso hUA).op
  let isoB : CommRingCat.of B ≅ Γ(X, UB) :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).symm ≪≫
      IsOpenImmersion.ΓIsoTop ιB ≪≫ X.presheaf.mapIso (eqToIso hUB).op
  suffices hsq : isoA.hom ≫ X.presheaf.map (homOfLE hle).op =
      CommRingCat.ofHom f ≫ isoB.hom by
    have hval := congrArg (fun φ : CommRingCat.of A ⟶ Γ(X, UB) ↦ φ.hom a) hsq
    exact hval
  rw [← cancel_epi isoA.inv, ← cancel_mono isoB.inv]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinvA : isoA.inv =
      ιA.appLE UA ⊤ (by rw [hUA, ← Scheme.Hom.image_top_eq_opensRange,
        Scheme.Hom.preimage_image_eq]) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom := by
    simp only [isoA, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
      IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
      Scheme.Hom.map_appLE_assoc]
  have hinvB : X.presheaf.map (homOfLE hle).op ≫ isoB.inv =
      ιB.appLE UA ⊤ (by
        rw [← hcomp, Scheme.Hom.comp_preimage, hUA, ← Scheme.Hom.image_top_eq_opensRange,
          Scheme.Hom.preimage_image_eq]
        exact le_preimage_top _ _) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom := by
    simp only [isoB, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, eqToHom_op,
      IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
      Scheme.Hom.map_appLE_assoc]
  rw [hinvB, hinvA, Category.assoc]
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)
  rw [← hnat, ← Category.assoc]
  congr 1
  have h' : (Spec.map (CommRingCat.ofHom f) ≫ ιA).appLE UA ⊤ (by
      rw [hcomp, ← hcomp, Scheme.Hom.comp_preimage, hUA, ← Scheme.Hom.image_top_eq_opensRange,
        Scheme.Hom.preimage_image_eq]
      exact le_preimage_top _ _) =
      ιB.appLE UA ⊤ (by
        rw [← hcomp, Scheme.Hom.comp_preimage, hUA, ← Scheme.Hom.image_top_eq_opensRange,
          Scheme.Hom.preimage_image_eq]
        exact le_preimage_top _ _) := by
    cases hcomp; rfl
  rw [← h']
  exact (Scheme.Hom.appLE_comp_appLE (f := Spec.map (CommRingCat.ofHom f)) (g := ιA)
    (U := UA) (V := ⊤) (W := ⊤)
    (by rw [hUA, ← Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_image_eq])
    (le_preimage_top _ _)).symm

section CurveSections

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable (t : Fin 42 → L)

instance chartProjectionTower (i : Fin 2) :
    IsScalarTower K (Polynomial L) (Family.AffineRing t i) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := Polynomial L)
    (A := Family.AffineRing t i) fun k ↦ by
    change Family.quotient t i (C (algebraMap K L k)) =
      Family.projection t i (Polynomial.C (algebraMap K L k))
    rw [Family.projection, Polynomial.aeval_C]
    rfl

/-- The two-chart curve with its structure map restricted to the base field. -/
def curveStructure : Family.curveScheme t ⟶ Spec (CommRingCat.of K) :=
  Family.structureMap t ≫ affineStructure K L

theorem chart_structure (i : Fin 2) :
    Family.chart t i ≫ curveStructure (K := K) t =
      affineStructure K (Family.AffineRing t i) := by
  rw [curveStructure, ← Category.assoc, Family.chart_structureMap, affineStructure_tower]

/-- The actual coordinate ring of either chart is its ring of sections over the base. -/
def chartSecEquiv (i : Fin 2) :
    Family.AffineRing t i ≃ₐ[K] Sec (curveStructure (K := K) t) (Family.chartOpen t i) :=
  openImmersionSpecSecEquiv (curveStructure t) (Family.chart t i) (Family.chartOpen t i)
    rfl (chart_structure t i)

/-- The overlap map in the gluing diagram. -/
def overlapChart : Family.overlapScheme t ⟶ Family.curveScheme t :=
  colimit.ι (Family.gluingDiagram t) none

instance : IsOpenImmersion (overlapChart t) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (Family.gluingDiagram t) none))

theorem inclusion_chart (i : Fin 2) :
    Family.inclusion t i ≫ Family.chart t i = overlapChart t :=
  colimit.w (Family.gluingDiagram t) (.init i)

theorem overlapChart_opensRange :
    (overlapChart t).opensRange = Family.chartOpen t 0 ⊓ Family.chartOpen t 1 := by
  apply Opens.ext
  ext x
  change (∃ z, overlapChart t z = x) ↔
    (∃ y₀, Family.chart t 0 y₀ = x) ∧ (∃ y₁, Family.chart t 1 y₁ = x)
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨Family.inclusion t 0 z, congrArg (fun f ↦ f z) (inclusion_chart t 0)⟩,
      ⟨Family.inclusion t 1 z, congrArg (fun f ↦ f z) (inclusion_chart t 1)⟩⟩
  · rintro ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩
    have he : colimit.ι (Family.gluingDiagram t) (some 0) y₀ =
        colimit.ι (Family.gluingDiagram t) (some 1) y₁ := hy₀.trans hy₁.symm
    obtain ⟨k, f₀, f₁, z, _, hz⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (Family.gluingDiagram t)).mp he
    cases f₀ with
    | id k => cases f₁
    | init i =>
      cases f₁ with
      | init j =>
        refine ⟨z, ?_⟩
        exact (congrArg (fun f ↦ f z) (inclusion_chart t 1)).symm.trans
          ((congrArg (Family.chart t 1) hz).trans hy₁)

theorem overlapChart_structure :
    overlapChart t ≫ curveStructure (K := K) t =
      affineStructure K (Family.OverlapRing t 0) := by
  rw [curveStructure, ← Category.assoc]
  have h : overlapChart t ≫ Family.structureMap t =
      affineStructure L (Family.OverlapRing t 0) :=
    colimit.ι_desc (Family.structureCocone t) none
  rw [h, affineStructure_tower]

/-- The overlap section ring, including its scalar structure. -/
def overlapSecEquiv : Family.OverlapRing t 0 ≃ₐ[K]
    Sec (curveStructure (K := K) t) (Family.chartOpen t 0 ⊓ Family.chartOpen t 1) :=
  openImmersionSpecSecEquiv (curveStructure t) (overlapChart t)
    (Family.chartOpen t 0 ⊓ Family.chartOpen t 1) (overlapChart_opensRange t).symm
    (overlapChart_structure t)

theorem overlapSecEquiv_res0 (a : Family.AffineRing t 0) :
    secRes (curveStructure (K := K) t) inf_le_left (chartSecEquiv t 0 a) =
      overlapSecEquiv t (Family.localize t 0 a) :=
  openImmersionSpecSecEquiv_res (curveStructure t) (Family.chart t 0) (overlapChart t)
    _ _ rfl (overlapChart_opensRange t).symm (chart_structure t 0)
    (overlapChart_structure t) (Family.localize t 0) (inclusion_chart t 0) inf_le_left a

theorem overlapSecEquiv_res1 (a : Family.AffineRing t 1) :
    secRes (curveStructure (K := K) t) inf_le_right (chartSecEquiv t 1 a) =
      overlapSecEquiv t (Family.overlapRight t a) := by
  apply openImmersionSpecSecEquiv_res (curveStructure t) (Family.chart t 1) (overlapChart t)
    _ _ rfl (overlapChart_opensRange t).symm (chart_structure t 1)
    (overlapChart_structure t) (Family.overlapRight t).toRingHom _ inf_le_right a
  rw [Family.spec_overlapRight]
  exact inclusion_chart t 1

end CurveSections

section ReducedGenericMap

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

omit [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] in
theorem curveAffineToFiberModP_coordinate_isUnit :
    IsUnit (curveAffineToFiberModP p (Family.coordinate (parametersModP p) 0)) := by
  rw [curveAffineToFiberModP_coordinate]
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  exact fun h ↦ Polynomial.X_ne_zero (IsFractionRing.injective
    (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p))
    (h.trans (map_zero _).symm))

/-- The overlap maps to the actual generic fiber by inverting its projection coordinate. -/
def overlapToFiberModP : Family.OverlapRing (parametersModP p) 0 →ₐ[GenericFieldModP p]
    CurveFiberModP p :=
  IsLocalization.Away.liftAlgHom (Family.coordinate (parametersModP p) 0)
    (f := (curveAffineToFiberModP p).restrictScalars (GenericFieldModP p))
    (curveAffineToFiberModP_coordinate_isUnit p)

theorem overlapToFiberModP_localize (a : Family.AffineRing (parametersModP p) 0) :
    overlapToFiberModP p (Family.localize (parametersModP p) 0 a) =
      curveAffineToFiberModP p a :=
  IsLocalization.Away.lift_eq (Family.coordinate (parametersModP p) 0)
    (g := (curveAffineToFiberModP p).toRingHom)
    (S := Family.OverlapRing (parametersModP p) 0)
    (curveAffineToFiberModP_coordinate_isUnit p) a

/-- The generic map on the overlap's section ring, with all base-field maps fixed. -/
def genericFiberMapModP :
    Sec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1)
        →ₐ[GenericFieldModP p] CurveFiberModP p :=
  (overlapToFiberModP p).comp (overlapSecEquiv (K := GenericFieldModP p)
    (parametersModP p)).symm.toAlgHom

theorem genericFiberMapModP_chart0 (a : Family.AffineRing (parametersModP p) 0) :
    genericFiberMapModP p (secRes (curveToKModP p) inf_le_left
      (chartSecEquiv (K := GenericFieldModP p) (parametersModP p) 0 a)) =
        curveAffineToFiberModP p a := by
  change overlapToFiberModP p ((overlapSecEquiv (K := GenericFieldModP p)
    (parametersModP p)).symm (secRes (curveStructure (K := GenericFieldModP p)
      (parametersModP p)) inf_le_left (chartSecEquiv (parametersModP p) 0 a))) = _
  rw [overlapSecEquiv_res0, AlgEquiv.symm_apply_apply, overlapToFiberModP_localize]

theorem genericFiberMapModP_chart1 (a : Family.AffineRing (parametersModP p) 1) :
    genericFiberMapModP p (secRes (curveToKModP p) inf_le_right
      (chartSecEquiv (K := GenericFieldModP p) (parametersModP p) 1 a)) =
        overlapToFiberModP p (Family.overlapRight (parametersModP p) a) := by
  change overlapToFiberModP p ((overlapSecEquiv (K := GenericFieldModP p)
    (parametersModP p)).symm (secRes (curveStructure (K := GenericFieldModP p)
      (parametersModP p)) inf_le_right (chartSecEquiv (parametersModP p) 1 a))) = _
  rw [overlapSecEquiv_res1, AlgEquiv.symm_apply_apply]

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

/-- Differential trace of an actual overlap section into the rational projection line. -/
def overlapDifferentialTraceModP (r : ℕ) :
    deRhamSec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) r
        →ₗ[GenericFieldModP p] deRhamModule (GenericFieldModP p)
          (RatFunc (PfaffianFieldModP p)) r :=
  ((finiteAlgebraDiffTrace (GenericFieldModP p) (RatFunc (PfaffianFieldModP p))
    (CurveFiberModP p) r).restrictScalars (GenericFieldModP p)).comp
      (deRhamMap (genericFiberMapModP p) r)

theorem overlapDifferentialTraceModP_diff (r : ℕ)
    (ω : deRhamSec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) r) :
    deRhamDiff (GenericFieldModP p) (RatFunc (PfaffianFieldModP p)) r
      (overlapDifferentialTraceModP p r ω) =
      overlapDifferentialTraceModP p (r + 1)
        (deRhamDiff (GenericFieldModP p) _ r ω) := by
  change deRhamDiff _ _ r (finiteAlgebraDiffTrace _ _ _ r
    (deRhamMap (genericFiberMapModP p) r ω)) = _
  rw [finiteAlgebraDiffTrace_diff, ← deRhamMap_diff]
  rfl

end ReducedGenericMap

section GenericFiberTopDegree

variable (K L : Type) [CommRing K] [Field L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))

/-- The two parameter differentials together with the projection differential
generate differentials on the rational projection line. -/
def rationalLineKaehlerGens : Fin 3 → KaehlerDifferential K (RatFunc L) :=
  Fin.append (fun j ↦ KaehlerDifferential.map K K L (RatFunc L) (b j))
    (fun _ : Fin 1 ↦ KaehlerDifferential.D K (RatFunc L)
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X))

theorem rationalLineKaehlerGens_span :
    Submodule.span (RatFunc L) (Set.range (rationalLineKaehlerGens K L b)) = ⊤ := by
  classical
  let T := Submodule.span (RatFunc L) (Set.range (rationalLineKaehlerGens K L b))
  have hc (a : L) : KaehlerDifferential.D K (RatFunc L)
      (algebraMap (Polynomial L) (RatFunc L) (Polynomial.C a)) ∈ T := by
    have hm (ω : KaehlerDifferential K L) :
        KaehlerDifferential.map K K L (RatFunc L) ω ∈ T := by
      rw [← b.sum_repr ω, map_sum]
      apply T.sum_mem
      intro j _
      rw [map_smul]
      apply (T.restrictScalars L).smul_mem
      exact Submodule.subset_span ⟨Fin.castAdd 1 j, Fin.append_left _ _ j⟩
    have h := hm (KaehlerDifferential.D K L a)
    rw [KaehlerDifferential.map_D] at h
    simpa only [IsScalarTower.algebraMap_apply L (Polynomial L) (RatFunc L),
      Polynomial.algebraMap_eq] using h
  have ht : KaehlerDifferential.D K (RatFunc L)
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ∈ T :=
    Submodule.subset_span ⟨Fin.natAdd 2 (0 : Fin 1), Fin.append_right _ _ 0⟩
  have hpoly (P : Polynomial L) : KaehlerDifferential.D K (RatFunc L)
      (algebraMap (Polynomial L) (RatFunc L) P) ∈ T := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact T.add_mem hP hQ
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz]
      refine T.add_mem (T.smul_mem _ ?_) (T.smul_mem _ (hc a))
      rw [Derivation.leibniz_pow]
      exact T.nsmul_mem (T.smul_mem _ ht) n
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation K (RatFunc L)]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial L) x
  rw [Derivation.leibniz_div]
  exact T.smul_mem _ (T.sub_mem (T.smul_mem _ (hpoly f)) (T.smul_mem _ (hpoly g)))

include b in
theorem rationalLineDeRham_subsingleton (r : ℕ) (hr : 3 < r) :
    Subsingleton (deRhamModule K (RatFunc L) r) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (rationalLineKaehlerGens K L b)
    (rationalLineKaehlerGens_span K L b) r (by simpa only [Nat.card_fin] using hr)

end GenericFiberTopDegree

section ReducedFiberTopDegree

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

/-- Top-degree vanishing on the whole finite étale generic fiber, without
choosing one of its field components. -/
theorem curveFiberDeRhamModP_subsingleton
    [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
    (r : ℕ) (hr : 3 < r) :
    Subsingleton (deRhamModule (GenericFieldModP p) (CurveFiberModP p) r) := by
  let := rationalLineDeRham_subsingleton (GenericFieldModP p)
    (PfaffianFieldModP p) (pfaffianKaehlerBasisModP p) r hr
  exact (deRhamModuleBaseChange (GenericFieldModP p) (RatFunc (PfaffianFieldModP p))
    (CurveFiberModP p) r).symm.injective.subsingleton

theorem curveFiberThreeForm_closed
    [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
    (ω : deRhamModule (GenericFieldModP p) (CurveFiberModP p) 3) :
    deRhamDiff (GenericFieldModP p) (CurveFiberModP p) 3 ω = 0 := by
  let := curveFiberDeRhamModP_subsingleton p 4 (by decide)
  exact Subsingleton.elim _ _

end ReducedFiberTopDegree

section TwistedOverlap

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]

/-- Scalar towers remain compatible after relative Frobenius base change. -/
instance frobeniusExtensionTower (L A B : Type) [CommRing L] [CommRing A] [CommRing B]
    [Algebra R L] [Algebra R A] [Algebra R B]
    [Algebra L A] [Algebra L B] [Algebra A B]
    [IsScalarTower R L A] [IsScalarTower R L B] [IsScalarTower R A B]
    [IsScalarTower L A B] :
    IsScalarTower (FrobTwist R p L) (FrobTwist R p A) (FrobTwist R p B) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change FrobTwist.map (IsScalarTower.toAlgHom R L B) x =
    FrobTwist.map (IsScalarTower.toAlgHom R A B)
      (FrobTwist.map (IsScalarTower.toAlgHom R L A) x)
  rw [← AlgHom.comp_apply, ← FrobTwist.map_comp]
  apply congrArg (fun f : L →ₐ[R] B ↦ FrobTwist.map f x)
  exact AlgHom.ext fun a ↦ IsScalarTower.algebraMap_apply L A B a

variable (L : Type) [CommRing L] [Algebra R L] (t : Fin 42 → L) (i : Fin 2)

theorem curveAffineFrobeniusEquiv_coordinate :
    letI := FrobTwist.leftAlgebra R p L
    curveAffineFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p (Family.AffineRing t i) (Family.coordinate t i)) =
        Family.coordinate (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i := by
  let := FrobTwist.leftAlgebra R p L
  rw [Family.coordinate, curveAffineFrobeniusEquiv_includeLeft,
    Family.map_projectionForms]
  rfl

/-- The Frobenius-twisted overlap is the overlap of the twisted incidence
charts, over the actual tensor-twisted coefficient ring. -/
def curveOverlapFrobeniusEquiv :
    letI := FrobTwist.leftAlgebra R p L
    FrobTwist R p (Family.OverlapRing t i) ≃ₐ[FrobTwist R p L]
      Family.OverlapRing (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i := by
  letI := FrobTwist.leftAlgebra R p L
  letI := FrobTwist.leftAlgebra R p (Family.AffineRing t i)
  let e := curveAffineFrobeniusEquiv R p L t i
  let f := frobeniusLocalizationEquiv R p (Family.AffineRing t i) (Family.coordinate t i)
  let g := IsLocalization.algEquivOfAlgEquiv
    (Localization.Away (algebraMap (Family.AffineRing t i)
      (FrobTwist R p (Family.AffineRing t i)) (Family.coordinate t i)))
    (Family.OverlapRing (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i) e
    (show Submonoid.map e (Submonoid.powers (algebraMap (Family.AffineRing t i)
      (FrobTwist R p (Family.AffineRing t i)) (Family.coordinate t i))) =
        Submonoid.powers (Family.coordinate
          (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i) by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (curveAffineFrobeniusEquiv_coordinate R p L t i))
  exact (f.restrictScalars (FrobTwist R p L)).trans g

theorem curveOverlapFrobeniusEquiv_localize (a : Family.AffineRing t i) :
    letI := FrobTwist.leftAlgebra R p L
    curveOverlapFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p (Family.OverlapRing t i) (Family.localize t i a)) =
        Family.localize (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i
          (curveAffineFrobeniusEquiv R p L t i
            (FrobTwist.includeLeft R p (Family.AffineRing t i) a)) := by
  let := FrobTwist.leftAlgebra R p L
  let := FrobTwist.leftAlgebra R p (Family.AffineRing t i)
  have hf : frobeniusLocalizationEquiv R p (Family.AffineRing t i)
      (Family.coordinate t i)
      (FrobTwist.includeLeft R p (Family.OverlapRing t i) (Family.localize t i a)) =
        algebraMap (FrobTwist R p (Family.AffineRing t i))
          (Localization.Away (algebraMap (Family.AffineRing t i)
            (FrobTwist R p (Family.AffineRing t i)) (Family.coordinate t i)))
          (FrobTwist.includeLeft R p (Family.AffineRing t i) a) :=
    (frobeniusLocalizationEquiv R p (Family.AffineRing t i)
      (Family.coordinate t i)).commutes (FrobTwist.includeLeft R p (Family.AffineRing t i) a)
  dsimp only [curveOverlapFrobeniusEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
  rw [hf, IsLocalization.algEquivOfAlgEquiv_eq]
  rfl

theorem curveOverlapFrobeniusEquiv_inverse :
    letI := FrobTwist.leftAlgebra R p L
    curveOverlapFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p (Family.OverlapRing t i) (Family.inverse t i)) =
        Family.inverse (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i := by
  let := FrobTwist.leftAlgebra R p L
  let t' := fun j ↦ algebraMap L (FrobTwist R p L) (t j)
  let e := (curveOverlapFrobeniusEquiv R p L t i).toRingHom.comp
    (FrobTwist.includeLeft R p (Family.OverlapRing t i))
  have h := congrArg e (Family.coordinate_mul_inverse t i)
  rw [map_mul, map_one] at h
  have hc : e (Family.localize t i (Family.coordinate t i)) =
      Family.localize t' i (Family.coordinate t' i) := by
    change curveOverlapFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p _ (Family.localize t i (Family.coordinate t i))) = _
    rw [curveOverlapFrobeniusEquiv_localize, curveAffineFrobeniusEquiv_coordinate]
  rw [hc] at h
  change e (Family.inverse t i) = Family.inverse t' i
  calc
    e (Family.inverse t i) =
        (Family.inverse t' i * Family.localize t' i (Family.coordinate t' i)) *
          e (Family.inverse t i) := by rw [mul_comm (Family.inverse t' i),
            Family.coordinate_mul_inverse, one_mul]
    _ = Family.inverse t' i := by rw [mul_assoc, h, mul_one]

theorem curveOverlapFrobeniusEquiv_polynomial (P : MvPolynomial (Fin 6) L) :
    letI := FrobTwist.leftAlgebra R p L
    curveOverlapFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p (Family.OverlapRing t i) (Family.overlapPolynomial t i P)) =
        Family.overlapPolynomial (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i
          (MvPolynomial.map (algebraMap L (FrobTwist R p L)) P) := by
  let := FrobTwist.leftAlgebra R p L
  change curveOverlapFrobeniusEquiv R p L t i
    (FrobTwist.includeLeft R p _ (Family.localize t i (Family.quotient t i P))) = _
  rw [curveOverlapFrobeniusEquiv_localize, curveAffineFrobeniusEquiv_includeLeft]
  rfl

theorem curveOverlapFrobeniusEquiv_scale (P : MvPolynomial (Fin 6) L) :
    letI := FrobTwist.leftAlgebra R p L
    curveOverlapFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p (Family.OverlapRing t i) (Family.scale t i P)) =
        Family.scale (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i
          (MvPolynomial.map (algebraMap L (FrobTwist R p L)) P) := by
  let := FrobTwist.leftAlgebra R p L
  let t' := fun j ↦ algebraMap L (FrobTwist R p L) (t j)
  let e := (curveOverlapFrobeniusEquiv R p L t i).toRingHom.comp
    (FrobTwist.includeLeft R p (Family.OverlapRing t i))
  have he : e.comp (Family.scale t i).toRingHom =
      (Family.scale t' i).toRingHom.comp (MvPolynomial.map (algebraMap L (FrobTwist R p L))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change e (Family.scale t i (C a)) = Family.scale t' i
        (MvPolynomial.map (algebraMap L (FrobTwist R p L)) (C a))
      rw [map_C, Family.scale, aeval_C, Family.scale, aeval_C]
      change curveOverlapFrobeniusEquiv R p L t i
        (algebraMap (FrobTwist R p L) (FrobTwist R p (Family.OverlapRing t i))
          (FrobTwist.includeLeft R p L a)) = _
      exact (curveOverlapFrobeniusEquiv R p L t i).commutes _
    · intro j
      change e (Family.scale t i (X j)) = Family.scale t' i
        (MvPolynomial.map (algebraMap L (FrobTwist R p L)) (X j))
      rw [map_X, Family.scale, aeval_X, Family.scale, aeval_X, map_mul]
      change curveOverlapFrobeniusEquiv R p L t i
        (FrobTwist.includeLeft R p _ (Family.inverse t i)) *
          curveOverlapFrobeniusEquiv R p L t i
            (FrobTwist.includeLeft R p _ (Family.overlapPolynomial t i (X j))) = _
      rw [curveOverlapFrobeniusEquiv_inverse, curveOverlapFrobeniusEquiv_polynomial, map_X]
  exact RingHom.congr_fun he P

/-- Frobenius base change respects the rescaling map from the other chart. -/
theorem curveOverlapFrobeniusEquiv_changeChart (a : Family.AffineRing t (oppositeChart i)) :
    letI := FrobTwist.leftAlgebra R p L
    curveOverlapFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p (Family.OverlapRing t i) (Family.changeChart t i a)) =
        Family.changeChart (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i
          (curveAffineFrobeniusEquiv R p L t (oppositeChart i)
            (FrobTwist.includeLeft R p (Family.AffineRing t (oppositeChart i)) a)) := by
  let := FrobTwist.leftAlgebra R p L
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  change curveOverlapFrobeniusEquiv R p L t i
    (FrobTwist.includeLeft R p _
      (Family.changeChart t i (Family.quotient t (oppositeChart i) P))) =
    Family.changeChart (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i
      (curveAffineFrobeniusEquiv R p L t (oppositeChart i)
        (FrobTwist.includeLeft R p _ (Family.quotient t (oppositeChart i) P)))
  rw [Family.changeChart_quotient, curveOverlapFrobeniusEquiv_scale,
    curveAffineFrobeniusEquiv_includeLeft, Family.changeChart_quotient]

end TwistedOverlap

section TwistedReducedGenericMap

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

/-- Parameters of the actual relative Frobenius base change. -/
def parametersFrobModP : Fin 42 → FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p) :=
  fun j ↦ FrobTwist.includeLeft (GenericFieldModP p) p (PfaffianFieldModP p)
    (parametersModP p j)

def curveToKFrobModP : Family.curveScheme (parametersFrobModP p) ⟶
    Spec (CommRingCat.of (GenericFieldModP p)) :=
  curveStructure (K := GenericFieldModP p) (parametersFrobModP p)

/-- Generic-fiber map on the twisted overlap, obtained by base change of
the ordinary map and the verified overlap equivalence. -/
def twistedOverlapToFiberModP : Family.OverlapRing (parametersFrobModP p) 0
    →ₐ[GenericFieldModP p] FrobTwist (GenericFieldModP p) p (CurveFiberModP p) := by
  letI := FrobTwist.leftAlgebra (GenericFieldModP p) p (PfaffianFieldModP p)
  exact (FrobTwist.map (overlapToFiberModP p)).comp
    ((curveOverlapFrobeniusEquiv (GenericFieldModP p) p (PfaffianFieldModP p)
      (parametersModP p) 0).symm.restrictScalars (GenericFieldModP p)).toAlgHom

theorem twistedOverlapToFiberModP_baseChange
    (a : Family.OverlapRing (parametersModP p) 0) :
    letI := FrobTwist.leftAlgebra (GenericFieldModP p) p (PfaffianFieldModP p)
    twistedOverlapToFiberModP p
      (curveOverlapFrobeniusEquiv (GenericFieldModP p) p (PfaffianFieldModP p)
        (parametersModP p) 0
        (FrobTwist.includeLeft (GenericFieldModP p) p _ a)) =
      FrobTwist.includeLeft (GenericFieldModP p) p (CurveFiberModP p)
        (overlapToFiberModP p a) := by
  let := FrobTwist.leftAlgebra (GenericFieldModP p) p (PfaffianFieldModP p)
  change FrobTwist.map (overlapToFiberModP p)
    ((curveOverlapFrobeniusEquiv (GenericFieldModP p) p (PfaffianFieldModP p)
      (parametersModP p) 0).symm (_)) = _
  rw [AlgEquiv.symm_apply_apply]
  exact FrobTwist.map_tmul (overlapToFiberModP p) a 1

def twistedGenericFiberMapModP :
    Sec (curveToKFrobModP p)
      (Family.chartOpen (parametersFrobModP p) 0 ⊓ Family.chartOpen (parametersFrobModP p) 1)
        →ₐ[GenericFieldModP p] FrobTwist (GenericFieldModP p) p (CurveFiberModP p) :=
  (twistedOverlapToFiberModP p).comp (overlapSecEquiv (K := GenericFieldModP p)
    (parametersFrobModP p)).symm.toAlgHom

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

/-- Differential trace of a section on the actual twisted curve overlap. -/
def twistedOverlapDifferentialTraceModP (r : ℕ) :
    deRhamSec (curveToKFrobModP p)
      (Family.chartOpen (parametersFrobModP p) 0 ⊓ Family.chartOpen (parametersFrobModP p) 1) r
        →ₗ[GenericFieldModP p] deRhamModule (GenericFieldModP p)
          (FrobTwist (GenericFieldModP p) p (RatFunc (PfaffianFieldModP p))) r :=
  ((finiteAlgebraDiffTrace (GenericFieldModP p)
    (FrobTwist (GenericFieldModP p) p (RatFunc (PfaffianFieldModP p)))
    (FrobTwist (GenericFieldModP p) p (CurveFiberModP p)) r).restrictScalars
      (GenericFieldModP p)).comp (deRhamMap (twistedGenericFiberMapModP p) r)

end TwistedReducedGenericMap

section ProjectionDifferentials

variable (K L : Type) [CommRing K] [CommRing L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))

/-- Extend a parameter derivation coefficientwise, keeping the projection coordinate fixed. -/
def projectionCoefficientDerivation (j : Fin 2) :
    Derivation K (Polynomial L) (Polynomial L) :=
  PolynomialModule.equivPolynomialSelf.toLinearMap.compDer
    ((b.coord j).compDer (KaehlerDifferential.D K L)).mapCoeffs

theorem projectionCoefficientDerivation_C (j : Fin 2) (a : L) :
    projectionCoefficientDerivation K L b j (Polynomial.C a) =
      Polynomial.C (b.coord j (KaehlerDifferential.D K L a)) := by
  simp [projectionCoefficientDerivation]

theorem projectionCoefficientDerivation_X (j : Fin 2) :
    projectionCoefficientDerivation K L b j Polynomial.X = 0 := by
  simp [projectionCoefficientDerivation]

theorem projectionCoefficientDerivation_lift_map (j : Fin 2)
    (ω : KaehlerDifferential K L) :
    (projectionCoefficientDerivation K L b j).liftKaehlerDifferential
      (KaehlerDifferential.map K K L (Polynomial L) ω) = Polynomial.C (b.coord j ω) := by
  have hω : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D K L)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact projectionCoefficientDerivation_C K L b j a
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, LinearMap.map_smul_of_tower, hx, map_smul, smul_eq_mul, map_mul]
    exact Algebra.smul_def _ _

def projectionVariableDerivation : Derivation K (Polynomial L) (Polynomial L) :=
  Polynomial.derivative'.restrictScalars K

theorem projectionVariableDerivation_X :
    projectionVariableDerivation K L Polynomial.X = 1 :=
  Polynomial.derivative_X

theorem projectionVariableDerivation_lift_map (ω : KaehlerDifferential K L) :
    (projectionVariableDerivation K L).liftKaehlerDifferential
      (KaehlerDifferential.map K K L (Polynomial L) ω) = 0 := by
  have hω : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D K L)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact Polynomial.derivative_C
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, LinearMap.map_smul_of_tower, hx, smul_zero]

/-- Ordered parameter differentials followed by the projection differential. -/
def projectionKaehlerGens : Fin 3 → KaehlerDifferential K (Polynomial L) :=
  Fin.append (fun j ↦ KaehlerDifferential.map K K L (Polynomial L) (b j))
    (fun _ : Fin 1 ↦ KaehlerDifferential.D K (Polynomial L) Polynomial.X)

def projectionCoordinateDerivation :
    Fin 3 → Derivation K (Polynomial L) (Polynomial L) :=
  ![projectionCoefficientDerivation K L b 0,
    projectionCoefficientDerivation K L b 1, projectionVariableDerivation K L]

theorem projectionCoordinateDerivation_dual (i j : Fin 3) :
    (projectionCoordinateDerivation K L b i).liftKaehlerDifferential
      (projectionKaehlerGens K L b j) = if j = i then 1 else 0 := by
  have hg : projectionKaehlerGens K L b =
      ![KaehlerDifferential.map K K L (Polynomial L) (b 0),
        KaehlerDifferential.map K K L (Polynomial L) (b 1),
        KaehlerDifferential.D K (Polynomial L) Polynomial.X] := by
    funext k
    fin_cases k <;> rfl
  rw [hg]
  fin_cases i <;> fin_cases j <;>
    simp [projectionCoordinateDerivation,
      projectionCoefficientDerivation_lift_map, projectionVariableDerivation_lift_map,
      Derivation.liftKaehlerDifferential_comp_D, projectionCoefficientDerivation_X,
      projectionVariableDerivation_X]

theorem projectionKaehlerGens_linearIndependent :
    LinearIndependent (Polynomial L) (projectionKaehlerGens K L b) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (projectionCoordinateDerivation K L b i).liftKaehlerDifferential hc
  simpa only [map_sum, map_smul, projectionCoordinateDerivation_dual,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, map_zero] using h

theorem projectionKaehlerGens_span :
    ⊤ ≤ Submodule.span (Polynomial L) (Set.range (projectionKaehlerGens K L b)) := by
  let T := Submodule.span (Polynomial L) (Set.range (projectionKaehlerGens K L b))
  have hc (a : L) : KaehlerDifferential.D K (Polynomial L) (Polynomial.C a) ∈ T := by
    have hm (ω : KaehlerDifferential K L) :
        KaehlerDifferential.map K K L (Polynomial L) ω ∈ T := by
      rw [← b.sum_repr ω, map_sum]
      apply T.sum_mem
      intro j _
      rw [map_smul]
      apply (T.restrictScalars L).smul_mem
      exact Submodule.subset_span ⟨Fin.castAdd 1 j, Fin.append_left _ _ j⟩
    simpa only [KaehlerDifferential.map_D, Polynomial.algebraMap_eq] using
      hm (KaehlerDifferential.D K L a)
  have ht : KaehlerDifferential.D K (Polynomial L) Polynomial.X ∈ T :=
    Submodule.subset_span ⟨Fin.natAdd 2 (0 : Fin 1), Fin.append_right _ _ 0⟩
  rw [← KaehlerDifferential.span_range_derivation K (Polynomial L)]
  apply Submodule.span_le.mpr
  rintro _ ⟨P, rfl⟩
  change KaehlerDifferential.D K (Polynomial L) P ∈ T
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact T.add_mem hP hQ
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz]
    refine T.add_mem (T.smul_mem _ ?_) (T.smul_mem _ (hc a))
    rw [Derivation.leibniz_pow]
    exact T.nsmul_mem (T.smul_mem _ ht) n

/-- The parameter basis extends to the projection line in every characteristic. -/
def projectionKaehlerBasis :
    Module.Basis (Fin 3) (Polynomial L) (KaehlerDifferential K (Polynomial L)) :=
  Module.Basis.mk (projectionKaehlerGens_linearIndependent K L b)
    (projectionKaehlerGens_span K L b)

def projectionTopCoord : deRhamModule K (Polynomial L) 3 →ₗ[Polynomial L] Polynomial L :=
  ((projectionKaehlerBasis K L b).exteriorPower 3).coord polyTopIdx

end ProjectionDifferentials

section ProjectionLaurentExpansion

variable (K L : Type) [CommRing K] [Field L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))

def projectionRatFuncFormEquiv (r : ℕ) :
    RatFunc L ⊗[Polynomial L] deRhamModule K (Polynomial L) r ≃ₗ[RatFunc L]
      deRhamModule K (RatFunc L) r := by
  let : Algebra.FormallyEtale (Polynomial L) (RatFunc L) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial L))
  exact deRhamModuleBaseChange K (Polynomial L) (RatFunc L) r

def projectionRatFuncTopCoord : deRhamModule K (RatFunc L) 3 →ₗ[RatFunc L] RatFunc L :=
  ((Algebra.linearMap (Polynomial L) (RatFunc L)).liftBaseChange (RatFunc L)).comp
    (((projectionTopCoord K L b).baseChange (RatFunc L)).comp
      (projectionRatFuncFormEquiv K L 3).symm.toLinearMap)

theorem projectionRatFuncTopCoord_map_poly (ω : deRhamModule K (Polynomial L) 3) :
    projectionRatFuncTopCoord K L b
      (deRhamMap (IsScalarTower.toAlgHom K (Polynomial L) (RatFunc L)) 3 ω) =
        algebraMap (Polynomial L) (RatFunc L) (projectionTopCoord K L b ω) := by
  have hbc : projectionRatFuncFormEquiv K L 3 (1 ⊗ₜ[Polynomial L] ω) =
      deRhamMap (IsScalarTower.toAlgHom K (Polynomial L) (RatFunc L)) 3 ω := by
    let : Algebra.FormallyEtale (Polynomial L) (RatFunc L) :=
      Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial L))
    simpa [projectionRatFuncFormEquiv, one_smul] using
      deRhamModuleBaseChange_tmul K (Polynomial L) (RatFunc L) 3 1 ω
  rw [← hbc]
  simp only [projectionRatFuncTopCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
    Algebra.linearMap_apply, one_smul]

/-- Laurent expansion of rational functions, independent of characteristic. -/
def projectionRatFuncToLaurent : RatFunc L →+* LaurentSeries L :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial L))
    (g := (HahnSeries.ofPowerSeries ℤ L).comp Polynomial.coeToPowerSeries.ringHom)
    (fun y ↦ IsUnit.mk0 (G₀ := LaurentSeries L) _ fun h0 ↦ by
      have h1 : HahnSeries.ofPowerSeries ℤ L ((y : Polynomial L) : PowerSeries L) =
          HahnSeries.ofPowerSeries ℤ L 0 := by
        rw [map_zero]
        exact h0
      have hp : (y : Polynomial L) = 0 :=
        Polynomial.coe_inj.mp (HahnSeries.ofPowerSeries_injective h1)
      exact nonZeroDivisors.ne_zero y.2 hp)

theorem projectionRatFuncToLaurent_poly (P : Polynomial L) :
    projectionRatFuncToLaurent L (algebraMap (Polynomial L) (RatFunc L) P) =
      HahnSeries.ofPowerSeries ℤ L (P : PowerSeries L) := by
  unfold projectionRatFuncToLaurent
  exact IsLocalization.lift_eq _ P

theorem projectionRatFuncToLaurent_constant (a : L) :
    projectionRatFuncToLaurent L (algebraMap L (RatFunc L) a) = HahnSeries.C a := by
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) (RatFunc L)]
  change projectionRatFuncToLaurent L
    (algebraMap (Polynomial L) (RatFunc L) (Polynomial.C a)) = _
  rw [projectionRatFuncToLaurent_poly]
  ext n
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ k => simp
  | negSucc m =>
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    · simp [HahnSeries.C_apply]
    · rintro ⟨k, _, hk⟩
      change (k : ℤ) = Int.negSucc m at hk
      omega

def projectionLaurentCoefficient (n : ℤ) : RatFunc L →ₗ[K] L where
  toFun f := (projectionRatFuncToLaurent L f).coeff n
  map_add' f g := by simp
  map_smul' k f := by
    rw [Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K L (RatFunc L),
      projectionRatFuncToLaurent_constant, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul]
    exact (Algebra.smul_def k _).symm

theorem projectionLaurentCoefficient_polynomial (P : Polynomial L) (n : ℤ) (hn : n < 0) :
    projectionLaurentCoefficient K L n
      (algebraMap (Polynomial L) (RatFunc L) P) = 0 := by
  change (projectionRatFuncToLaurent L
    (algebraMap (Polynomial L) (RatFunc L) P)).coeff n = 0
  rw [projectionRatFuncToLaurent_poly]
  cases n with
  | ofNat m => exact absurd hn (not_lt.mpr (Int.natCast_nonneg m))
  | negSucc m =>
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    rintro ⟨k, _, hk⟩
    change (k : ℤ) = Int.negSucc m at hk
    omega

theorem projectionRatFuncToLaurent_X_inv :
    projectionRatFuncToLaurent L
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ =
        HahnSeries.single (-1 : ℤ) (1 : L) := by
  have ht : algebraMap (Polynomial L) (RatFunc L) Polynomial.X ≠ 0 := by
    exact fun h ↦ Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial L)
      (RatFunc L) (h.trans (map_zero _).symm))
  have hmul : projectionRatFuncToLaurent L
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) *
        projectionRatFuncToLaurent L
          (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  have h := congrArg (HahnSeries.single (-1 : ℤ) (1 : L) * ·) hmul
  rw [mul_one, ← mul_assoc, projectionRatFuncToLaurent_poly, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, neg_add_cancel,
    mul_one, HahnSeries.single_zero_one, one_mul] at h
  exact h

theorem projectionRatFuncToLaurent_X_inv_pow (k : ℕ) :
    projectionRatFuncToLaurent L
      ((algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ ^ k) =
        HahnSeries.single (-(k : ℤ)) (1 : L) := by
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    have hn : (-(k : ℤ)) + (-1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
    rw [pow_succ, map_mul, ih, projectionRatFuncToLaurent_X_inv,
      HahnSeries.single_mul_single, mul_one, hn]

/-- The infinity chart includes the factor `-t⁻²` from differentiating `t⁻¹`. -/
theorem projectionLaurentCoefficient_atInfinity (P : Polynomial L) (n : ℤ)
    (hn : -2 < n) :
    projectionLaurentCoefficient K L n
      (-((algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ ^ 2) *
        Polynomial.aeval (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ P) = 0 := by
  let t : RatFunc L := algebraMap (Polynomial L) (RatFunc L) Polynomial.X
  have hsum : -(t⁻¹ ^ 2) * Polynomial.aeval t⁻¹ P =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap L (RatFunc L) (-P.coeff i) * t⁻¹ ^ (i + 2) := by
    have he : Polynomial.aeval t⁻¹ P =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          algebraMap L (RatFunc L) (P.coeff i) * t⁻¹ ^ i := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rw [he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_neg]
    ring
  change (projectionRatFuncToLaurent L (-(t⁻¹ ^ 2) * Polynomial.aeval t⁻¹ P)).coeff n = 0
  rw [hsum, map_sum, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul, projectionRatFuncToLaurent_constant,
    projectionRatFuncToLaurent_X_inv_pow, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.coeff_single]
  have hne : n ≠ -((i + 2 : ℕ) : ℤ) := by omega
  split_ifs with h
  · exact absurd h hne
  · exact smul_zero _

/-- The residue orientation is the parameter basis followed by the projection coordinate. -/
def projectionResidue : deRhamModule K (RatFunc L) 3 →ₗ[K] deRhamModule K L 2 :=
  LinearMap.smulRight ((projectionLaurentCoefficient K L (-1)).comp
    ((projectionRatFuncTopCoord K L b).restrictScalars K))
      ((b.exteriorPower 2) pfaffianTopIdx)

theorem projectionResidue_polynomial (ω : deRhamModule K (Polynomial L) 3) :
    projectionResidue K L b
      (deRhamMap (IsScalarTower.toAlgHom K (Polynomial L) (RatFunc L)) 3 ω) = 0 := by
  change projectionLaurentCoefficient K L (-1)
    (projectionRatFuncTopCoord K L b (_)) • (b.exteriorPower 2) pfaffianTopIdx = 0
  rw [projectionRatFuncTopCoord_map_poly,
    projectionLaurentCoefficient_polynomial K L _ (-1) (by decide), zero_smul]

/-- Horizontal Laurent expansion with the same orientation as `projectionResidue`. -/
def projectionRatFuncExpand :
    deRhamModule K (RatFunc L) 3 →ₗ[K] LaurentSeries (deRhamModule K L 2) where
  toFun ω := (projectionRatFuncToLaurent L (projectionRatFuncTopCoord K L b ω)).map
    (LinearMap.toSpanSingleton L (deRhamModule K L 2)
      ((b.exteriorPower 2) pfaffianTopIdx)).toAddMonoidHom
  map_add' ω η := by
    apply HahnSeries.ext
    funext n
    change (projectionRatFuncToLaurent L (projectionRatFuncTopCoord K L b (ω + η))).coeff n •
      (b.exteriorPower 2) pfaffianTopIdx = _
    simp only [map_add, HahnSeries.coeff_add, add_smul]
    rfl
  map_smul' k ω := by
    apply HahnSeries.ext
    funext n
    change projectionLaurentCoefficient K L n
      (((projectionRatFuncTopCoord K L b).restrictScalars K) (k • ω)) •
        (b.exteriorPower 2) pfaffianTopIdx = _
    rw [map_smul, map_smul, smul_assoc]
    rfl

theorem projectionRatFuncExpand_coeff (ω : deRhamModule K (RatFunc L) 3) (n : ℤ) :
    (projectionRatFuncExpand K L b ω).coeff n =
      projectionLaurentCoefficient K L n (projectionRatFuncTopCoord K L b ω) •
        (b.exteriorPower 2) pfaffianTopIdx := rfl

theorem projectionRatFuncExpand_polynomial (ω : deRhamModule K (Polynomial L) 3)
    (n : ℤ) (hn : n < 0) :
    (projectionRatFuncExpand K L b
      (deRhamMap (IsScalarTower.toAlgHom K (Polynomial L) (RatFunc L)) 3 ω)).coeff n = 0 := by
  rw [projectionRatFuncExpand_coeff, projectionRatFuncTopCoord_map_poly,
    projectionLaurentCoefficient_polynomial K L _ n hn, zero_smul]

theorem projectionResidue_eq_coeff (ω : deRhamModule K (RatFunc L) 3) :
    projectionResidue K L b ω = (projectionRatFuncExpand K L b ω).coeff (-1) := rfl

theorem projectionResidue_simplePole :
    projectionResidue K L b
      ((algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹ •
        deRhamMap (IsScalarTower.toAlgHom K (Polynomial L) (RatFunc L)) 3
          ((projectionKaehlerBasis K L b).exteriorPower 3 polyTopIdx)) =
      (b.exteriorPower 2) pfaffianTopIdx := by
  change projectionLaurentCoefficient K L (-1)
    (projectionRatFuncTopCoord K L b (_)) • (b.exteriorPower 2) pfaffianTopIdx = _
  rw [map_smul, projectionRatFuncTopCoord_map_poly]
  have hc : projectionTopCoord K L b
      ((projectionKaehlerBasis K L b).exteriorPower 3 polyTopIdx) = 1 := by
    simp [projectionTopCoord, Module.Basis.coord_apply]
  rw [hc, map_one, smul_eq_mul, mul_one]
  change (projectionRatFuncToLaurent L
    (algebraMap (Polynomial L) (RatFunc L) Polynomial.X)⁻¹).coeff (-1) •
      (b.exteriorPower 2) pfaffianTopIdx = (b.exteriorPower 2) pfaffianTopIdx
  rw [projectionRatFuncToLaurent_X_inv]
  simp

end ProjectionLaurentExpansion

/-- The construction specializes to the existing characteristic-zero expansion,
including its basis orientation and scalar normalization. -/
theorem projectionRatFuncExpand_eq_ratFuncExpand :
    projectionRatFuncExpand GenericField PfaffianField pfaffianKaehlerBasis =
      ratFuncExpand := rfl

section ReducedOverlapResidue

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

/-- Laurent expansion after differential trace from the actual reduced overlap. -/
def overlapLaurentExpandModP :
    deRhamSec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) 3
        →ₗ[GenericFieldModP p]
          LaurentSeries (deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2) :=
  (projectionRatFuncExpand (GenericFieldModP p) (PfaffianFieldModP p)
    (pfaffianKaehlerBasisModP p)).comp (overlapDifferentialTraceModP p 3)

/-- The ordinary overlap residue. Descent to Čech classes additionally requires
vanishing on restrictions from both curve charts. -/
def overlapResidueModP :
    deRhamSec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) 3
        →ₗ[GenericFieldModP p] deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2 :=
  (projectionResidue (GenericFieldModP p) (PfaffianFieldModP p)
    (pfaffianKaehlerBasisModP p)).comp (overlapDifferentialTraceModP p 3)

theorem overlapResidueModP_eq_coeff
    (ω : deRhamSec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) 3) :
    overlapResidueModP p ω = (overlapLaurentExpandModP p ω).coeff (-1) := rfl

end ReducedOverlapResidue

section TwistedProjectionResidue

variable (K L : Type) [CommRing K] [Field L] [Algebra K L]
variable (b : Module.Basis (Fin 2) L (KaehlerDifferential K L))

def projectionRatFuncKaehlerBasis :
    Module.Basis (Fin 3) (RatFunc L) (KaehlerDifferential K (RatFunc L)) := by
  let : Algebra.FormallyEtale (Polynomial L) (RatFunc L) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial L))
  exact ((projectionKaehlerBasis K L b).baseChange (RatFunc L)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Polynomial L) (RatFunc L))

variable (p : ℕ) [CharP K p] [Fact p.Prime]

/-- Base change of the parameter basis along coefficient Frobenius. -/
def projectionTwistedParameterBasis :
    Module.Basis (Fin 2) (FrobTwist K p L) (KaehlerDifferential K (FrobTwist K p L)) := by
  letI := FrobTwist.leftAlgebra K p L
  exact (Algebra.TensorProduct.basis (FrobTwist K p L) b).map
    (FrobTwist.kaehlerBaseChange K p L)

/-- The rational-line differential basis after actual Frobenius base change. -/
def projectionTwistedRatFuncBasis :
    Module.Basis (Fin 3) (FrobTwist K p (RatFunc L))
      (KaehlerDifferential K (FrobTwist K p (RatFunc L))) := by
  letI := FrobTwist.leftAlgebra K p (RatFunc L)
  exact (Algebra.TensorProduct.basis (FrobTwist K p (RatFunc L))
    (projectionRatFuncKaehlerBasis K L b)).map
      (FrobTwist.kaehlerBaseChange K p (RatFunc L))

/-- The twisted residue uses tensor base change of the coefficient functional;
it does not identify the parameter field with its Frobenius twist. -/
def projectionTwistedResidue :
    deRhamModule K (FrobTwist K p (RatFunc L)) 3 →ₗ[K]
      deRhamModule K (FrobTwist K p L) 2 :=
  LinearMap.smulRight ((FrobTwist.mapLinear K p (projectionLaurentCoefficient K L (-1))).comp
    ((((projectionTwistedRatFuncBasis K L b p).exteriorPower 3).coord
      polyTopIdx).restrictScalars K))
    ((projectionTwistedParameterBasis K L b p).exteriorPower 2 pfaffianTopIdx)

theorem projectionTwistedResidue_basis (f : FrobTwist K p (RatFunc L)) :
    projectionTwistedResidue K L b p
      (f • (projectionTwistedRatFuncBasis K L b p).exteriorPower 3 polyTopIdx) =
        FrobTwist.mapLinear K p (projectionLaurentCoefficient K L (-1)) f •
          (projectionTwistedParameterBasis K L b p).exteriorPower 2 pfaffianTopIdx := by
  simp [projectionTwistedResidue, Module.Basis.coord_apply]

theorem projectionTwistedResidue_includeLeft (f : RatFunc L) :
    projectionTwistedResidue K L b p
      (FrobTwist.includeLeft K p (RatFunc L) f •
        (projectionTwistedRatFuncBasis K L b p).exteriorPower 3 polyTopIdx) =
      FrobTwist.includeLeft K p L (projectionLaurentCoefficient K L (-1) f) •
        (projectionTwistedParameterBasis K L b p).exteriorPower 2 pfaffianTopIdx := by
  rw [projectionTwistedResidue_basis]
  rfl

end TwistedProjectionResidue

section TwistedReducedOverlapResidue

variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

/-- The residue of the twisted overlap differential trace, with the twisted
parameter basis used in `twistedTraceFormModP`. -/
def twistedOverlapResidueModP :
    deRhamSec (curveToKFrobModP p)
      (Family.chartOpen (parametersFrobModP p) 0 ⊓ Family.chartOpen (parametersFrobModP p) 1) 3
        →ₗ[GenericFieldModP p] deRhamModule (GenericFieldModP p)
          (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p)) 2 :=
  (projectionTwistedResidue (GenericFieldModP p) (PfaffianFieldModP p)
    (pfaffianKaehlerBasisModP p) p).comp (twistedOverlapDifferentialTraceModP p 3)

end TwistedReducedOverlapResidue

end QcrCartierFinal
