import Proposal.QcrMonomials
import Proposal.QcrSymbols
import Proposal.QcrPfaffianSeed
import Proposal.QcrPfaffianFamily
import Proposal.QcrCurveIncidence
import Proposal.QcrEtaleCharts
import Proposal.QcrHodgeFrame
import Proposal.QcrSeedTrace
import Proposal.QcrSeedTraceST
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.CechHodge
import HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue
import HodgeComputer.Constructions.CechDeRham.CurveTrace
import HodgeComputer.Constructions.CechDeRham.ProjectiveResidue
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Curve trace 2-forms, integral spread-out model, and seed binding

This module constructs the family of 33 curve-trace 2-forms
`ω_a := Tr_{C_L / L}(g^* γ_a) ∈ deRhamModule GenericField PfaffianField 2`
for `a : Fin 33` (with `omega := ω ⟨28, by decide⟩`), together with:
1. Structure morphisms `curveToL`, `curveToK`, unconditional separatedness of
   `genericCurveScheme`, unconditional smoothness of `pfaffianGenericF`, the
   60-open affine Jacobian cover `curveJacobianCover` of `genericCurveScheme`,
   and the exact pullback Čech 1-cocycles `pullbackGamma a` of `gammaFrame`.
2. Unconditional Kähler basis of `RatFunc PfaffianField` over `GenericField`,
   the horizontal Laurent expansion `ratFuncExpand` with chart regularity at
   `0` and `∞`, and the curve trace `traceForm`, `traceFormLinear`, `omega`,
   `omega_closed`, `omegaClass`, and `omegaClass_ne_zero_iff_not_exact`.
3. Positive-characteristic Jacobian dominance `PhiAlgHom_modP_injective` and
   rank-2 Kähler / rank-1 top-form bases over `ZMod p` for all primes
   `p ∤ dPhi_sub_Z.det`, together with the integral spread-out model
   `SpreadTraceModel` over `ℤ[u_0..u_41][1 / (jacDet40 * Δ)]` and uniform
   mod-`p` reduction & nonvanishing.
4. Unconditional identification of the integral dual coordinate derivations
   at `tinySeedZ` mod 109 with `QcrSeedTrace.v1` and `QcrSeedTrace.v2`, and
   the first-order seed-trace nonvanishing theorems `traceCoeff_target_ne_zero_of_seed`,
   `omega_ne_zero_of_seed`, and `omegaModP_ne_zero_of_seed`.
-/

set_option autoImplicit false

noncomputable section

namespace QcrTraceForm

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MvPolynomial QcrMonomials QcrSymbols QcrPfaffianSeed QcrPfaffianFamily
open QcrCurveIncidence QcrEtaleCharts QcrHodgeFrame HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct Polynomial

/-! ## Section 1: Structure morphisms, overlap identification, and separatedness of `C_L` -/

section AbstractTwoChartSeparated

private lemma isPullback_self_of_mono {X Y : Scheme.{0}} (ι : X ⟶ Y) [Mono ι] :
    IsPullback (𝟙 X) (𝟙 X) ι ι := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk (𝟙 X) (𝟙 X) rfl) fun s ↦ ?_)
  refine ⟨s.fst, ?_, ?_, ?_⟩
  · exact Category.comp_id s.fst
  · have h : s.fst ≫ ι = s.snd ≫ ι := s.condition
    exact (Category.comp_id s.fst).trans ((cancel_mono ι).mp h)
  · intro m hm _
    exact (Category.comp_id m).symm.trans hm

private lemma spec_to_int_eq {R : Type} [CommRing R]
    (f g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ)) : f = g := by
  rw [← Scheme.Spec.map_preimage f, ← Scheme.Spec.map_preimage g]
  congr 1
  apply Quiver.Hom.unop_inj
  exact CommRingCat.hom_ext (RingHom.ext_int _ _)

private lemma isClosedImmersion_diag_piece
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of ℤ))
    (ιA : Spec (CommRingCat.of A) ⟶ X) (ιB : Spec (CommRingCat.of B) ⟶ X)
    (hsA : ιA ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap ℤ A)))
    (hsB : ιB ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap ℤ B)))
    (fA : A →+* C) (fB : B →+* C)
    (hpb : IsPullback (Spec.map (CommRingCat.ofHom fA))
      (Spec.map (CommRingCat.ofHom fB)) ιA ιB)
    (hsurj : Function.Surjective
      (Algebra.TensorProduct.lift fA.toIntAlgHom fB.toIntAlgHom (fun _ _ ↦ .all _ _))) :
    IsClosedImmersion
      (pullback.snd (pullback.diagonal sX)
        (pullback.map (ιA ≫ sX) (ιB ≫ sX) sX sX ιA ιB (𝟙 _)
          (Category.comp_id _) (Category.comp_id _))) := by
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso ιA ιB sX).inv) _).mp ?_
  let e₁ : pullback (ιA ≫ sX) (ιB ≫ sX) ≅ Spec (CommRingCat.of (A ⊗[ℤ] B)) :=
    pullback.congrHom hsA hsB ≪≫ pullbackSpecIso ℤ A B
  let e₂ : pullback ιA ιB ≅ Spec (CommRingCat.of C) := hpb.isoPullback.symm
  rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₁.hom,
    ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₂.inv]
  let m : A ⊗[ℤ] B →+* C :=
    (Algebra.TensorProduct.lift fA.toIntAlgHom fB.toIntAlgHom (fun _ _ ↦ .all _ _)).toRingHom
  have hEq : e₂.inv ≫
      ((pullbackDiagonalMapIdIso ιA ιB sX).inv ≫
        pullback.snd (pullback.diagonal sX)
          (pullback.map (ιA ≫ sX) (ιB ≫ sX) sX sX ιA ιB (𝟙 _)
            (Category.comp_id _) (Category.comp_id _))) ≫
      e₁.hom = Spec.map (CommRingCat.ofHom m) := by
    rw [← cancel_mono (pullbackSpecIso ℤ A B).inv]
    have he₁ : e₁.hom ≫ (pullbackSpecIso ℤ A B).inv = (pullback.congrHom hsA hsB).hom := by
      simp [e₁]
    rw [Category.assoc, Category.assoc, he₁]
    apply pullback.hom_ext
    · simp only [pullback.congrHom_hom, Category.assoc, Category.comp_id, limit.lift_π,
        PullbackCone.mk_π_app, e₂, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      rw [pullbackDiagonalMapIdIso_inv_snd_fst]
      simp only [Iso.symm_inv, IsPullback.isoPullback_hom_fst]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ by
        change fA x = m (x ⊗ₜ[ℤ] 1); simp [m]))
    · simp only [pullback.congrHom_hom, Category.assoc, Category.comp_id, limit.lift_π,
        PullbackCone.mk_π_app, e₂, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [pullbackDiagonalMapIdIso_inv_snd_snd]
      simp only [Iso.symm_inv, IsPullback.isoPullback_hom_snd]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ by
        change fB x = m (1 ⊗ₜ[ℤ] x); simp [m]))
  rw [hEq]
  exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom m) hsurj

private lemma isClosedImmersion_diag_self
    {A : Type} [CommRing A] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of ℤ))
    (ι : Spec (CommRingCat.of A) ⟶ X) [Mono ι]
    (hs : ι ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) :
    IsClosedImmersion
      (pullback.snd (pullback.diagonal sX)
        (pullback.map (ι ≫ sX) (ι ≫ sX) sX sX ι ι (𝟙 _)
          (Category.comp_id _) (Category.comp_id _))) :=
  isClosedImmersion_diag_piece sX ι ι hs hs (RingHom.id A) (RingHom.id A)
    (by simpa [Spec.map_id] using isPullback_self_of_mono ι)
    (fun a ↦ ⟨a ⊗ₜ 1, by simp⟩)

/-- Gluing two affine schemes `Spec A₀`, `Spec A₁` along an affine overlap `Spec A₀₁` is
separated whenever every element of `A₀₁` is a product `f₀ a * f₁ b`. -/
private theorem isSeparated_of_two_affine_cover_int
    {A₀ A₁ A₀₁ : Type} [CommRing A₀] [CommRing A₁] [CommRing A₀₁]
    {X : Scheme.{0}}
    (ι₀ : Spec (CommRingCat.of A₀) ⟶ X) (ι₁ : Spec (CommRingCat.of A₁) ⟶ X)
    [IsOpenImmersion ι₀] [IsOpenImmersion ι₁]
    (hcov : ι₀.opensRange ⊔ ι₁.opensRange = ⊤)
    (f₀ : A₀ →+* A₀₁) (f₁ : A₁ →+* A₀₁)
    (hpb : IsPullback (Spec.map (CommRingCat.ofHom f₀))
      (Spec.map (CommRingCat.ofHom f₁)) ι₀ ι₁)
    (hprod : ∀ z : A₀₁, ∃ (a : A₀) (b : A₁), f₀ a * f₁ b = z) :
    X.IsSeparated := by
  let sX : X ⟶ Spec (CommRingCat.of ℤ) :=
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(X, ⊤)))
  have hs₀ : ι₀ ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap ℤ A₀)) := spec_to_int_eq _ _
  have hs₁ : ι₁ ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap ℤ A₁)) := spec_to_int_eq _ _
  let U : Bool → Scheme.{0} := fun b ↦ bif b then Spec (CommRingCat.of A₁) else Spec (CommRingCat.of A₀)
  let f : ∀ b : Bool, U b ⟶ X := fun b ↦ match b with | false => ι₀ | true => ι₁
  have hf_open : ∀ b : Bool, IsOpenImmersion (f b) := fun b ↦ by cases b <;> assumption
  let 𝒰 : X.OpenCover :=
    Scheme.Cover.mkOfCovers Bool U f (fun x ↦ by
      have hx : x ∈ ι₀.opensRange ⊔ ι₁.opensRange := by rw [hcov]; trivial
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, hy⟩)
  have hsep : IsSeparated sX := by
    refine ⟨IsZariskiLocalAtTarget.of_openCover
      (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 sX sX) ?_⟩
    rintro ⟨i, j⟩
    cases i <;> cases j
    · exact isClosedImmersion_diag_self sX ι₀ hs₀
    · exact isClosedImmersion_diag_piece sX ι₀ ι₁ hs₀ hs₁ f₀ f₁ hpb
        (fun z ↦ by obtain ⟨a, b, rfl⟩ := hprod z; exact ⟨a ⊗ₜ b, by simp⟩)
    · exact isClosedImmersion_diag_piece sX ι₁ ι₀ hs₁ hs₀ f₁ f₀ hpb.flip
        (fun z ↦ by obtain ⟨a, b, rfl⟩ := hprod z; exact ⟨b ⊗ₜ a, by simp [mul_comm]⟩)
    · exact isClosedImmersion_diag_self sX ι₁ hs₁
  refine ⟨?_⟩
  rw [show terminal.from X = sX ≫ terminal.from (Spec (CommRingCat.of ℤ)) from terminal.hom_ext _ _]
  infer_instance

end AbstractTwoChartSeparated

section GenericCurveGeometry

private lemma spec_map_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom e.toRingHom) := rfl

private lemma spec_map_comp_hom {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]
  rfl

/-- Explicit `L`-structure map on `curveAffineRing i`. -/
def curveAffineStrHom (i : Fin 2) : PfaffianField →+* curveAffineRing i :=
  (curveAffineQuotient i).toRingHom.comp MvPolynomial.C

/-- The localization map `curveAffineRing0 →+* curveOverlapRing` matching `curveOverlapInclusion0`. -/
def curveOverlapMap0 : curveAffineRing0 →+* curveOverlapRing :=
  @algebraMap curveAffineRing0 curveOverlapRing inferInstance inferInstance inferInstance

/-- The localization map `curveAffineRing1 →+* curveOverlapRing1` matching `curveOverlapInclusion1`. -/
def curveOverlapMap1 : curveAffineRing1 →+* curveOverlapRing1 :=
  @algebraMap curveAffineRing1 curveOverlapRing1 inferInstance inferInstance inferInstance

/-- Explicit `L`-structure map on `curveOverlapRing`. -/
def curveOverlapStrHom : PfaffianField →+* curveOverlapRing :=
  curveOverlapMap0.comp (curveAffineStrHom 0)

/-- Structure morphism on each affine chart `curveAffineScheme i ⟶ Spec L`. -/
def curveAffineToL (i : Fin 2) :
    curveAffineScheme i ⟶ Spec (CommRingCat.of PfaffianField) :=
  Spec.map (CommRingCat.ofHom (curveAffineStrHom i))

/-- Structure morphism on the overlap `curveOverlapScheme ⟶ Spec L`. -/
def curveOverlapToL :
    curveOverlapScheme ⟶ Spec (CommRingCat.of PfaffianField) :=
  Spec.map (CommRingCat.ofHom curveOverlapStrHom)

private lemma curveOverlapInclusion0_eq :
    curveOverlapInclusion 0 = Spec.map (CommRingCat.ofHom curveOverlapMap0) := rfl

/-- The chart-1 overlap ring hom `curveAffineRing1 →+* curveOverlapRing`, staying on `curveOverlapRing`. -/
def curveOverlapChart1Map : curveAffineRing1 →+* curveOverlapRing :=
  curveOverlapEquiv.symm.toRingEquiv.toRingHom.comp curveOverlapMap1

private lemma curveOverlapInclusion1_eq :
    curveOverlapInclusion 1 = Spec.map (CommRingCat.ofHom curveOverlapChart1Map) := by
  have h1 : curveOverlapInclusion 1 =
      curveOverlapSchemeEquiv.hom ≫ Spec.map (CommRingCat.ofHom curveOverlapMap1) := rfl
  have h2 : curveOverlapSchemeEquiv.hom =
      Spec.map (CommRingCat.ofHom curveOverlapEquiv.symm.toRingEquiv.toRingHom) :=
    spec_map_ringEquiv curveOverlapEquiv.symm.toRingEquiv
  rw [h1, h2, spec_map_comp_hom]
  rfl

private lemma curveOverlapChart1Map_str (x : PfaffianField) :
    curveOverlapChart1Map (curveAffineStrHom 1 x) = curveOverlapStrHom x := by
  change curveOverlapEquiv.symm (curveOverlapMap1 (curveAffineQuotient 1 (C x))) =
    curveOverlapMap0 (curveAffineQuotient 0 (C x))
  have h1 : curveOverlapMap1 (curveAffineQuotient 1 (C x)) =
      (algebraMap PfaffianField curveOverlapRing1) x := rfl
  have h0 : curveOverlapMap0 (curveAffineQuotient 0 (C x)) =
      (algebraMap PfaffianField curveOverlapRing) x := rfl
  rw [h1, h0]
  exact curveOverlapEquiv.symm.commutes x

private lemma curveOverlapInclusion_comp_toL (i : Fin 2) :
    curveOverlapInclusion i ≫ curveAffineToL i = curveOverlapToL := by
  fin_cases i
  · change curveOverlapInclusion 0 ≫ curveAffineToL 0 = curveOverlapToL
    rw [curveOverlapInclusion0_eq, curveAffineToL, curveOverlapToL, spec_map_comp_hom]
    rfl
  · change curveOverlapInclusion 1 ≫ curveAffineToL 1 = curveOverlapToL
    rw [curveOverlapInclusion1_eq, curveAffineToL, curveOverlapToL, spec_map_comp_hom]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    exact curveOverlapChart1Map_str x

/-- The structure morphism `C_L ⟶ Spec L` glued from the two affine charts. -/
def curveToL : genericCurveScheme ⟶ Spec (CommRingCat.of PfaffianField) :=
  colimit.desc curveGluingDiagram
    { pt := Spec (CommRingCat.of PfaffianField)
      ι :=
        { app := fun j ↦ match j with
            | none => curveOverlapToL
            | some i => curveAffineToL i
          naturality := by
            intro j₁ j₂ f
            cases f with
            | id j => simp
            | init i =>
              simp only [Functor.const_obj_map]
              exact (curveOverlapInclusion_comp_toL i).trans (Category.comp_id _).symm } }

lemma curveChart_comp_toL (i : Fin 2) :
    genericCurveChart i ≫ curveToL = curveAffineToL i :=
  colimit.ι_desc (F := curveGluingDiagram) _ (some i)

lemma curveOverlapChart_comp_toL :
    colimit.ι curveGluingDiagram none ≫ curveToL = curveOverlapToL :=
  colimit.ι_desc (F := curveGluingDiagram) _ none

/-- The structure morphism `C_L ⟶ Spec K` over the universal coefficient field `K`. -/
def curveToK : genericCurveScheme ⟶ Spec (CommRingCat.of GenericField) :=
  curveToL ≫ Spec.map (CommRingCat.ofHom genericToPfaffian)

/-- The two standard affine opens of `genericCurveScheme`. -/
abbrev curveOpen0 : genericCurveScheme.Opens := genericCurveOpen 0
abbrev curveOpen1 : genericCurveScheme.Opens := genericCurveOpen 1

lemma curveOpen0_isAffine : IsAffineOpen curveOpen0 := genericCurveOpen_isAffine 0
lemma curveOpen1_isAffine : IsAffineOpen curveOpen1 := genericCurveOpen_isAffine 1

/-- The canonical open immersion of the overlap scheme into `genericCurveScheme`. -/
def genericCurveOverlapChart : curveOverlapScheme ⟶ genericCurveScheme :=
  colimit.ι curveGluingDiagram none

instance : IsOpenImmersion genericCurveOverlapChart :=
  inferInstanceAs (IsOpenImmersion (colimit.ι curveGluingDiagram none))

lemma curveOverlapInclusion_comp_chart (i : Fin 2) :
    curveOverlapInclusion i ≫ genericCurveChart i = genericCurveOverlapChart :=
  colimit.w curveGluingDiagram (.init i)

/-- The intersection of the two standard affine opens is the overlap chart's range. -/
theorem curveOpen01_eq : curveOpen0 ⊓ curveOpen1 = genericCurveOverlapChart.opensRange := by
  apply Opens.ext
  ext x
  change x ∈ Set.range (genericCurveChart 0) ∧ x ∈ Set.range (genericCurveChart 1) ↔
    x ∈ Set.range genericCurveOverlapChart
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
    have heq : colimit.ι curveGluingDiagram (some 0) x₀ =
        colimit.ι curveGluingDiagram (some 1) x₁ := hx₀.trans hx₁.symm
    obtain ⟨k, f₀, f₁, y, hy₀, hy₁⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff curveGluingDiagram).mp heq
    cases k with
    | none =>
      refine ⟨y, ?_⟩
      have hw : curveGluingDiagram.map f₀ ≫ colimit.ι curveGluingDiagram (some 0) =
          colimit.ι curveGluingDiagram none := colimit.w curveGluingDiagram f₀
      have happly := congrArg (fun φ : curveOverlapScheme ⟶ genericCurveScheme ↦ φ y) hw
      change (colimit.ι curveGluingDiagram (some 0)) (curveGluingDiagram.map f₀ y) =
        genericCurveOverlapChart y at happly
      rw [← happly, hy₀]
      exact hx₀
    | some j =>
      cases f₀
      cases f₁
  · rintro ⟨y, rfl⟩
    constructor
    · refine ⟨curveOverlapInclusion 0 y, ?_⟩
      exact congrArg (fun φ : curveOverlapScheme ⟶ genericCurveScheme ↦ φ y)
        (curveOverlapInclusion_comp_chart 0)
    · refine ⟨curveOverlapInclusion 1 y, ?_⟩
      exact congrArg (fun φ : curveOverlapScheme ⟶ genericCurveScheme ↦ φ y)
        (curveOverlapInclusion_comp_chart 1)

/-- The pullback of the two chart immersions is the overlap scheme. -/
private lemma isPullback_charts_01 :
    IsPullback (curveOverlapInclusion 0) (curveOverlapInclusion 1)
      (genericCurveChart 0) (genericCurveChart 1) := by
  apply IsOpenImmersion.isPullback
  · rw [curveOverlapInclusion_comp_chart 1, curveOverlapInclusion_comp_chart 0]
  · apply Opens.ext
    ext x
    change genericCurveChart 1 x ∈ (genericCurveChart 0).opensRange ↔
      x ∈ (curveOverlapInclusion 1).opensRange
    constructor
    · intro hx
      have hmem : genericCurveChart 1 x ∈ curveOpen0 ⊓ curveOpen1 := ⟨hx, ⟨x, rfl⟩⟩
      rw [curveOpen01_eq] at hmem
      obtain ⟨y, hy⟩ := hmem
      refine ⟨y, ?_⟩
      apply (genericCurveChart 1).isOpenEmbedding.injective
      have hw := congrArg (fun φ : curveOverlapScheme ⟶ genericCurveScheme ↦ φ y)
        (curveOverlapInclusion_comp_chart 1)
      exact hw.trans hy
    · rintro ⟨y, rfl⟩
      refine ⟨curveOverlapInclusion 0 y, ?_⟩
      have h0 := congrArg (fun φ : curveOverlapScheme ⟶ genericCurveScheme ↦ φ y)
        (curveOverlapInclusion_comp_chart 0)
      have h1 := congrArg (fun φ : curveOverlapScheme ⟶ genericCurveScheme ↦ φ y)
        (curveOverlapInclusion_comp_chart 1)
      exact h0.trans h1.symm

private lemma curveOverlapChart1Map_coord1 :
    curveOverlapChart1Map curveAffineCoordinate1 =
      IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0 := by
  apply curveOverlapEquiv.injective
  change curveOverlapEquiv (curveOverlapEquiv.symm (curveOverlapMap1 curveAffineCoordinate1)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (curveOverlapChange1_inverse).symm

/-- Every element of `curveOverlapRing` is a product of an element from `A₀` and an element from `A₁`. -/
private theorem curveOverlap_exists_mul (z : curveOverlapRing) :
    ∃ (a : curveAffineRing0) (b : curveAffineRing1),
      curveOverlapMap0 a * curveOverlapChart1Map b = z := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers curveAffineCoordinate0) z
  refine ⟨a, curveAffineCoordinate1 ^ n, ?_⟩
  rw [map_pow, curveOverlapChart1Map_coord1]
  symm
  apply IsLocalization.mk'_eq_iff_eq_mul.mpr
  change curveOverlapMap0 a =
    curveOverlapMap0 a *
      (IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0) ^ n *
      curveOverlapMap0 (curveAffineCoordinate0 ^ n)
  have hmul : curveOverlapMap0 curveAffineCoordinate0 *
      IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0 = 1 :=
    IsLocalization.Away.mul_invSelf curveAffineCoordinate0
  rw [map_pow, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
    hmul, one_pow, mul_one]

/-- `genericCurveScheme` is unconditionally separated. -/
instance genericCurveScheme_isSeparated : genericCurveScheme.IsSeparated := by
  have hcov : (genericCurveChart 0).opensRange ⊔ (genericCurveChart 1).opensRange = ⊤ := by
    rw [← genericCurveOpen_cover]
    apply le_antisymm
    · exact sup_le (le_iSup genericCurveOpen 0) (le_iSup genericCurveOpen 1)
    · apply iSup_le
      intro i
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
  have hpb' : IsPullback
      (Spec.map (CommRingCat.ofHom curveOverlapMap0))
      (Spec.map (CommRingCat.ofHom curveOverlapChart1Map))
      (genericCurveChart 0) (genericCurveChart 1) := by
    rw [← curveOverlapInclusion0_eq, ← curveOverlapInclusion1_eq]
    exact isPullback_charts_01
  exact isSeparated_of_two_affine_cover_int (genericCurveChart 0) (genericCurveChart 1)
    hcov curveOverlapMap0 curveOverlapChart1Map
    hpb' curveOverlap_exists_mul

/-! ### Abstract open-immersion section identification & compatibility -/

/-- Canonical ring isomorphism `CommRingCat.of A ≅ Γ(X, U)` for an affine open immersion
`ι : Spec A ⟶ X` with `U = ι.opensRange`. -/
private def openImmersionSpecIso
    {A : Type} [CommRing A] {X : Scheme.{0}}
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (U : X.Opens) (hU : U = ι.opensRange) :
    CommRingCat.of A ≅ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫
    IsOpenImmersion.ΓIsoTop ι ≪≫
    X.presheaf.mapIso (eqToIso hU).op

private lemma openImmersionSpecIso_le
    {A : Type} [CommRing A] {X : Scheme.{0}}
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (U : X.Opens) (hU : U = ι.opensRange) :
    ⊤ ≤ ι ⁻¹ᵁ U := by
  rw [hU, ← Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_image_eq]

private lemma openImmersionSpecIso_inv
    {A : Type} [CommRing A] {X : Scheme.{0}}
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (U : X.Opens) (hU : U = ι.opensRange) :
    (openImmersionSpecIso ι U hU).inv =
      ι.appLE U ⊤ (openImmersionSpecIso_le ι U hU) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom := by
  simp only [openImmersionSpecIso, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv,
    eqToHom_op, IsOpenImmersion.ΓIsoTop, Iso.symm_inv, Scheme.Hom.appIso_hom', Category.assoc,
    Scheme.Hom.map_appLE_assoc]

/-- For any open immersion `ι : Spec A ⟶ X` over `Spec K` and open `U = ι.opensRange`,
`Sec sX U` is canonically `K`-algebra isomorphic to `A`. -/
private def openImmersionSpecSecEquiv
    {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (U : X.Opens) (hU : U = ι.opensRange)
    (f : K →+* A) (hf : ∀ k, algebraMap K A k = f k)
    (hstr : ι ≫ sX = Spec.map (CommRingCat.ofHom f)) :
    A ≃ₐ[K] Sec sX U :=
  AlgEquiv.ofRingEquiv (f := (openImmersionSpecIso ι U hU).commRingCatIsoToRingEquiv) fun k ↦ by
    let iso := openImmersionSpecIso ι U hU
    have h1 : sX.appLE ⊤ U (le_preimage_top sX U) ≫
        ι.appLE U ⊤ (openImmersionSpecIso_le ι U hU) = (ι ≫ sX).appTop :=
      Scheme.Hom.appLE_comp_appLE (f := ι) (g := sX) (U := ⊤) (V := U) (W := ⊤)
        (le_preimage_top sX U) (openImmersionSpecIso_le ι U hU)
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        sX.appLE ⊤ U (le_preimage_top sX U)) ≫ iso.inv =
        CommRingCat.ofHom f := by
      rw [openImmersionSpecIso_inv ι U hU, Category.assoc (Scheme.ΓSpecIso _).inv,
        ← Category.assoc (sX.appLE ..), h1, hstr]
      have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)
      rw [← Iso.inv_comp_eq, ← Category.assoc] at hnat
      exact hnat
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        sX.appLE ⊤ U (le_preimage_top sX U) =
        CommRingCat.ofHom f ≫ iso.hom := by
      rw [← h2, Category.assoc, iso.inv_hom_id, Category.comp_id]
    rw [hf k]
    exact (congrArg (fun φ : CommRingCat.of K ⟶ Γ(X, U) ↦ φ.hom k) h3).symm

/-- Naturality of `openImmersionSpecSecEquiv` along `Spec f ≫ ιA = ιB`. -/
private lemma openImmersionSpecSecEquiv_res
    {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (ιA : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ιA]
    (ιB : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ιB]
    (UA UB : X.Opens) (hUA : UA = ιA.opensRange) (hUB : UB = ιB.opensRange)
    (fA : K →+* A) (hfA : ∀ k, algebraMap K A k = fA k)
    (hstrA : ιA ≫ sX = Spec.map (CommRingCat.ofHom fA))
    (fB : K →+* B) (hfB : ∀ k, algebraMap K B k = fB k)
    (hstrB : ιB ≫ sX = Spec.map (CommRingCat.ofHom fB))
    (f : A →+* B) (hcomp : Spec.map (CommRingCat.ofHom f) ≫ ιA = ιB)
    (hle : UB ≤ UA) (a : A) :
    secRes sX hle (openImmersionSpecSecEquiv sX ιA UA hUA fA hfA hstrA a) =
      openImmersionSpecSecEquiv sX ιB UB hUB fB hfB hstrB (f a) := by
  let isoA := openImmersionSpecIso ιA UA hUA
  let isoB := openImmersionSpecIso ιB UB hUB
  suffices hsq : isoA.hom ≫ X.presheaf.map (homOfLE hle).op =
      CommRingCat.ofHom f ≫ isoB.hom from
    congrArg (fun φ : CommRingCat.of A ⟶ Γ(X, UB) ↦ φ.hom a) hsq
  rw [← cancel_epi isoA.inv, ← cancel_mono isoB.inv]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hleB : ⊤ ≤ ιB ⁻¹ᵁ UA := by
    rw [← hcomp, Scheme.Hom.comp_preimage, hUA, ← Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.preimage_image_eq]
    exact le_preimage_top _ _
  rw [openImmersionSpecIso_inv ιA UA hUA, openImmersionSpecIso_inv ιB UB hUB,
    ← Category.assoc (X.presheaf.map _), Scheme.Hom.map_appLE, Category.assoc,
    ← Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f), ← Category.assoc]
  congr 1
  have h' : (Spec.map (CommRingCat.ofHom f) ≫ ιA).appLE UA ⊤ (hcomp.symm ▸ hleB) =
      ιB.appLE UA ⊤ hleB := by cases hcomp; rfl
  rw [← h']
  exact (Scheme.Hom.appLE_comp_appLE (f := Spec.map (CommRingCat.ofHom f)) (g := ιA)
    (U := UA) (V := ⊤) (W := ⊤)
    (openImmersionSpecIso_le ιA UA hUA) (le_preimage_top _ _)).symm

/-- Explicit `K`-algebra structure on `curveAffineRing i`. -/
@[instance_reducible]
def curveAffineAlgK (i : Fin 2) : Algebra GenericField (curveAffineRing i) :=
  let f := (curveAffineStrHom i).comp genericToPfaffian
  { smul := fun k a ↦ f k * a
    algebraMap := f
    commutes' := fun k a ↦ by convert mul_comm (f k) a
    smul_def' := fun _ _ ↦ rfl }

/-- Explicit `K`-algebra structure on `curveOverlapRing`. -/
@[instance_reducible]
def curveOverlapAlgK : Algebra GenericField curveOverlapRing :=
  let f := curveOverlapStrHom.comp genericToPfaffian
  { smul := fun k a ↦ f k * a
    algebraMap := f
    commutes' := fun _ _ ↦ mul_comm _ _
    smul_def' := fun _ _ ↦ rfl }

private lemma curveChart_comp_toK (i : Fin 2) :
    genericCurveChart i ≫ curveToK =
      Spec.map (CommRingCat.ofHom ((curveAffineStrHom i).comp genericToPfaffian)) := by
  rw [curveToK, ← Category.assoc, curveChart_comp_toL, curveAffineToL, spec_map_comp_hom]

private lemma curveOverlapChart_comp_toK :
    genericCurveOverlapChart ≫ curveToK =
      Spec.map (CommRingCat.ofHom (curveOverlapStrHom.comp genericToPfaffian)) := by
  rw [curveToK, ← Category.assoc]
  have h : genericCurveOverlapChart ≫ curveToL = curveOverlapToL := curveOverlapChart_comp_toL
  rw [h, curveOverlapToL, spec_map_comp_hom]

/-- The `K`-algebra isomorphism between `curveAffineRing i` and `Sec curveToK (genericCurveOpen i)`. -/
def curveChartSecEquiv (i : Fin 2) :
    @AlgEquiv GenericField (curveAffineRing i) (Sec curveToK (genericCurveOpen i)) _ _ _
      (curveAffineAlgK i) inferInstance :=
  @openImmersionSpecSecEquiv GenericField (curveAffineRing i) _ _ (curveAffineAlgK i)
    genericCurveScheme curveToK (genericCurveChart i) inferInstance
    (genericCurveOpen i) rfl ((curveAffineStrHom i).comp genericToPfaffian) (fun _ ↦ rfl)
    (curveChart_comp_toK i)

/-- The `K`-algebra isomorphism between `curveOverlapRing` and `Sec curveToK (curveOpen0 ⊓ curveOpen1)`. -/
def curveOverlapSecEquiv :
    @AlgEquiv GenericField curveOverlapRing (Sec curveToK (curveOpen0 ⊓ curveOpen1)) _ _ _
      curveOverlapAlgK inferInstance :=
  @openImmersionSpecSecEquiv GenericField curveOverlapRing _ _ curveOverlapAlgK
    genericCurveScheme curveToK genericCurveOverlapChart inferInstance
    (curveOpen0 ⊓ curveOpen1) curveOpen01_eq (curveOverlapStrHom.comp genericToPfaffian) (fun _ ↦ rfl)
    curveOverlapChart_comp_toK

/-- Compatibility of `curveOverlapSecEquiv` with restriction from `curveOpen0`. -/
lemma curveOverlapSecEquiv_res0 (a : curveAffineRing0) :
    secRes curveToK (inf_le_left : curveOpen0 ⊓ curveOpen1 ≤ curveOpen0)
      (curveChartSecEquiv 0 a) = curveOverlapSecEquiv (curveOverlapMap0 a) :=
  @openImmersionSpecSecEquiv_res GenericField curveAffineRing0 curveOverlapRing _ _ _
    (curveAffineAlgK 0) curveOverlapAlgK genericCurveScheme curveToK
    (genericCurveChart 0) inferInstance genericCurveOverlapChart inferInstance
    curveOpen0 (curveOpen0 ⊓ curveOpen1) rfl curveOpen01_eq
    ((curveAffineStrHom 0).comp genericToPfaffian) (fun _ ↦ rfl) (curveChart_comp_toK 0)
    (curveOverlapStrHom.comp genericToPfaffian) (fun _ ↦ rfl) curveOverlapChart_comp_toK
    curveOverlapMap0 (by rw [← curveOverlapInclusion0_eq]; exact curveOverlapInclusion_comp_chart 0)
    inf_le_left a

/-- Compatibility of `curveOverlapSecEquiv` with restriction from `curveOpen1`. -/
lemma curveOverlapSecEquiv_res1 (b : curveAffineRing1) :
    secRes curveToK (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1)
      (curveChartSecEquiv 1 b) = curveOverlapSecEquiv (curveOverlapChart1Map b) :=
  @openImmersionSpecSecEquiv_res GenericField curveAffineRing1 curveOverlapRing _ _ _
    (curveAffineAlgK 1) curveOverlapAlgK genericCurveScheme curveToK
    (genericCurveChart 1) inferInstance genericCurveOverlapChart inferInstance
    curveOpen1 (curveOpen0 ⊓ curveOpen1) rfl curveOpen01_eq
    ((curveAffineStrHom 1).comp genericToPfaffian) (fun _ ↦ rfl) (curveChart_comp_toK 1)
    (curveOverlapStrHom.comp genericToPfaffian) (fun _ ↦ rfl) curveOverlapChart_comp_toK
    curveOverlapChart1Map
    (by rw [← curveOverlapInclusion1_eq]; exact curveOverlapInclusion_comp_chart 1)
    inf_le_right b

/-- Membership in the basic open of `openImmersionSpecSecEquiv ... a` corresponds to
nonvanishing of `a` at the corresponding prime ideal. -/
private lemma openImmersionSpecSecEquiv_mem_basicOpen
    {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (U : X.Opens) (hU : U = ι.opensRange)
    (f : K →+* A) (hf : ∀ k, algebraMap K A k = f k)
    (hstr : ι ≫ sX = Spec.map (CommRingCat.ofHom f))
    (a : A) (y : Spec (CommRingCat.of A)) :
    ι.base y ∈ X.basicOpen (openImmersionSpecSecEquiv sX ι U hU f hf hstr a) ↔ a ∉ y.asIdeal := by
  let iso := openImmersionSpecIso ι U hU
  have hle := openImmersionSpecIso_le ι U hU
  have happ : iso.hom ≫ ι.appLE U ⊤ hle = (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of A)).hom, Category.assoc,
      ← openImmersionSpecIso_inv ι U hU, iso.hom_inv_id, Iso.inv_hom_id]
  have hval : ι.appLE U ⊤ hle (openImmersionSpecSecEquiv sX ι U hU f hf hstr a) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a :=
    congrArg (fun φ : CommRingCat.of A ⟶ Γ(Spec (CommRingCat.of A), ⊤) ↦ φ.hom a) happ
  have hpre : ι ⁻¹ᵁ X.basicOpen (openImmersionSpecSecEquiv sX ι U hU f hf hstr a) =
      PrimeSpectrum.basicOpen a := by
    have h1 := Scheme.basicOpen_appLE ι ⊤ U hle (openImmersionSpecSecEquiv sX ι U hU f hf hstr a)
    rw [top_inf_eq, hval, AlgebraicGeometry.basicOpen_eq_of_affine'] at h1
    rw [← h1]
    exact congrArg PrimeSpectrum.basicOpen
      (congrArg (fun φ : CommRingCat.of A ⟶ CommRingCat.of A ↦ φ.hom a)
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id)
  change y ∈ ι ⁻¹ᵁ X.basicOpen (openImmersionSpecSecEquiv sX ι U hU f hf hstr a) ↔ a ∉ y.asIdeal
  rw [hpre]
  rfl

/-- Restricting a section `f` on an affine open `U` to any open `V ≤ X.basicOpen f` yields a unit. -/
private lemma isUnit_secRes_of_le_basicOpen
    {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hU : IsAffineOpen U) (f : Sec sX U) (hle : V ≤ X.basicOpen f) :
    IsUnit (secRes sX (hle.trans (X.basicOpen_le f)) f) := by
  let g : Γ(X, U) := f
  have _ : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen g)) g
  have hres : secRes sX (hle.trans (X.basicOpen_le f)) f =
      secRes sX hle (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g) := by
    change (X.presheaf.map (homOfLE (hle.trans (X.basicOpen_le f))).op).hom f =
      (X.presheaf.map (homOfLE hle).op).hom ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom f)
    have hc : X.presheaf.map (homOfLE (hle.trans (X.basicOpen_le f))).op =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op ≫ X.presheaf.map (homOfLE hle).op := by
      rw [← X.presheaf.map_comp]
      rfl
    rw [hc]
    rfl
  rw [hres]
  exact hu.map (secRes sX hle).toRingHom

private lemma secRes_comp_apply
    {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Sec sX U) :
    secRes sX h₁ (secRes sX h₂ x) = secRes sX (h₁.trans h₂) x := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op).hom x =
    (X.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x
  rw [← X.presheaf.map_comp]
  rfl

end GenericCurveGeometry

/-! ## Section 2: 60-Open Jacobian Cover and Pullback of the Griffiths Cocycles -/

section JacobianPullback

open QcrMonomials QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrEtaleCharts QcrHodgeFrame
open MvPolynomial AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

/-- Homogeneity of the universal generic sextic `QcrSymbols.genericF`. -/
lemma genericF_homogeneous : QcrSymbols.genericF.IsHomogeneous 6 :=
  (universalF_homogeneous ℂ).map _

/-- Homogeneity of the Pfaffian generic sextic `pfaffianGenericF`. -/
lemma pfaffianGenericF_homogeneous : pfaffianGenericF.IsHomogeneous 6 :=
  genericF_homogeneous.map _

/-- The Macaulay smoothness determinant is nonzero (hence a unit) at `QcrSymbols.genericF`. -/
lemma smoothFactor_genericF_isUnit : IsUnit (smoothFactor QcrSymbols.genericF) := by
  refine IsUnit.mk0 _ ?_
  have hmap : smoothFactor QcrSymbols.genericF =
      algebraMap ParamPoly GenericField (smoothFactor (universalF ℂ)) := by
    simpa [QcrSymbols.genericF] using
      smoothFactor_map (algebraMap ParamPoly GenericField) (universalF ℂ)
  rw [hmap]
  intro h0
  have hpoly : smoothFactor (universalF ℂ) = 0 :=
    IsFractionRing.injective ParamPoly GenericField (by simpa using h0)
  have hev := congrArg (MvPolynomial.eval (fermatPoint ℂ)) hpoly
  rw [map_zero, ← smoothFactor_map, map_universalF_fermat, smoothFactor_fermat] at hev
  have h6 : ((6 : ℂ) ^ Fintype.card SmoothIdx) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact h6 hev

/-- The Macaulay smoothness determinant is a unit at `pfaffianGenericF`. -/
lemma smoothFactor_pfaffianGenericF_isUnit : IsUnit (smoothFactor pfaffianGenericF) := by
  have hmap : smoothFactor pfaffianGenericF =
      genericToPfaffian (smoothFactor QcrSymbols.genericF) := by
    simpa [pfaffianGenericF] using smoothFactor_map genericToPfaffian QcrSymbols.genericF
  rw [hmap]
  exact smoothFactor_genericF_isUnit.map genericToPfaffian

/-- Unconditional smoothness witness for `pfaffianGenericF` over `PfaffianField`. -/
lemma pfaffianGenericF_smooth : SmoothWitness pfaffianGenericF :=
  smoothWitness_of_isUnit_smoothFactor pfaffianGenericF pfaffianGenericF_homogeneous
    smoothFactor_pfaffianGenericF_isUnit

/-- The six homogeneous coordinates restricted to the `c`-th affine chart of `genericCurveScheme`. -/
def curveCoord (c : Fin 2) (k : Fin 6) : curveAffineRing c :=
  curveAffineQuotient c (X k)

/-- The six homogeneous coordinates viewed as regular sections on `genericCurveOpen c`. -/
def curveCoordSec (c : Fin 2) (k : Fin 6) : Sec curveToK (genericCurveOpen c) :=
  curveChartSecEquiv c (curveCoord c k)

/-- Evaluation of any `GenericField`-polynomial at `curveCoord c` equals `curveAffineQuotient c`
of the transported polynomial over `PfaffianField`. -/
lemma aeval_curveCoord_eq (c : Fin 2) (P : MvPolynomial (Fin 6) GenericField) :
    @MvPolynomial.aeval GenericField (curveAffineRing c) (Fin 6) _ _ (curveAffineAlgK c)
      (curveCoord c) P =
      curveAffineQuotient c (MvPolynomial.map genericToPfaffian P) := by
  let _ : Algebra GenericField (curveAffineRing c) := curveAffineAlgK c
  have hhom : (MvPolynomial.aeval (R := GenericField) (curveCoord c)).toRingHom =
      (curveAffineQuotient c).toRingHom.comp (MvPolynomial.map genericToPfaffian) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        RingHom.comp_apply, MvPolynomial.map_C]
      rfl
    · intro j
      simp [curveCoord]
  exact RingHom.congr_fun hhom P

private lemma algHom_aeval_comp {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (z : Fin 6 → A) (P : MvPolynomial (Fin 6) K) :
    f (MvPolynomial.aeval z P) = MvPolynomial.aeval (fun k ↦ f (z k)) P :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun k ↦ by
    change f (MvPolynomial.aeval z (X k)) = MvPolynomial.aeval (fun k ↦ f (z k)) (X k)
    simp : f.comp (MvPolynomial.aeval z) = MvPolynomial.aeval (fun k ↦ f (z k))) P

/-- Evaluating `curveChartSecEquiv c` on `aeval (curveCoord c) P` equals `aeval (curveCoordSec c) P`. -/
lemma aeval_curveCoordSec_eq (c : Fin 2) (P : MvPolynomial (Fin 6) GenericField) :
    MvPolynomial.aeval (curveCoordSec c) P =
      curveChartSecEquiv c (curveAffineQuotient c (MvPolynomial.map genericToPfaffian P)) := by
  let _ : Algebra GenericField (curveAffineRing c) := curveAffineAlgK c
  rw [← aeval_curveCoord_eq c P]
  have hcomp : ((curveChartSecEquiv c).toAlgHom.comp
      (MvPolynomial.aeval (R := GenericField) (curveCoord c))) =
      MvPolynomial.aeval (R := GenericField) (curveCoordSec c) := by
    ext j
    simp [curveCoordSec]
  exact (AlgHom.congr_fun hcomp P).symm

/-- On each affine chart `c`, `curveCoordSec c` satisfies the generic sextic equation `genericF = 0`. -/
lemma aeval_curveCoordSec_genericF (c : Fin 2) :
    MvPolynomial.aeval (curveCoordSec c) QcrSymbols.genericF = 0 := by
  rw [aeval_curveCoordSec_eq c QcrSymbols.genericF]
  change curveChartSecEquiv c (curveAffineQuotient c pfaffianGenericF) = 0
  rw [curveAffineQuotient_curve c pfaffianGenericF pfaffianGenericF_mem_curveIdeal, map_zero]

/-- The Jacobian chart factor `X_a * ∂_i F` on the `c`-th affine chart of `genericCurveScheme`. -/
def curveChartFactor (c : Fin 2) (ia : ChartIdx) : curveAffineRing c :=
  curveAffineQuotient c (X ia.1.2 * pderiv ia.1.1 pfaffianGenericF)

/-- The Jacobian chart factor viewed as a regular section on `genericCurveOpen c`. -/
def curveChartFactorSec (c : Fin 2) (ia : ChartIdx) : Sec curveToK (genericCurveOpen c) :=
  curveChartSecEquiv c (curveChartFactor c ia)

lemma curveChartFactorSec_eq (c : Fin 2) (ia : ChartIdx) :
    curveChartFactorSec c ia =
      curveCoordSec c ia.1.2 * MvPolynomial.aeval (curveCoordSec c) (pderiv ia.1.1 QcrSymbols.genericF) := by
  rw [curveChartFactorSec, curveChartFactor, map_mul, map_mul, aeval_curveCoordSec_eq]
  change curveCoordSec c ia.1.2 *
      curveChartSecEquiv c (curveAffineQuotient c (pderiv ia.1.1 (MvPolynomial.map genericToPfaffian QcrSymbols.genericF))) =
    curveCoordSec c ia.1.2 *
      curveChartSecEquiv c (curveAffineQuotient c (MvPolynomial.map genericToPfaffian (pderiv ia.1.1 QcrSymbols.genericF)))
  rw [MvPolynomial.pderiv_map]

/-- The basic open `D(X_a * ∂_i F) ⊆ genericCurveOpen c`. -/
def curveJacobianOpenPair (c : Fin 2) (ia : ChartIdx) : genericCurveScheme.Opens :=
  genericCurveScheme.basicOpen (curveChartFactorSec c ia)

lemma curveJacobianOpenPair_le (c : Fin 2) (ia : ChartIdx) :
    curveJacobianOpenPair c ia ≤ genericCurveOpen c :=
  genericCurveScheme.basicOpen_le (curveChartFactorSec c ia)

lemma curveJacobianOpenPair_isAffine (c : Fin 2) (ia : ChartIdx) :
    IsAffineOpen (curveJacobianOpenPair c ia) :=
  (genericCurveOpen_isAffine c).basicOpen (curveChartFactorSec c ia)

/-- The 60 basic opens `D(X_a * ∂_i F) ⊆ genericCurveOpen c` cover `genericCurveScheme`. -/
lemma curveJacobianOpenPair_cover :
    ⨆ (idx : Fin 2 × ChartIdx), curveJacobianOpenPair idx.1 idx.2 = ⊤ := by
  apply le_antisymm le_top
  intro x _
  have hx : x ∈ ⨆ c : Fin 2, genericCurveOpen c := by rw [genericCurveOpen_cover]; trivial
  obtain ⟨c, hxc⟩ := Opens.mem_iSup.mp hx
  obtain ⟨y, rfl⟩ : ∃ y : curveAffineScheme c, (genericCurveChart c).base y = x := hxc
  let P : Ideal (MvPolynomial (Fin 6) PfaffianField) :=
    Ideal.comap (curveAffineQuotient c).toRingHom y.asIdeal
  have _ : y.asIdeal.IsPrime := y.isPrime
  have _ : P.IsPrime := Ideal.comap_isPrime _ _
  have hFP : pfaffianGenericF ∈ P := by
    change curveAffineQuotient c pfaffianGenericF ∈ y.asIdeal
    rw [curveAffineQuotient_curve c pfaffianGenericF pfaffianGenericF_mem_curveIdeal]
    exact y.asIdeal.zero_mem
  have hproj : ∃ k : Fin 6, X k ∉ P := by
    by_contra hall
    push Not at hall
    have hform : projectionForms c ∈ P := by
      fin_cases c <;>
        exact P.add_mem (P.add_mem (hall _) (hall _)) (hall _)
    have h1 : (1 : curveAffineRing c) ∈ y.asIdeal := by
      simpa [P, curveAffineQuotient_normalization c] using hform
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨ia, hia⟩ :=
    exists_chart_of_prime pfaffianGenericF pfaffianGenericF_homogeneous pfaffianGenericF_smooth
      P hFP hproj
  refine Opens.mem_iSup.mpr ⟨(c, ia), ?_⟩
  exact (@openImmersionSpecSecEquiv_mem_basicOpen GenericField (curveAffineRing c) _ _
    (curveAffineAlgK c) genericCurveScheme curveToK (genericCurveChart c) inferInstance
    (genericCurveOpen c) rfl ((curveAffineStrHom c).comp genericToPfaffian) (fun _ ↦ rfl)
    (curveChart_comp_toK c) (curveChartFactor c ia) y).mpr hia

/-- Explicit bijection between `ChartIdx` and `Fin 6 × Fin 5` avoiding `Fintype.equivFinOfCardEq`. -/
def chartIdxEquiv : ChartIdx ≃ Fin 6 × Fin 5 where
  toFun p := (p.1.1, if h : p.1.2.1 < p.1.1.1 then ⟨p.1.2.1, by omega⟩
    else ⟨p.1.2.1 - 1, by have := p.2; have := p.1.1.2; have := p.1.2.2; omega⟩)
  invFun q := ⟨(q.1, q.1.succAbove q.2), (Fin.succAbove_ne q.1 q.2).symm⟩
  left_inv := by decide
  right_inv := by decide

/-- Fixed explicit bijection between `Fin 60` and the 60 pairs `(chart c ∈ Fin 2, Jacobian chart ia)`. -/
def curveCoverEquiv : Fin 60 ≃ Fin 2 × ChartIdx :=
  ((Equiv.prodCongr (Equiv.refl (Fin 2)) chartIdxEquiv).trans
    ((Equiv.prodAssoc (Fin 2) (Fin 6) (Fin 5)).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 5))).trans finProdFinEquiv))).symm

/-- The 60-open affine Jacobian cover of `genericCurveScheme`. -/
def curveJacobianCover : FinAffineCover genericCurveScheme where
  m := 60
  open_ i := curveJacobianOpenPair (curveCoverEquiv i).1 (curveCoverEquiv i).2
  isAffine i := curveJacobianOpenPair_isAffine (curveCoverEquiv i).1 (curveCoverEquiv i).2
  covers := by
    apply le_antisymm le_top
    rw [← curveJacobianOpenPair_cover]
    exact iSup_le fun idx ↦
      le_iSup_of_le (curveCoverEquiv.symm idx) (by simp)

/-- On the overlap `curveOpen0 ⊓ curveOpen1`, `curveCoordSec 1 k` is a unit multiple of `curveCoordSec 0 k`. -/
lemma curveCoordSec_overlap_unit :
    ∃ u : (Sec curveToK (curveOpen0 ⊓ curveOpen1))ˣ, ∀ k : Fin 6,
      secRes curveToK (inf_le_right : curveOpen0 ⊓ curveOpen1 ≤ curveOpen1) (curveCoordSec 1 k) =
        (u : Sec curveToK (curveOpen0 ⊓ curveOpen1)) *
          secRes curveToK (inf_le_left : curveOpen0 ⊓ curveOpen1 ≤ curveOpen0) (curveCoordSec 0 k) := by
  let inv0 : curveOverlapRing := (↑(curveOverlap_coordinate0_isUnit.unit⁻¹) : curveOverlapRing)
  have hu : IsUnit inv0 := curveOverlap_coordinate0_isUnit.unit⁻¹.isUnit
  refine ⟨(hu.map (curveOverlapSecEquiv).toRingHom).unit, fun k ↦ ?_⟩
  rw [curveCoordSec, curveCoordSec, curveOverlapSecEquiv_res1, curveOverlapSecEquiv_res0]
  have hmul : curveOverlapMap0 curveAffineCoordinate0 * curveOverlapChart1Map (curveCoord 1 k) =
      curveOverlapMap0 (curveCoord 0 k) := by
    have h1 : curveOverlapChange0 (curveOverlapPolynomialMap 1 (X k)) =
        curveOverlapInverse 0 * curveOverlapPolynomialMap 0 (X k) :=
      curveOverlapChange0_X k
    have h2 : curveOverlapLocalizationMap 0 (curveAffineOtherCoordinate 0) *
        curveOverlapChange0 (curveOverlapPolynomialMap 1 (X k)) =
        curveOverlapPolynomialMap 0 (X k) := by
      rw [h1, ← mul_assoc, curveOverlapInverse_mul 0, one_mul]
    exact h2
  have h1 : curveOverlapChart1Map (curveCoord 1 k) = inv0 * curveOverlapMap0 (curveCoord 0 k) := by
    have := congrArg (inv0 * ·) hmul
    have hcancel : inv0 * curveOverlapMap0 curveAffineCoordinate0 = 1 := by
      have hu0 : (curveOverlap_coordinate0_isUnit.unit : curveOverlapRing) =
          curveOverlapMap0 curveAffineCoordinate0 := curveOverlap_coordinate0_isUnit.unit_spec
      rw [← hu0]
      exact curveOverlap_coordinate0_isUnit.unit.inv_mul
    rw [← mul_assoc, hcancel, one_mul] at this
    exact this
  rw [h1, map_mul]
  rfl

/-- For any two affine charts `c₀, c₁ : Fin 2` and any open `W ≤ genericCurveOpen c₀ ⊓ genericCurveOpen c₁`,
the restricted coordinates from `c₁` are a unit scalar multiple of those from `c₀`. -/
lemma curveCoordSec_rescale {W : genericCurveScheme.Opens} {c₀ c₁ : Fin 2}
    (h₀ : W ≤ genericCurveOpen c₀) (h₁ : W ≤ genericCurveOpen c₁) :
    ∃ u : (Sec curveToK W)ˣ, ∀ k : Fin 6,
      secRes curveToK h₁ (curveCoordSec c₁ k) =
        (u : Sec curveToK W) * secRes curveToK h₀ (curveCoordSec c₀ k) := by
  have hfin (c : Fin 2) : c = 0 ∨ c = 1 := match c with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases hfin c₀ with rfl | rfl <;> rcases hfin c₁ with rfl | rfl
  · exact ⟨1, fun _ ↦ (one_mul _).symm⟩
  · obtain ⟨u, hu⟩ := curveCoordSec_overlap_unit
    have hW : W ≤ curveOpen0 ⊓ curveOpen1 := le_inf h₀ h₁
    refine ⟨Units.map (secRes curveToK hW).toMonoidHom u, fun k ↦ ?_⟩
    have hres := congrArg (secRes curveToK hW) (hu k)
    rw [secRes_comp_apply, map_mul, secRes_comp_apply] at hres
    exact hres
  · obtain ⟨u, hu⟩ := curveCoordSec_overlap_unit
    have hW : W ≤ curveOpen0 ⊓ curveOpen1 := le_inf h₁ h₀
    refine ⟨Units.map (secRes curveToK hW).toMonoidHom u⁻¹, fun k ↦ ?_⟩
    have hres := congrArg (secRes curveToK hW) (hu k)
    rw [secRes_comp_apply, map_mul, secRes_comp_apply] at hres
    have hmul := congrArg (secRes curveToK hW (↑u⁻¹) * ·) hres
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
    exact hmul.symm
  · exact ⟨1, fun _ ↦ (one_mul _).symm⟩

/-- Auxiliary homogeneity evaluation under scalar rescaling `k ↦ u * z k`. -/
private lemma aeval_mul_const_homogeneous {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (u : A) (z : Fin 6 → A) (P : MvPolynomial (Fin 6) R) {d : ℕ} (hP : P.IsHomogeneous d) :
    MvPolynomial.aeval (fun k ↦ u * z k) P = u ^ d * MvPolynomial.aeval z P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hs)
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hdeg, mul_left_comm]

/-- Coordinates from `α 0` restricted to `opensInter curveJacobianCover.open_ α`. -/
def curvePairCoord (α : Fin 2 → Fin 60) (k : Fin 6) :
    Sec curveToK (opensInter curveJacobianCover.open_ α) :=
  secRes curveToK
    ((opensInter_le curveJacobianCover.open_ α 0).trans
      (curveJacobianOpenPair_le (curveCoverEquiv (α 0)).1 (curveCoverEquiv (α 0)).2))
    (curveCoordSec (curveCoverEquiv (α 0)).1 k)

private lemma curvePairCoord_aeval (α : Fin 2 → Fin 60) (P : MvPolynomial (Fin 6) GenericField) :
    MvPolynomial.aeval (curvePairCoord α) P =
      secRes curveToK
        ((opensInter_le curveJacobianCover.open_ α 0).trans
          (curveJacobianOpenPair_le (curveCoverEquiv (α 0)).1 (curveCoverEquiv (α 0)).2))
        (MvPolynomial.aeval (curveCoordSec (curveCoverEquiv (α 0)).1) P) :=
  (algHom_aeval_comp _ _ P).symm

private lemma curvePairCoord_fac0 (α : Fin 2 → Fin 60) :
    IsUnit (curvePairCoord α (curveCoverEquiv (α 0)).2.1.2 *
      MvPolynomial.aeval (curvePairCoord α) (pderiv (curveCoverEquiv (α 0)).2.1.1 QcrSymbols.genericF)) := by
  have hu := isUnit_secRes_of_le_basicOpen curveToK
    (genericCurveOpen_isAffine (curveCoverEquiv (α 0)).1)
    (curveChartFactorSec (curveCoverEquiv (α 0)).1 (curveCoverEquiv (α 0)).2)
    (opensInter_le curveJacobianCover.open_ α 0)
  have heq : secRes curveToK ((opensInter_le curveJacobianCover.open_ α 0).trans
      (curveJacobianOpenPair_le (curveCoverEquiv (α 0)).1 (curveCoverEquiv (α 0)).2))
      (curveChartFactorSec (curveCoverEquiv (α 0)).1 (curveCoverEquiv (α 0)).2) =
      curvePairCoord α (curveCoverEquiv (α 0)).2.1.2 *
        MvPolynomial.aeval (curvePairCoord α) (pderiv (curveCoverEquiv (α 0)).2.1.1 QcrSymbols.genericF) := by
    rw [curveChartFactorSec_eq, map_mul, ← curvePairCoord_aeval]; rfl
  exact heq ▸ hu

private lemma curvePairCoord_fac1 (α : Fin 2 → Fin 60) :
    IsUnit (curvePairCoord α (curveCoverEquiv (α 1)).2.1.2 *
      MvPolynomial.aeval (curvePairCoord α) (pderiv (curveCoverEquiv (α 1)).2.1.1 QcrSymbols.genericF)) := by
  let W := opensInter curveJacobianCover.open_ α
  let c₀ := (curveCoverEquiv (α 0)).1
  let c₁ := (curveCoverEquiv (α 1)).1
  let jb := (curveCoverEquiv (α 1)).2
  have hle1 : W ≤ curveJacobianOpenPair c₁ jb := opensInter_le curveJacobianCover.open_ α 1
  have h0 : W ≤ genericCurveOpen c₀ :=
    (opensInter_le curveJacobianCover.open_ α 0).trans (curveJacobianOpenPair_le _ _)
  have h1 : W ≤ genericCurveOpen c₁ := hle1.trans (curveJacobianOpenPair_le _ _)
  have hu1 := isUnit_secRes_of_le_basicOpen curveToK (genericCurveOpen_isAffine c₁)
    (curveChartFactorSec c₁ jb) hle1
  obtain ⟨u, hu⟩ := curveCoordSec_rescale h0 h1
  have hz1_eq : (fun k ↦ secRes curveToK h1 (curveCoordSec c₁ k)) =
      fun k ↦ (u : Sec curveToK W) * curvePairCoord α k := funext hu
  have heq : secRes curveToK h1 (curveChartFactorSec c₁ jb) =
      (u : Sec curveToK W) ^ 6 *
        (curvePairCoord α jb.1.2 * MvPolynomial.aeval (curvePairCoord α) (pderiv jb.1.1 QcrSymbols.genericF)) := by
    rw [curveChartFactorSec_eq, map_mul, algHom_aeval_comp, hu jb.1.2, hz1_eq,
      aeval_mul_const_homogeneous (u : Sec curveToK W) (curvePairCoord α) _
        genericF_homogeneous.pderiv, mul_mul_mul_comm, ← pow_succ']
    rfl
  exact (IsUnit.mul_iff.mp (heq ▸ hu1)).2

/-- For any `α : Fin 2 → Fin 60`, the coordinates from `α 0` define a `PairPoint` for the pair
of Jacobian charts `((curveCoverEquiv (α 0)).2, (curveCoverEquiv (α 1)).2)` on `opensInter`. -/
def curvePairPoint (α : Fin 2 → Fin 60) :
    PairPoint QcrSymbols.genericF
      (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2
      (Sec curveToK (opensInter curveJacobianCover.open_ α)) where
  coord := curvePairCoord α
  equation := by rw [curvePairCoord_aeval, aeval_curveCoordSec_genericF, map_zero]
  leftUnit := (IsUnit.mul_iff.mp (curvePairCoord_fac0 α)).1.unit
  rightUnit := (IsUnit.mul_iff.mp (curvePairCoord_fac1 α)).1.unit
  left_spec := (IsUnit.mul_iff.mp (curvePairCoord_fac0 α)).1.unit_spec.symm
  right_spec := (IsUnit.mul_iff.mp (curvePairCoord_fac1 α)).1.unit_spec.symm
  left_partial := (IsUnit.mul_iff.mp (curvePairCoord_fac0 α)).2
  right_partial := (IsUnit.mul_iff.mp (curvePairCoord_fac1 α)).2

private lemma cancel_rescaled_smul {B E : Type*} [CommRing B] [AddCommGroup E] [Module B E]
    {S : Submodule B E} (u : B) (hu : IsUnit u) (fi fj p : B) (g ω : S)
    (h : ((u ^ 5 * fi) * (u ^ 5 * fj)) • g = (u ^ 6 * p) • (u ^ 4 • ω)) :
    (fi * fj) • g = p • ω := by
  apply Subtype.ext
  apply unit_scalar_injective (M := E) (hu.pow 10)
  have h' : ((u ^ 5 * fi) * (u ^ 5 * fj)) • g.1 = (u ^ 6 * p) • (u ^ 4 • ω.1) :=
    congrArg Subtype.val h
  change u ^ 10 • ((fi * fj) • g.1) = u ^ 10 • (p • ω.1)
  rw [smul_smul, smul_smul]
  rw [show u ^ 10 * (fi * fj) = (u ^ 5 * fi) * (u ^ 5 * fj) by
    rw [mul_mul_mul_comm, ← pow_add], h', smul_smul,
    show (u ^ 6 * p) * u ^ 4 = u ^ 10 * p by rw [mul_right_comm, ← pow_add]]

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
  have hm1 : fi * fj * fk = fj * (fi * fk) := by rw [mul_assoc, mul_left_comm]
  have hm2 : fi * fj * fk = fk * (fi * fj) := mul_comm _ fk
  change (fi * fj * fk) • (ω₀.1 - ω₁.1 + ω₂.1) = (fi * fj * fk) • (0 : E)
  rw [smul_zero, smul_add, smul_sub]
  have t0 : (fi * fj * fk) • ω₀.1 = p • (fi • e₀.1) := by
    rw [mul_assoc, mul_smul, h₀', smul_comm]
  have t1 : (fi * fj * fk) • ω₁.1 = p • (fj • e₁.1) := by
    rw [hm1, mul_smul, h₁', smul_comm]
  have t2 : (fi * fj * fk) • ω₂.1 = p • (fk • e₂.1) := by
    rw [hm2, mul_smul, h₂', smul_comm]
  rw [t0, t1, t2, ← smul_sub, ← smul_add,
    show fi • e₀.1 - fj • e₁.1 + fk • e₂.1 = 0 from congrArg Subtype.val hgrad, smul_zero]

private lemma smul_eq_of_eq {B M : Type*} [SMul B M] {a a' b b' : B} {x y y' : M}
    (ha : a = a') (hb : b = b') (hy : y = y') (h : a • x = b • y) : a' • x = b' • y' := by
  subst ha; subst hb; subst hy; exact h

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
  have hf_coord : (fun k ↦ f (overlapCoord F ia jb k)) = (u : B) • z₀ := by
    funext k
    change r (p.overlapMap hF (overlapCoord F ia jb k)) = (u : B) * z₀ k
    rw [p.overlapMap_coord hF k, map_mul, hw k, ← mul_assoc]; rfl
  have hf_aeval (Q : MvPolynomial (Fin 6) K) {d : ℕ} (hQ : Q.IsHomogeneous d) :
      f (MvPolynomial.aeval (overlapCoord F ia jb) Q) = (u : B) ^ d * MvPolynomial.aeval z₀ Q := by
    rw [algHom_aeval_comp, hf_coord]
    exact aeval_mul_const_homogeneous (u : B) z₀ Q hQ
  have hclear' := smul_eq_of_eq
    (congrArg₂ (· * ·) (hf_aeval _ hF.pderiv) (hf_aeval _ hF.pderiv))
    (hf_aeval P hP)
    ((congrArg (fun g ↦ evaluatedEulerTwo K g ia.1.1 jb.1.1) hf_coord).trans
      (evaluatedEulerTwo_rescale (u : B) z₀ ia.1.1 jb.1.1))
    (gamma_pullback_denominator_clears F P ia jb f)
  exact hcomp.symm ▸ cancel_rescaled_smul (u : B) u.isUnit _ _ _ _ _ hclear'

/-- Abstract triple-cocycle vanishing for three `PairPoint`s whose restricted coordinates
agree with a common tuple `z₀` up to a unit on the first face. -/
private lemma pairPoint_triple_cocycle_abstract
    {K A₀ A₁ A₂ B : Type} [CommRing K] [CommRing A₀] [CommRing A₁] [CommRing A₂] [CommRing B]
    [Algebra K A₀] [Algebra K A₁] [Algebra K A₂] [Algebra K B]
    (F P : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 6) (hP : P.IsHomogeneous 6)
    (ia jb kc : ChartIdx)
    (p₀ : PairPoint F jb kc A₀) (p₁ : PairPoint F ia kc A₁) (p₂ : PairPoint F ia jb A₂)
    (r₀ : A₀ →ₐ[K] B) (r₁ : A₁ →ₐ[K] B) (r₂ : A₂ →ₐ[K] B)
    (z₀ : Fin 6 → B) (w₁ : Bˣ)
    (hw₀ : ∀ k, r₀ (p₀.coord k) = (w₁ : B) * z₀ k)
    (hw₁ : ∀ k, r₁ (p₁.coord k) = z₀ k)
    (hw₂ : ∀ k, r₂ (p₂.coord k) = z₀ k) :
    deRhamMap r₀ 3 (deRhamMap (p₀.overlapMap hF) 3 (gamma F P jb kc)) -
      deRhamMap r₁ 3 (deRhamMap (p₁.overlapMap hF) 3 (gamma F P ia kc)) +
      deRhamMap r₂ 3 (deRhamMap (p₂.overlapMap hF) 3 (gamma F P ia jb)) = 0 := by
  have hres1 : (fun k ↦ r₁ (p₁.coord k)) = z₀ := funext hw₁
  have hres2 : (fun k ↦ r₂ (p₂.coord k)) = z₀ := funext hw₂
  have haeval1 (Q : MvPolynomial (Fin 6) K) : r₁ (MvPolynomial.aeval p₁.coord Q) = MvPolynomial.aeval z₀ Q := by
    rw [algHom_aeval_comp, hres1]
  have haeval2 (Q : MvPolynomial (Fin 6) K) : r₂ (MvPolynomial.aeval p₂.coord Q) = MvPolynomial.aeval z₀ Q := by
    rw [algHom_aeval_comp, hres2]
  have heq : MvPolynomial.aeval z₀ F = 0 := by
    rw [← haeval2 F, p₂.equation, map_zero]
  have hfi : IsUnit (MvPolynomial.aeval z₀ (pderiv ia.1.1 F)) :=
    haeval2 _ ▸ p₂.left_partial.map r₂.toRingHom
  have hfj : IsUnit (MvPolynomial.aeval z₀ (pderiv jb.1.1 F)) :=
    haeval2 _ ▸ p₂.right_partial.map r₂.toRingHom
  have hfk : IsUnit (MvPolynomial.aeval z₀ (pderiv kc.1.1 F)) :=
    haeval1 _ ▸ p₁.right_partial.map r₁.toRingHom
  exact triple_smul_vanish _ _ _ _ hfi hfj hfk _ _ _ _ _ _
    (pairPoint_gamma_clears_abstract F P hF hP jb kc p₀ r₀ z₀ w₁ hw₀)
    (pairPoint_gamma_clears_abstract F P hF hP ia kc p₁ r₁ z₀ 1
      (fun k ↦ by rw [Units.val_one, one_mul]; exact hw₁ k))
    (pairPoint_gamma_clears_abstract F P hF hP ia jb p₂ r₂ z₀ 1
      (fun k ↦ by rw [Units.val_one, one_mul]; exact hw₂ k))
    (hypersurface_evaluatedEulerTwo_gradient z₀ F hF heq ia.1.1 jb.1.1 kc.1.1)

/-- The pulled-back Griffiths 1-cochain on `curveJacobianCover` for any homogeneous degree-6
polynomial `P : MvPolynomial (Fin 6) GenericField`. -/
def pullbackGammaOf (P : MvPolynomial (Fin 6) GenericField) :
    cechObj curveToK curveJacobianCover.open_ 3 1 :=
  fun α ↦
    deRhamMap ((curvePairPoint α).overlapMap genericF_homogeneous) 3
      (gamma QcrSymbols.genericF P (curveCoverEquiv (α 0)).2 (curveCoverEquiv (α 1)).2)

private lemma fin3_alt_sum {M : Type*} [AddCommGroup M] (f : Fin 3 → M) :
    (∑ k : Fin 3, (-1 : ℤ) ^ k.1 • f k) = f 0 - f 1 + f 2 := by
  rw [Fin.sum_univ_three]
  simp [sub_eq_add_neg]

/-- **Čech cocycle theorem:** For every homogeneous degree-6 polynomial `P`, the pulled-back
Griffiths cochain `pullbackGammaOf P` is Čech-closed on the 60-open affine cover `curveJacobianCover`. -/
theorem pullbackGammaOf_closed (P : MvPolynomial (Fin 6) GenericField) (hP : P.IsHomogeneous 6) :
    cechDiff curveToK curveJacobianCover.open_ 3 1 (pullbackGammaOf P) = 0 := by
  funext β
  let V := opensInter curveJacobianCover.open_ β
  let c0 := (curveCoverEquiv (β 0)).1
  have hle0 : V ≤ genericCurveOpen c0 :=
    (opensInter_le curveJacobianCover.open_ β 0).trans (curveJacobianOpenPair_le c0 _)
  have hV_c1 : V ≤ genericCurveOpen (curveCoverEquiv (β 1)).1 :=
    (opensInter_le curveJacobianCover.open_ β 1).trans (curveJacobianOpenPair_le _ _)
  obtain ⟨w1, hw1⟩ := curveCoordSec_rescale hle0 hV_c1
  refine (fin3_alt_sum fun k : Fin 3 ↦
    deRhamSecRes curveToK (opensInter_le_face curveJacobianCover.open_ β k) 3
      (pullbackGammaOf P (β ∘ k.succAbove))).trans ?_
  exact pairPoint_triple_cocycle_abstract QcrSymbols.genericF P genericF_homogeneous hP
    (curveCoverEquiv (β 0)).2 (curveCoverEquiv (β 1)).2 (curveCoverEquiv (β 2)).2
    (curvePairPoint (β ∘ (0 : Fin 3).succAbove))
    (curvePairPoint (β ∘ (1 : Fin 3).succAbove))
    (curvePairPoint (β ∘ (2 : Fin 3).succAbove))
    (secRes curveToK (opensInter_le_face curveJacobianCover.open_ β 0))
    (secRes curveToK (opensInter_le_face curveJacobianCover.open_ β 1))
    (secRes curveToK (opensInter_le_face curveJacobianCover.open_ β 2))
    (fun k ↦ secRes curveToK hle0 (curveCoordSec c0 k)) w1
    (fun k ↦ (secRes_comp_apply curveToK _ _ _).trans (hw1 k))
    (fun k ↦ secRes_comp_apply curveToK _ _ _)
    (fun k ↦ secRes_comp_apply curveToK _ _ _)

/-- Pullback of the 33-member Griffiths frame `gammaFrame genericF a` to a Čech 1-cocycle on
`curveJacobianCover`. -/
def pullbackGamma (a : Fin 33) : cechObj curveToK curveJacobianCover.open_ 3 1 :=
  pullbackGammaOf (orbitPoly GenericField (B6 a))

/-- Each of the 33 pulled-back Griffiths frame cochains is Čech-closed on `curveJacobianCover`. -/
theorem pullbackGamma_closed (a : Fin 33) :
    cechDiff curveToK curveJacobianCover.open_ 3 1 (pullbackGamma a) = 0 :=
  pullbackGammaOf_closed _ (numeratorSector_homogeneous _ (frameNumerator_sector a))

/-- Coherent Čech cohomology class `[g^* γ_a] ∈ H¹(C_L, Ω³_{C_L/K})` for each `a : Fin 33`. -/
def pullbackGammaClass (a : Fin 33) : H_cech curveToK curveJacobianCover 3 1 :=
  (cechFormComplex curveToK curveJacobianCover 3).mkH 1
    (pullbackGamma a) (pullbackGamma_closed a)

/-- The `K`-linear map sending a 33-tuple of coefficients to the corresponding linear combination
of pulled-back Griffiths classes in `H¹(C_L, Ω³_{C_L/K})`. -/
def pullbackGammaLinear :
    (Fin 33 → GenericField) →ₗ[GenericField] H_cech curveToK curveJacobianCover 3 1 where
  toFun c := ∑ a : Fin 33, c a • pullbackGammaClass a
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' k c := by simp [Finset.smul_sum, smul_smul]

end JacobianPullback

/-! ## Section 3: Top-Degree Basis, Horizontal Laurent Expansion, and Curve Trace Forms -/

section RatFuncExpansion

open QcrPfaffianFamily QcrSymbols HodgeComputer.CechDeRham
open scoped TensorProduct Polynomial LaurentSeries

/-- The unique index in `Set.powersetCard (Fin 2) 2`. -/
def pfaffianTopIdx : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, by simp⟩

lemma pfaffianTopIdx_eq (s : Set.powersetCard (Fin 2) 2) : s = pfaffianTopIdx := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (by simp)

/-- The canonical top-degree basis vector `D(u_40) ∧ D(u_41)` of `deRhamModule GenericField PfaffianField 2`. -/
def pfaffianTopForm : deRhamModule GenericField PfaffianField 2 :=
  pfaffianDeRhamBasis 2 pfaffianTopIdx

lemma pfaffianTopForm_eq :
    pfaffianTopForm =
      exteriorPower.ιMulti PfaffianField 2
        (fun j ↦ KaehlerDifferential.D GenericField PfaffianField
          (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X (Fin.natAdd 40 j)))) :=
  pfaffianDeRhamBasis_top

/-- Coordinate extraction `Ω²_{L/K} →ₗ[L] L` in the rank-1 basis `{D(u_40) ∧ D(u_41)}`. -/
def pfaffianTopCoord : deRhamModule GenericField PfaffianField 2 →ₗ[PfaffianField] PfaffianField :=
  (pfaffianDeRhamBasis 2).coord pfaffianTopIdx

lemma pfaffianTopForm_smul_eq (ω : deRhamModule GenericField PfaffianField 2) :
    ω = pfaffianTopCoord ω • pfaffianTopForm := by
  have h := ((pfaffianDeRhamBasis 2).sum_repr ω).symm
  rw [Fintype.sum_eq_single pfaffianTopIdx (fun s hs ↦ absurd (pfaffianTopIdx_eq s) hs)] at h
  exact h

@[simp] lemma pfaffianTopCoord_topForm : pfaffianTopCoord pfaffianTopForm = 1 := by
  simp [pfaffianTopCoord, pfaffianTopForm]

lemma pfaffianTopCoord_eq_zero_iff (ω : deRhamModule GenericField PfaffianField 2) :
    pfaffianTopCoord ω = 0 ↔ ω = 0 := by
  constructor
  · intro h
    rw [pfaffianTopForm_smul_eq ω, h, zero_smul]
  · intro h
    rw [h, map_zero]

lemma pfaffianTopForm_ne_zero : pfaffianTopForm ≠ 0 :=
  (pfaffianDeRhamBasis 2).ne_zero pfaffianTopIdx

private lemma poly_eq_zero_of_eval_nat {L : Type*} [Field L] [CharZero L]
    (P : Polynomial L) (h : ∀ n : ℕ, P.eval (n : L) = 0) : P = 0 := by
  by_contra hP
  have hinf : Set.Infinite {x : L | P.IsRoot x} :=
    (Set.infinite_range_of_injective (Nat.cast_injective (R := L))).mono (by
      rintro _ ⟨n, rfl⟩; exact h n)
  exact hinf (Polynomial.finite_setOfPred_isRoot hP)

private lemma eval_D_eq_zero {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (a : L) (da : KaehlerDifferential.D K L a = 0)
    (c : Fin 3 → Polynomial L) (x₀ x₁ : L)
    (hc : c 0 • KaehlerDifferential.D K (Polynomial L) (Polynomial.C x₀) +
          c 1 • KaehlerDifferential.D K (Polynomial L) (Polynomial.C x₁) +
          c 2 • KaehlerDifferential.D K (Polynomial L) Polynomial.X = 0) :
    (c 0).eval a • KaehlerDifferential.D K L x₀ +
      (c 1).eval a • KaehlerDifferential.D K L x₁ = 0 := by
  let _ : Module (Polynomial L) (KaehlerDifferential K L) :=
    Module.compHom (KaehlerDifferential K L) (Polynomial.evalRingHom a)
  have _ : IsScalarTower K (Polynomial L) (KaehlerDifferential K L) :=
    ⟨fun k P ω ↦ by
      change (k • P).eval a • ω = k • (P.eval a • ω)
      rw [Algebra.smul_def, Polynomial.eval_mul]
      change (Polynomial.eval a (Polynomial.C (algebraMap K L k)) * P.eval a) • ω = _
      rw [Polynomial.eval_C, mul_smul, algebraMap_smul]⟩
  let D : Derivation K (Polynomial L) (KaehlerDifferential K L) :=
    { toFun := fun P ↦ KaehlerDifferential.D K L (P.eval a)
      map_add' := fun P Q ↦ by rw [Polynomial.eval_add, map_add]
      map_smul' := fun k P ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Polynomial.eval_mul]
        change KaehlerDifferential.D K L (Polynomial.eval a (Polynomial.C (algebraMap K L k)) * P.eval a) = _
        rw [Polynomial.eval_C, ← Algebra.smul_def, (KaehlerDifferential.D K L).map_smul]
      map_one_eq_zero' := by
        change KaehlerDifferential.D K L ((1 : Polynomial L).eval a) = 0
        rw [Polynomial.eval_one, Derivation.map_one_eq_zero]
      leibniz' := fun P Q ↦ by
        change KaehlerDifferential.D K L ((P * Q).eval a) =
          P.eval a • KaehlerDifferential.D K L (Q.eval a) + Q.eval a • KaehlerDifferential.D K L (P.eval a)
        rw [Polynomial.eval_mul, Derivation.leibniz] }
  have h := congrArg D.liftKaehlerDifferential hc
  simp only [map_add, map_zero, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h
  change (c 0).eval a • KaehlerDifferential.D K L ((Polynomial.C x₀).eval a) +
    (c 1).eval a • KaehlerDifferential.D K L ((Polynomial.C x₁).eval a) +
    (c 2).eval a • KaehlerDifferential.D K L (Polynomial.X.eval a) = 0 at h
  rwa [Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, da, smul_zero, add_zero] at h

private def polyXDerivAux {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] :
    Derivation K (Polynomial L) (Polynomial L) where
  toFun := Polynomial.derivative
  map_add' _ _ := Polynomial.derivative_add
  map_smul' k P := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    change Polynomial.derivative (Polynomial.C (algebraMap K L k) * P) =
      Polynomial.C (algebraMap K L k) * Polynomial.derivative P
    rw [Polynomial.derivative_C_mul]
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' P Q := by
    change Polynomial.derivative (P * Q) = P * Polynomial.derivative Q + Q * Polynomial.derivative P
    rw [Polynomial.derivative_mul, add_comm, mul_comm Q]

/-- The three basis differentials `{D(u_40), D(u_41), D(t)}` on `PfaffianField[X]`. -/
def polyKaehlerGens : Fin 3 → KaehlerDifferential GenericField (Polynomial PfaffianField) :=
  Fin.append
    (fun j : Fin 2 ↦ KaehlerDifferential.map GenericField GenericField PfaffianField
      (Polynomial PfaffianField) (pfaffianKaehlerBasis j))
    (fun _ : Fin 1 ↦ KaehlerDifferential.D GenericField (Polynomial PfaffianField) Polynomial.X)

private lemma polyKaehlerGens_linearIndependent :
    LinearIndependent (Polynomial PfaffianField) polyKaehlerGens := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  have hleft (j : Fin 2) :
      polyKaehlerGens (Fin.castAdd 1 j) =
        KaehlerDifferential.D GenericField (Polynomial PfaffianField)
          (Polynomial.C (algebraMap PfaffianPoly PfaffianField (MvPolynomial.X (Fin.natAdd 40 j)))) := by
    rw [polyKaehlerGens, Fin.append_left, pfaffianKaehlerBasis_apply j, KaehlerDifferential.map_D]; rfl
  have hright : polyKaehlerGens 2 = KaehlerDifferential.D GenericField (Polynomial PfaffianField) Polynomial.X := by
    change polyKaehlerGens (Fin.natAdd 2 (0 : Fin 1)) = _
    rw [polyKaehlerGens, Fin.append_right]
  change c 0 • polyKaehlerGens (Fin.castAdd 1 (0 : Fin 2)) +
      c 1 • polyKaehlerGens (Fin.castAdd 1 (1 : Fin 2)) + c 2 • polyKaehlerGens 2 = 0 at hc
  rw [hleft 0, hleft 1, hright] at hc
  have h01 (j : Fin 2) : c (Fin.castAdd 1 j) = 0 := by
    refine poly_eq_zero_of_eval_nat (c (Fin.castAdd 1 j)) fun n ↦ ?_
    have hev := eval_D_eq_zero (n : PfaffianField)
      ((KaehlerDifferential.D GenericField PfaffianField).map_natCast n) c _ _ hc
    rw [← pfaffianKaehlerBasis_apply 0, ← pfaffianKaehlerBasis_apply 1] at hev
    have hsum : ∑ k : Fin 2, (c (Fin.castAdd 1 k)).eval (n : PfaffianField) • pfaffianKaehlerBasis k = 0 := by
      rw [Fin.sum_univ_two]; exact hev
    exact Fintype.linearIndependent_iff.mp pfaffianKaehlerBasis.linearIndependent _ hsum j
  refine Fin.lastCases ?_ h01 i
  have hval := congrArg (polyXDerivAux (K := GenericField) (L := PfaffianField)).liftKaehlerDifferential hc
  simp only [map_add, map_zero, map_smul, smul_eq_mul, Derivation.liftKaehlerDifferential_comp_D] at hval
  change c 0 * Polynomial.derivative (Polynomial.C _) + c 1 * Polynomial.derivative (Polynomial.C _) +
    c 2 * Polynomial.derivative Polynomial.X = 0 at hval
  rwa [Polynomial.derivative_C, Polynomial.derivative_C, Polynomial.derivative_X,
    mul_zero, mul_zero, mul_one, zero_add, zero_add] at hval

private lemma polyKaehlerGens_span :
    ⊤ ≤ Submodule.span (Polynomial PfaffianField) (Set.range polyKaehlerGens) := by
  let T := Submodule.span (Polynomial PfaffianField) (Set.range polyKaehlerGens)
  have hc (a : PfaffianField) :
      KaehlerDifferential.D GenericField (Polynomial PfaffianField) (Polynomial.C a) ∈ T := by
    have hm (ω : KaehlerDifferential GenericField PfaffianField) :
        KaehlerDifferential.map GenericField GenericField PfaffianField
          (Polynomial PfaffianField) ω ∈ T := by
      rw [← pfaffianKaehlerBasis.sum_repr ω, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      exact (T.restrictScalars PfaffianField).smul_mem _
        (Submodule.subset_span ⟨Fin.castAdd 1 j, Fin.append_left _ _ j⟩)
    simpa only [KaehlerDifferential.map_D, Polynomial.algebraMap_eq] using
      hm (KaehlerDifferential.D GenericField PfaffianField a)
  have ht : KaehlerDifferential.D GenericField (Polynomial PfaffianField) Polynomial.X ∈ T :=
    Submodule.subset_span ⟨Fin.natAdd 2 (0 : Fin 1), Fin.append_right _ _ 0⟩
  rw [← KaehlerDifferential.span_range_derivation GenericField (Polynomial PfaffianField)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, rfl⟩
  change KaehlerDifferential.D GenericField (Polynomial PfaffianField) P ∈ T
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact T.add_mem hP hQ
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz]
    refine T.add_mem (T.smul_mem _ ?_) (T.smul_mem _ (hc a))
    rw [Derivation.leibniz_pow]
    exact T.nsmul_mem (T.smul_mem _ ht) n

/-- Unconditional rank-3 `PfaffianField[X]`-basis of `Ω¹_{PfaffianField[X] / GenericField}`. -/
def polyKaehlerBasis :
    Module.Basis (Fin 3) (Polynomial PfaffianField)
      (KaehlerDifferential GenericField (Polynomial PfaffianField)) :=
  Module.Basis.mk polyKaehlerGens_linearIndependent polyKaehlerGens_span

/-- The unique top-degree basis vector `D(u_40) ∧ D(u_41) ∧ D(t)` on `PfaffianField[X]`. -/
def polyTopIdx : Set.powersetCard (Fin 3) 3 := ⟨Finset.univ, by simp⟩

lemma polyTopIdx_eq (s : Set.powersetCard (Fin 3) 3) : s = polyTopIdx := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (by simp)

/-- Rank-1 `PfaffianField[X]`-basis of `Ω³_{PfaffianField[X] / GenericField}`. -/
def polyDeRhamBasis3 :
    Module.Basis (Set.powersetCard (Fin 3) 3) (Polynomial PfaffianField)
      (deRhamModule GenericField (Polynomial PfaffianField) 3) :=
  polyKaehlerBasis.exteriorPower 3

/-- The coordinate extraction `Ω³_{PfaffianField[X] / GenericField} →ₗ[PfaffianField[X]] PfaffianField[X]`. -/
def polyTopCoord :
    deRhamModule GenericField (Polynomial PfaffianField) 3 →ₗ[Polynomial PfaffianField]
      Polynomial PfaffianField :=
  polyDeRhamBasis3.coord polyTopIdx

/-- Étale base-change equivalence `RatFunc L ⊗[L[X]] Ω³_{L[X]/K} ≃ₗ[RatFunc L] Ω³_{RatFunc L / K}`. -/
def ratFuncDeRhamBaseChange3 :
    RatFunc PfaffianField ⊗[Polynomial PfaffianField]
        deRhamModule GenericField (Polynomial PfaffianField) 3 ≃ₗ[RatFunc PfaffianField]
      deRhamModule GenericField (RatFunc PfaffianField) 3 := by
  have _ : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
  exact deRhamModuleBaseChange GenericField (Polynomial PfaffianField) (RatFunc PfaffianField) 3

/-- Coordinate extraction `Ω³_{RatFunc L / K} →ₗ[RatFunc L] RatFunc L` in the basis `D(u_40) ∧ D(u_41) ∧ D(t)`. -/
def ratFuncTopCoord :
    deRhamModule GenericField (RatFunc PfaffianField) 3 →ₗ[RatFunc PfaffianField]
      RatFunc PfaffianField :=
  ((Algebra.linearMap (Polynomial PfaffianField) (RatFunc PfaffianField)).liftBaseChange
      (RatFunc PfaffianField)).comp
    ((polyTopCoord.baseChange (RatFunc PfaffianField)).comp
      ratFuncDeRhamBaseChange3.symm.toLinearMap)

lemma ratFuncTopCoord_map_poly (ω : deRhamModule GenericField (Polynomial PfaffianField) 3) :
    ratFuncTopCoord
        (deRhamMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) (RatFunc PfaffianField)) 3 ω) =
      algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (polyTopCoord ω) := by
  have hbc : ratFuncDeRhamBaseChange3 (1 ⊗ₜ[Polynomial PfaffianField] ω) =
      deRhamMap (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) (RatFunc PfaffianField)) 3 ω := by
    have _ : Algebra.FormallyEtale (Polynomial PfaffianField) (RatFunc PfaffianField) :=
      Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial PfaffianField))
    exact (deRhamModuleBaseChange_tmul GenericField (Polynomial PfaffianField)
      (RatFunc PfaffianField) 3 1 ω).trans (one_smul (RatFunc PfaffianField) _)
  rw [← hbc]
  simp only [ratFuncTopCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
    Algebra.linearMap_apply, one_smul]

/-- `GenericField`-module structure on `deRhamModule GenericField (RatFunc PfaffianField) p`
induced by restriction of scalars along `GenericField →+* RatFunc PfaffianField`. -/
instance ratFuncDeRhamModuleK (p : ℕ) :
    Module GenericField (deRhamModule GenericField (RatFunc PfaffianField) p) :=
  Module.compHom (deRhamModule GenericField (RatFunc PfaffianField) p)
    (algebraMap GenericField (RatFunc PfaffianField))

instance ratFuncDeRhamTowerK (p : ℕ) :
    IsScalarTower GenericField (RatFunc PfaffianField)
      (deRhamModule GenericField (RatFunc PfaffianField) p) where
  smul_assoc k f ω := by
    have hk : k • f = algebraMap GenericField (RatFunc PfaffianField) k * f := Algebra.smul_def k f
    change (k • f) • ω = algebraMap GenericField (RatFunc PfaffianField) k • (f • ω)
    rw [hk, mul_smul]

/-- The canonical embedding `RatFunc PfaffianField →+* LaurentSeries PfaffianField`. -/
def ratFuncToLaurent : RatFunc PfaffianField →+* LaurentSeries PfaffianField :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial PfaffianField))
    (g := (HahnSeries.ofPowerSeries ℤ PfaffianField).comp Polynomial.coeToPowerSeries.ringHom)
    (fun y ↦ IsUnit.mk0 (G₀ := LaurentSeries PfaffianField) _ fun h0 ↦ by
      have h1 : HahnSeries.ofPowerSeries ℤ PfaffianField ((y : Polynomial PfaffianField) : PowerSeries PfaffianField) =
          HahnSeries.ofPowerSeries ℤ PfaffianField 0 := by
        rw [map_zero]
        exact h0
      have hp : (y : Polynomial PfaffianField) = 0 :=
        Polynomial.coe_inj.mp (HahnSeries.ofPowerSeries_injective h1)
      exact nonZeroDivisors.ne_zero y.2 hp)

@[simp] lemma ratFuncToLaurent_poly (P : Polynomial PfaffianField) :
    ratFuncToLaurent (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) P) =
      HahnSeries.ofPowerSeries ℤ PfaffianField (P : PowerSeries PfaffianField) := by
  unfold ratFuncToLaurent
  exact IsLocalization.lift_eq _ P

lemma ratFuncToLaurent_pfaffian (a : PfaffianField) :
    ratFuncToLaurent (algebraMap PfaffianField (RatFunc PfaffianField) a) = HahnSeries.C a := by
  rw [IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) (RatFunc PfaffianField)]
  change ratFuncToLaurent (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField) (Polynomial.C a)) = _
  rw [ratFuncToLaurent_poly]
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

private def laurentSmulMap {K L V : Type} [CommRing K] [CommRing L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V] (v : V) :
    LaurentSeries L →ₗ[K] LaurentSeries V where
  toFun f := f.map (LinearMap.toSpanSingleton L V v).toAddMonoidHom
  map_add' f g := by
    ext n
    change (f.coeff n + g.coeff n) • v = f.coeff n • v + g.coeff n • v
    exact add_smul _ _ _
  map_smul' k f := by
    ext n
    change (k • f).coeff n • v = k • (f.coeff n • v)
    rw [HahnSeries.coeff_smul, smul_assoc]

/-- `GenericField`-linear version of `ratFuncToLaurent`. -/
private def ratFuncToLaurentLinear :
    RatFunc PfaffianField →ₗ[GenericField] LaurentSeries PfaffianField where
  toFun := ratFuncToLaurent
  map_add' := ratFuncToLaurent.map_add
  map_smul' k x := by
    ext n
    simp only [RingHom.id_apply, HahnSeries.coeff_smul]
    rw [Algebra.smul_def (R := GenericField) (A := RatFunc PfaffianField),
      ratFuncToLaurent.map_mul,
      IsScalarTower.algebraMap_apply GenericField PfaffianField (RatFunc PfaffianField),
      ratFuncToLaurent_pfaffian, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    rfl

private def ratFuncTopCoordK :
    deRhamModule GenericField (RatFunc PfaffianField) 3 →ₗ[GenericField] RatFunc PfaffianField where
  toFun := ratFuncTopCoord
  map_add' := ratFuncTopCoord.map_add
  map_smul' k ω :=
    (ratFuncTopCoord.map_smul (algebraMap GenericField (RatFunc PfaffianField) k) ω).trans
      (by rw [RingHom.id_apply, smul_eq_mul,
        ← Algebra.smul_def (R := GenericField) (A := RatFunc PfaffianField)])

/-- Horizontal Laurent expansion `Ω³_{RatFunc L / K} →ₗ[K] LaurentSeries (Ω²_{L/K})`, sending
`f(t) D(u_40) ∧ D(u_41) ∧ D(t)` to the Laurent expansion of `f(t)` times `D(u_40) ∧ D(u_41)`. -/
def ratFuncExpand :
    deRhamModule GenericField (RatFunc PfaffianField) 3 →ₗ[GenericField]
      LaurentSeries (deRhamModule GenericField PfaffianField 2) :=
  (laurentSmulMap (K := GenericField) (L := PfaffianField) pfaffianTopForm).comp
    (ratFuncToLaurentLinear.comp ratFuncTopCoordK)

@[simp] lemma ratFuncExpand_coeff (ω : deRhamModule GenericField (RatFunc PfaffianField) 3) (n : ℤ) :
    (ratFuncExpand ω).coeff n =
      (ratFuncToLaurent (ratFuncTopCoord ω)).coeff n • pfaffianTopForm := rfl

/-- Forms coming from `PfaffianField[X]` are regular at `t = 0`: all negative Laurent coefficients vanish. -/
theorem ratFuncExpand_polynomial
    (ω : deRhamModule GenericField (Polynomial PfaffianField) 3) (n : ℤ) (hn : n < 0) :
    (ratFuncExpand (deRhamMap
      (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) (RatFunc PfaffianField)) 3 ω)).coeff n = 0 := by
  have hc0 : (ratFuncToLaurent (ratFuncTopCoord (deRhamMap
      (IsScalarTower.toAlgHom GenericField (Polynomial PfaffianField) (RatFunc PfaffianField)) 3 ω))).coeff n = 0 := by
    rw [ratFuncTopCoord_map_poly, ratFuncToLaurent_poly]
    cases n with
    | ofNat m => exact absurd hn (not_lt.mpr (Int.natCast_nonneg m))
    | negSucc m =>
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
      rintro ⟨k, _, hk⟩
      change (k : ℤ) = Int.negSucc m at hk
      omega
  exact (congrArg (fun c : PfaffianField ↦ c • pfaffianTopForm) hc0).trans
    (zero_smul PfaffianField pfaffianTopForm)

end RatFuncExpansion

section CurveTraceForms

open QcrPfaffianFamily QcrSymbols QcrCurveIncidence HodgeComputer.CechDeRham

/-- Packaged finite-separable curve-trace data over `RatFunc PfaffianField` for `genericCurveScheme`,
providing the exact inputs required by `TwoOpenResidue.ofFiniteDiffTrace`. -/
structure CurveTraceData where
  E : Type
  [fieldE : Field E]
  [algK : Algebra GenericField E]
  [algF : Algebra (RatFunc PfaffianField) E]
  [tower : IsScalarTower GenericField (RatFunc PfaffianField) E]
  [finDim : FiniteDimensional (RatFunc PfaffianField) E]
  [sep : Algebra.IsSeparable (RatFunc PfaffianField) E]
  generic : Sec curveToK (curveOpen0 ⊓ curveOpen1) →ₐ[GenericField] E
  regular₀ : ∀ (θ : deRhamSec curveToK curveOpen0 3) (n : ℤ), n < 0 →
    (ratFuncExpand (finiteDiffTrace GenericField (RatFunc PfaffianField) E 3
      (deRhamMap generic 3 (deRhamSecRes curveToK inf_le_left 3 θ)))).coeff n = 0
  regularInf : ∀ (θ : deRhamSec curveToK curveOpen1 3) (n : ℤ), -2 < n →
    (ratFuncExpand (finiteDiffTrace GenericField (RatFunc PfaffianField) E 3
      (deRhamMap generic 3 (deRhamSecRes curveToK inf_le_right 3 θ)))).coeff n = 0

attribute [instance] CurveTraceData.fieldE CurveTraceData.algK CurveTraceData.algF
  CurveTraceData.tower CurveTraceData.finDim CurveTraceData.sep

/-- The `TwoOpenResidue` on `genericCurveScheme` constructed via `TwoOpenResidue.ofFiniteDiffTrace`. -/
def CurveTraceData.toResidue (D : CurveTraceData) :
    TwoOpenResidue curveToK curveOpen0 curveOpen1 3
      (deRhamModule GenericField PfaffianField 2) :=
  TwoOpenResidue.ofFiniteDiffTrace
    (K := GenericField) (L := PfaffianField) (F := RatFunc PfaffianField) (E := D.E)
    curveToK curveOpen0 curveOpen1 2 D.generic ratFuncExpand D.regular₀ D.regularInf

/-- The descended Čech curve-trace map `H¹(C_L, Ω³_{C_L/K}) →ₗ[K] Ω²_{L/K}`. -/
def CurveTraceData.curveTraceMap (D : CurveTraceData) :
    H_cech curveToK curveJacobianCover 3 1 →ₗ[GenericField]
      deRhamModule GenericField PfaffianField 2 :=
  curveTrace curveToK curveOpen0_isAffine curveOpen1_isAffine curveJacobianCover 2 D.toResidue

/-- The 33 curve-trace 2-forms `ω_a := Tr_{C_L / L}(g^* γ_a) ∈ deRhamModule GenericField PfaffianField 2`. -/
def traceForm (D : CurveTraceData) (a : Fin 33) :
    deRhamModule GenericField PfaffianField 2 :=
  D.curveTraceMap (pullbackGammaClass a)

/-- The `GenericField`-linear map `(Fin 33 → GenericField) →ₗ[GenericField] Ω²_{L/K}` sending
`c ↦ ∑ a, c a • traceForm D a`. -/
def traceFormLinear (D : CurveTraceData) :
    (Fin 33 → GenericField) →ₗ[GenericField] deRhamModule GenericField PfaffianField 2 :=
  D.curveTraceMap.comp pullbackGammaLinear

lemma traceFormLinear_apply (D : CurveTraceData) (c : Fin 33 → GenericField) :
    traceFormLinear D c = ∑ a : Fin 33, c a • traceForm D a := by
  change D.curveTraceMap (∑ a : Fin 33, c a • pullbackGammaClass a) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ D.curveTraceMap.map_smul (c a) (pullbackGammaClass a)

/-- The target `X_0^3 Y_0^3` curve-trace 2-form `ω := Tr_{C_L / L}(g^* a_A)`. -/
def omega (D : CurveTraceData) : deRhamModule GenericField PfaffianField 2 :=
  traceForm D ⟨28, by decide⟩

/-- Every curve-trace 2-form is closed in `Ω²_{L/K}` (since `Ω³_{L/K} = 0`). -/
theorem traceForm_closed (D : CurveTraceData) (a : Fin 33) :
    deRhamDiff GenericField PfaffianField 2 (traceForm D a) = 0 :=
  curveTrace_closed curveToK curveOpen0_isAffine curveOpen1_isAffine curveJacobianCover 2
    (by rw [pfaffianKaehler_finrank]) D.toResidue (pullbackGammaClass a)

/-- The target curve-trace 2-form `omega D` is closed. -/
theorem omega_closed (D : CurveTraceData) :
    deRhamDiff GenericField PfaffianField 2 (omega D) = 0 :=
  traceForm_closed D ⟨28, by decide⟩

/-- The de Rham cohomology class `[ω] ∈ H²_{dR}(L / K)`. -/
def omegaClass (D : CurveTraceData) :
    (deRhamComplex GenericField PfaffianField).H 2 :=
  (deRhamComplex GenericField PfaffianField).mkH 2 (omega D) (omega_closed D)

/-- Nonvanishing of `[ω]` in `H²_{dR}(L/K)` is equivalent to non-exactness of `ω`. -/
theorem omegaClass_ne_zero_iff_not_exact (D : CurveTraceData) :
    omegaClass D ≠ 0 ↔
      ∀ η : deRhamModule GenericField PfaffianField 1,
        deRhamDiff GenericField PfaffianField 1 η ≠ omega D := by
  let C := deRhamComplex GenericField PfaffianField
  let x : C.obj 2 := omega D
  have hx : C.d 2 x = 0 := omega_closed D
  change C.mkH 2 x hx ≠ 0 ↔ _
  have hmem : x ∈ C.boundaries 2 ↔ ∃ η : C.obj 1, C.d 1 η = x :=
    KComplex.mem_boundaries_succ_iff C 1 x
  rw [ne_eq, KComplex.mkH_eq_zero_iff C 2 x hx, hmem]
  push Not
  rfl

/-- Scalar coordinate of `traceForm D a` in the rank-1 `PfaffianField`-basis `{D(u_40) ∧ D(u_41)}`. -/
def traceCoeff (D : CurveTraceData) (a : Fin 33) : PfaffianField :=
  pfaffianTopCoord (traceForm D a)

/-- Explicit rank-1 expansion `traceForm D a = traceCoeff D a • (D(u_40) ∧ D(u_41))`. -/
theorem traceForm_eq_smul_top (D : CurveTraceData) (a : Fin 33) :
    traceForm D a = traceCoeff D a • pfaffianTopForm :=
  pfaffianTopForm_smul_eq (traceForm D a)

/-- Explicit rank-1 expansion `omega D = traceCoeff D ⟨28, by decide⟩ • (D(u_40) ∧ D(u_41))`. -/
theorem omega_eq_smul_top (D : CurveTraceData) :
    omega D = traceCoeff D ⟨28, by decide⟩ • pfaffianTopForm :=
  traceForm_eq_smul_top D ⟨28, by decide⟩

theorem omega_ne_zero_iff (D : CurveTraceData) :
    omega D ≠ 0 ↔ traceCoeff D ⟨28, by decide⟩ ≠ 0 := by
  rw [ne_eq, ne_eq, ← pfaffianTopCoord_eq_zero_iff (omega D)]
  rfl

end CurveTraceForms

/-! ## Section 4: Mod-`p` Pfaffian Family, Integral Spread-Out Model, and Reduction Mod `p` -/

section ModPFamily

open QcrPfaffianSeed QcrPfaffianFamily MvPolynomial HodgeComputer.CechDeRham
open scoped BigOperators TensorProduct

private lemma pderiv_totalDegree_lt_field {F : Type*} [Field F] {m : ℕ}
    {Q : MvPolynomial (Fin m) F} {i : Fin m} (hi : MvPolynomial.pderiv i Q ≠ 0) :
    (MvPolynomial.pderiv i Q).totalDegree < Q.totalDegree := by
  classical
  have hne : (MvPolynomial.pderiv i Q).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hi
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (MvPolynomial.pderiv i Q).support
    (fun d : Fin m →₀ ℕ ↦ d.sum fun _ e ↦ e) hne
  have hdeg : (MvPolynomial.pderiv i Q).totalDegree = s.sum (fun _ e ↦ e) := by
    rw [MvPolynomial.totalDegree]
    exact le_antisymm (Finset.sup_le fun d hd ↦ hmax d hd)
      (Finset.le_sup (f := fun d : Fin m →₀ ℕ ↦ d.sum fun _ e ↦ e) hs)
  have hcoeff : (MvPolynomial.pderiv i Q).coeff s ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hmem : s + Finsupp.single i 1 ∈ Q.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 ↦ hcoeff (by rw [h0, zero_mul])
  have hle : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ Q.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

private lemma aeval_pderiv_zero_of_jac {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) R) (piv : Fin m → Fin n)
    (hdet : (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (piv j) (g i)).det ≠ 0)
    (Q : MvPolynomial (Fin m) R) (hQ : MvPolynomial.aeval g Q = 0) (i₀ : Fin m) :
    MvPolynomial.aeval g (MvPolynomial.pderiv i₀ Q) = 0 := by
  let J : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (piv j) (g i)
  let v : Fin m → MvPolynomial (Fin n) R := fun i ↦ MvPolynomial.aeval g (MvPolynomial.pderiv i Q)
  have hJTv : J.transpose.mulVec v = 0 := by
    funext j
    have hcr := polynomial_chain_rule g Q (piv j)
    rw [hQ, map_zero] at hcr
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans hcr.symm
  have hadj := congrArg (J.transpose.adjugate.mulVec ·) hJTv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
  exact (mul_eq_zero.mp (congrFun hadj i₀)).resolve_left hdet

private lemma zmod_pderiv_zero_exists_root {p m : ℕ} [Fact (Nat.Prime p)]
    (Q : MvPolynomial (Fin m) (ZMod p)) (hpart : ∀ i : Fin m, MvPolynomial.pderiv i Q = 0) :
    ∃ Q' : MvPolynomial (Fin m) (ZMod p), Q' ^ p = Q ∧ (0 < Q.totalDegree → Q'.totalDegree < Q.totalDegree) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hdvd : ∀ s ∈ Q.support, ∀ i : Fin m, p ∣ s i := by
    intro s hs i
    by_cases hsi : s i = 0
    · rw [hsi]; exact dvd_zero p
    · have hpos_i : 0 < s i := Nat.pos_of_ne_zero hsi
      let t : Fin m →₀ ℕ := s - Finsupp.single i 1
      have hts : t + Finsupp.single i 1 = s :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos_i)
      have h0 : (MvPolynomial.pderiv i Q).coeff t = 0 := by rw [hpart i]; rfl
      rw [MvPolynomial.coeff_pderiv, hts] at h0
      have hti : ((t i : ZMod p) + 1) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (MvPolynomial.mem_support_iff.mp hs)
      have h1 : t i + 1 = s i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; exact Nat.sub_add_cancel hpos_i
      exact (ZMod.natCast_eq_zero_iff (s i) p).mp (by rw [← h1, Nat.cast_add, Nat.cast_one]; exact hti)
  let Q' : MvPolynomial (Fin m) (ZMod p) :=
    ∑ s ∈ Q.support, MvPolynomial.monomial (s.mapRange (· / p) (Nat.zero_div p)) (Q.coeff s)
  have hQ'pow : Q' ^ p = Q := by
    have hfp : Q' ^ p = ∑ s ∈ Q.support,
        (MvPolynomial.monomial (s.mapRange (· / p) (Nat.zero_div p)) (Q.coeff s)) ^ p :=
      map_sum (frobenius (MvPolynomial (Fin m) (ZMod p)) p) _ _
    rw [hfp]
    conv_rhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.monomial_pow, ZMod.pow_card]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (Q.coeff s)) (Finsupp.ext fun i ↦ ?_)
    exact Nat.mul_div_cancel' (hdvd s hs i)
  refine ⟨Q', hQ'pow, fun hpos ↦ ?_⟩
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
  intro d hd
  obtain ⟨s, hs, hds⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  obtain rfl : d = s.mapRange (· / p) (Nat.zero_div p) :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hds)
  have hsum_le : p * (s.mapRange (· / p) (Nat.zero_div p)).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_div_cancel' (hdvd s hs i)
  have hleQ : s.sum (fun _ e ↦ e) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hs
  by_cases hk : (s.mapRange (· / p) (Nat.zero_div p)).sum (fun _ e ↦ e) = 0
  · rw [hk]; exact hpos
  · exact lt_of_lt_of_le (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk) hp_prime.one_lt)
      (hsum_le.trans_le hleQ)

/-- Positive-characteristic Jacobian dominance over `ZMod p`: if a square Jacobian minor is
invertible at some point `x₀`, then `aeval g : (ZMod p)[X_0..X_{m-1}] →ₐ (ZMod p)[X_0..X_{n-1}]`
is injective (combining the adjugate argument with Frobenius descent when all partials vanish). -/
theorem aeval_injective_of_jacobian_zmod (p : ℕ) [Fact (Nat.Prime p)]
    {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p))
    (piv : Fin m → Fin n) (x₀ : Fin n → ZMod p)
    (hdet : (Matrix.of fun i j : Fin m ↦
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (piv j) (g i))).det ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := ZMod p) g) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hdet_poly : (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (piv j) (g i)).det ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval x₀) h0
    rw [map_zero, RingHom.map_det] at hev
    exact hdet hev
  rw [injective_iff_map_eq_zero]
  intro P hP
  suffices ∀ d : ℕ, ∀ Q : MvPolynomial (Fin m) (ZMod p), Q.totalDegree = d → MvPolynomial.aeval g Q = 0 → Q = 0 from
    this P.totalDegree P rfl hP
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hQdeg hQ0
    by_cases hd0 : d = 0
    · have hQc : Q = MvPolynomial.C (Q.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hQdeg.trans hd0)
      rw [hQc, MvPolynomial.aeval_C] at hQ0
      have hc0 : Q.coeff 0 = 0 := MvPolynomial.C_injective _ _ (hQ0.trans (map_zero _).symm)
      rw [hQc, hc0, map_zero]
    · by_cases hpart : ∃ i₀ : Fin m, MvPolynomial.pderiv i₀ Q ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hpart
        have hv0 := aeval_pderiv_zero_of_jac g piv hdet_poly Q hQ0 i₀
        have hlt : (MvPolynomial.pderiv i₀ Q).totalDegree < d := hQdeg ▸ pderiv_totalDegree_lt_field hi₀
        exact absurd (ih _ hlt _ rfl hv0) hi₀
      · push Not at hpart
        obtain ⟨Q', hQ'pow, hQ'deg⟩ := zmod_pderiv_zero_exists_root Q hpart
        have hQ'0 : MvPolynomial.aeval g Q' = 0 :=
          eq_zero_of_pow_eq_zero (by rw [← map_pow, hQ'pow, hQ0])
        have hQ'z : Q' = 0 := ih _ (hQdeg ▸ hQ'deg (hQdeg.symm ▸ Nat.pos_of_ne_zero hd0)) Q' rfl hQ'0
        rw [← hQ'pow, hQ'z, zero_pow hp_prime.ne_zero]

/-- The orbit-coordinate coefficient morphism `PhiAlgHom (ZMod p)` is injective for every prime `p`
not dividing `dPhi_sub_Z.det`. -/
theorem PhiAlgHom_modP_injective (p : ℕ) [Fact (Nat.Prime p)] (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det) :
    Function.Injective (PhiAlgHom (ZMod p)) := by
  rw [PhiAlgHom_eq_comp, AlgHom.coe_comp]
  refine Function.Injective.comp ?_ (orbitChange (ZMod p)).injective
  apply aeval_injective_of_jacobian_zmod p (seedCoordinate (ZMod p)) cols40
    (fun j ↦ (tinySeedZ j : ZMod p))
  change ((MvPolynomial.eval (fun j ↦ (tinySeedZ j : ZMod p))).mapMatrix (jacobian40 (ZMod p))).det ≠ 0
  rw [← RingHom.map_det, ← jacDet40, eval_jacDet40_seed_cast (R := ZMod p)]
  intro h0
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd dPhi_sub_Z.det p).mp h0)

/-- Function field of the 40 universal orbit parameters in characteristic `p`. -/
abbrev GenericFieldModP (p : ℕ) := FractionRing (MvPolynomial (Fin 40) (ZMod p))

/-- Function field of the 42 Pfaffian family parameters in characteristic `p`. -/
abbrev PfaffianFieldModP (p : ℕ) := FractionRing (MvPolynomial (Fin 42) (ZMod p))

/-- The dominant Pfaffian morphism on function fields in characteristic `p`. -/
def genericToPfaffianModP (p : ℕ) [Fact (Nat.Prime p)] (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det) :
    GenericFieldModP p →+* PfaffianFieldModP p :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).comp
      (PhiAlgHom (ZMod p)).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).comp
      (PhiAlgHom_modP_injective p hp))

/-- Field-algebra structure `GenericFieldModP p →+* PfaffianFieldModP p` for primes `p ∤ dPhi_sub_Z.det`. -/
instance pfaffianModPAlg (p : ℕ) [Fact (Nat.Prime p)] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Algebra (GenericFieldModP p) (PfaffianFieldModP p) :=
  (genericToPfaffianModP p Fact.out).toAlgebra

instance pfaffianModPParamAlg (p : ℕ) [Fact (Nat.Prime p)] :
    Algebra (MvPolynomial (Fin 40) (ZMod p)) (PfaffianFieldModP p) :=
  ((algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).comp
    (PhiAlgHom (ZMod p)).toRingHom).toAlgebra

instance pfaffianModPTowerBase (p : ℕ) [Fact (Nat.Prime p)] :
    IsScalarTower (ZMod p) (MvPolynomial (Fin 40) (ZMod p)) (PfaffianFieldModP p) :=
  IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap (ZMod p) (PfaffianFieldModP p) z =
      algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
        (PhiAlgHom (ZMod p) (MvPolynomial.C z))
    rw [show PhiAlgHom (ZMod p) (MvPolynomial.C z) = MvPolynomial.C z from MvPolynomial.aeval_C _ z]
    exact IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial (Fin 42) (ZMod p))
      (PfaffianFieldModP p) z

instance pfaffianModPTowerGeneric (p : ℕ) [Fact (Nat.Prime p)] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    IsScalarTower (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p) (PfaffianFieldModP p) :=
  IsScalarTower.of_algebraMap_eq fun P ↦ by
    change algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) (PhiAlgHom (ZMod p) P) =
      genericToPfaffianModP p Fact.out (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p) P)
    rw [genericToPfaffianModP, IsFractionRing.lift_algebraMap]
    rfl

/-- Absolute Kähler basis of `PfaffianFieldModP p` over `ZMod p`. -/
def pfaffianAbsoluteBasisModP (p : ℕ) [Fact (Nat.Prime p)] :
    Module.Basis (Fin 42) (PfaffianFieldModP p) (KaehlerDifferential (ZMod p) (PfaffianFieldModP p)) :=
  ((KaehlerDifferential.mvPolynomialBasis (ZMod p) (Fin 42)).baseChange (PfaffianFieldModP p)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale (ZMod p)
      (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))

@[simp] lemma pfaffianAbsoluteBasisModP_apply (p : ℕ) [Fact (Nat.Prime p)] (i : Fin 42) :
    pfaffianAbsoluteBasisModP p i = KaehlerDifferential.D (ZMod p) (PfaffianFieldModP p)
      (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) (MvPolynomial.X i)) := by
  simp [pfaffianAbsoluteBasisModP,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]

lemma pfaffianAbsoluteBasisModP_repr_D (p : ℕ) [Fact (Nat.Prime p)]
    (q : MvPolynomial (Fin 42) (ZMod p)) (i : Fin 42) :
    (pfaffianAbsoluteBasisModP p).repr (KaehlerDifferential.D (ZMod p) (PfaffianFieldModP p)
      (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) q)) i =
      algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) (MvPolynomial.pderiv i q) := by
  simp [pfaffianAbsoluteBasisModP, Module.Basis.map_repr,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Algebra.smul_def]

def pfaffianCoefficientBasisModP (p : ℕ) [Fact (Nat.Prime p)] :
    Module.Basis (Fin 40) (PfaffianFieldModP p)
      (PfaffianFieldModP p ⊗[MvPolynomial (Fin 40) (ZMod p)]
        KaehlerDifferential (ZMod p) (MvPolynomial (Fin 40) (ZMod p))) :=
  (KaehlerDifferential.mvPolynomialBasis (ZMod p) (Fin 40)).baseChange (PfaffianFieldModP p)

lemma pfaffianRelationMatrixModP_isUnit (p : ℕ) [Fact (Nat.Prime p)]
    (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det) :
    IsUnit ((LinearMap.toMatrix (pfaffianCoefficientBasisModP p) (pfaffianAbsoluteBasisModP p)
      (KaehlerDifferential.mapBaseChange (ZMod p) (MvPolynomial (Fin 40) (ZMod p))
        (PfaffianFieldModP p))).submatrix cols40 id).det := by
  have hmat :
      (LinearMap.toMatrix (pfaffianCoefficientBasisModP p) (pfaffianAbsoluteBasisModP p)
        (KaehlerDifferential.mapBaseChange (ZMod p) (MvPolynomial (Fin 40) (ZMod p))
          (PfaffianFieldModP p))).submatrix cols40 id =
        (PhiJacobian40 (ZMod p)).transpose.map
          (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply,
      pfaffianCoefficientBasisModP, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    change (pfaffianAbsoluteBasisModP p).repr
        (KaehlerDifferential.D (ZMod p) (PfaffianFieldModP p)
          (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (PfaffianFieldModP p) (MvPolynomial.X j)))
        (cols40 i) =
      algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
        (MvPolynomial.pderiv (cols40 i) (Phi (ZMod p) j))
    have hx : algebraMap (MvPolynomial (Fin 40) (ZMod p)) (PfaffianFieldModP p) (MvPolynomial.X j) =
        algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) (Phi (ZMod p) j) :=
      congrArg (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
        (PhiAlgHom_X (ZMod p) j)
    rw [hx, pfaffianAbsoluteBasisModP_repr_D]
  rw [hmat]
  change IsUnit (((algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).mapMatrix
    (PhiJacobian40 (ZMod p)).transpose).det)
  rw [← RingHom.map_det, Matrix.det_transpose]
  apply isUnit_iff_ne_zero.mpr
  simpa only [map_zero] using
    (IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).ne
      (PhiJacobian40_det_ne_zero (jacDet40_mod_ne_zero p hp))

/-- Rank-2 Kähler basis of `Ω¹_{L_p / K_p}` in characteristic `p` for every prime `p ∤ dPhi_sub_Z.det`. -/
def pfaffianKaehlerBasisModP (p : ℕ) [Fact (Nat.Prime p)] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    Module.Basis (Fin 2) (PfaffianFieldModP p)
      (KaehlerDifferential (GenericFieldModP p) (PfaffianFieldModP p)) := by
  let bInt : Module.Basis (Fin 2) (PfaffianFieldModP p)
      (KaehlerDifferential (MvPolynomial (Fin 40) (ZMod p)) (PfaffianFieldModP p)) :=
    jacobianCokernelBasis (pfaffianAbsoluteBasisModP p) (pfaffianCoefficientBasisModP p)
      (KaehlerDifferential.mapBaseChange (ZMod p) (MvPolynomial (Fin 40) (ZMod p))
        (PfaffianFieldModP p))
      (KaehlerDifferential.map (ZMod p) (MvPolynomial (Fin 40) (ZMod p))
        (PfaffianFieldModP p) (PfaffianFieldModP p))
      (pfaffianRelationMatrixModP_isUnit p Fact.out)
      (KaehlerDifferential.exact_mapBaseChange_map (ZMod p) (MvPolynomial (Fin 40) (ZMod p))
        (PfaffianFieldModP p))
      (KaehlerDifferential.map_surjective (ZMod p) (MvPolynomial (Fin 40) (ZMod p))
        (PfaffianFieldModP p))
  let e : KaehlerDifferential (MvPolynomial (Fin 40) (ZMod p)) (PfaffianFieldModP p) ≃ₗ[PfaffianFieldModP p]
      KaehlerDifferential (GenericFieldModP p) (PfaffianFieldModP p) :=
    LinearEquiv.ofBijective
      (KaehlerDifferential.map (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)
        (PfaffianFieldModP p) (PfaffianFieldModP p))
      ⟨by
        rw [← LinearMap.ker_eq_bot,
          ← KaehlerDifferential.range_mapBaseChange (MvPolynomial (Fin 40) (ZMod p))
            (GenericFieldModP p) (PfaffianFieldModP p)]
        exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _),
        KaehlerDifferential.map_surjective (MvPolynomial (Fin 40) (ZMod p))
          (GenericFieldModP p) (PfaffianFieldModP p)⟩
  exact bInt.map e

/-- Exterior-power basis of `deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) r`. -/
def pfaffianDeRhamBasisModP (p : ℕ) [Fact (Nat.Prime p)] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (r : ℕ) :
    Module.Basis (Set.powersetCard (Fin 2) r) (PfaffianFieldModP p)
      (deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) r) :=
  (pfaffianKaehlerBasisModP p).exteriorPower r

/-- Top-degree basis vector `D(u_40) ∧ D(u_41)` in characteristic `p`. -/
def pfaffianTopFormModP (p : ℕ) [Fact (Nat.Prime p)] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2 :=
  pfaffianDeRhamBasisModP p 2 pfaffianTopIdx

lemma pfaffianTopFormModP_ne_zero (p : ℕ) [Fact (Nat.Prime p)]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] : pfaffianTopFormModP p ≠ 0 :=
  (pfaffianDeRhamBasisModP p 2).ne_zero pfaffianTopIdx

/-- In characteristic `p` (for `p ∤ dPhi_sub_Z.det`), every relative form of degree `≥ 3` vanishes. -/
theorem pfaffianDeRhamModP_eq_zero (p : ℕ) [Fact (Nat.Prime p)]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] (r : ℕ) (hr : 3 ≤ r)
    (ω : deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) r) : ω = 0 := by
  have hsub : Subsingleton (deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) r) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (pfaffianKaehlerBasisModP p)
      (pfaffianKaehlerBasisModP p).span_eq r (by simpa only [Nat.card_fin] using (show 2 < r by omega))
  exact hsub.elim ω 0

end ModPFamily

section IntegralSpreadModel

open QcrPfaffianSeed QcrPfaffianFamily MvPolynomial HodgeComputer.CechDeRham

/-- Integral spread-out ring `ℤ[u_0..u_41][1 / (jacDet40 ℤ * Δ)]` for a nonzero polynomial `Δ`. -/
abbrev SpreadTraceRing (Δ : MvPolynomial (Fin 42) ℤ) :=
  Localization.Away (jacDet40 ℤ * Δ)

/-- Canonical embedding `SpreadTraceRing Δ →+* PfaffianField` for any nonzero `Δ ∈ ℤ[u_0..u_41]`. -/
def spreadTraceToField (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0) :
    SpreadTraceRing Δ →+* PfaffianField :=
  IsLocalization.Away.lift (jacDet40 ℤ * Δ)
    (g := (algebraMap PfaffianPoly PfaffianField).comp (MvPolynomial.map (Int.castRingHom ℂ)))
    (by
      rw [RingHom.comp_apply, map_mul, map_mul]
      have hinj : Function.Injective ((algebraMap PfaffianPoly PfaffianField).comp
          (MvPolynomial.map (Int.castRingHom ℂ))) :=
        (IsFractionRing.injective PfaffianPoly PfaffianField).comp
          (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective)
      refine isUnit_iff_ne_zero.mpr (mul_ne_zero ?_ ?_)
      · exact fun h0 ↦ jacDet40_int_ne_zero (hinj (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ hΔ (hinj (h0.trans (map_zero _).symm)))

/-- `spreadTraceToField` is injective because `ℤ[u_0..u_41] ↪ ℂ[u_0..u_41] ↪ PfaffianField` is injective. -/
theorem spreadTraceToField_injective (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0) :
    Function.Injective (spreadTraceToField Δ hΔ) := by
  have hinj : Function.Injective ((algebraMap PfaffianPoly PfaffianField).comp
      (MvPolynomial.map (Int.castRingHom ℂ))) :=
    (IsFractionRing.injective PfaffianPoly PfaffianField).comp
      (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.mk'_surjective (Submonoid.powers (jacDet40 ℤ * Δ)) x
  dsimp only at hxs
  subst hxs
  have hmul : spreadTraceToField Δ hΔ (algebraMap _ (SpreadTraceRing Δ) a) = 0 := by
    have h1 := congrArg (· * spreadTraceToField Δ hΔ (algebraMap _ (SpreadTraceRing Δ) s.1)) hx
    rw [zero_mul, ← map_mul, IsLocalization.mk'_spec] at h1
    exact h1
  rw [spreadTraceToField, IsLocalization.Away.lift_eq] at hmul
  have ha0 : a = 0 := hinj (hmul.trans (map_zero _).symm)
  rw [ha0, IsLocalization.mk'_zero]

private lemma map_jacDet40 {R : Type*} [CommRing R] (f : ℤ →+* R) :
    MvPolynomial.map f (jacDet40 ℤ) = jacDet40 R := by
  rw [jacDet40, jacDet40, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change MvPolynomial.map f (MvPolynomial.pderiv (cols40 j) (seedCoordinate ℤ i)) =
    MvPolynomial.pderiv (cols40 j) (seedCoordinate R i)
  rw [← MvPolynomial.pderiv_map]
  congr 1
  have h := QcrPfaffianSeed.map_phiCoords (MvPolynomial.map f)
    (MvPolynomial.X : Fin 42 → MvPolynomial (Fin 42) ℤ) i
  have hx : (fun k ↦ MvPolynomial.map f (MvPolynomial.X k : MvPolynomial (Fin 42) ℤ)) =
      (MvPolynomial.X : Fin 42 → MvPolynomial (Fin 42) R) := by
    funext k; exact MvPolynomial.map_X f k
  rw [hx] at h
  exact h.symm

/-- Canonical mod-`p` reduction `SpreadTraceRing Δ →+* PfaffianFieldModP p` whenever `p ∤ dPhi_sub_Z.det`
and `Δ mod p ≠ 0`. -/
def spreadTraceToModP (Δ : MvPolynomial (Fin 42) ℤ) (p : ℕ) [Fact (Nat.Prime p)]
    (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) Δ ≠ 0) :
    SpreadTraceRing Δ →+* PfaffianFieldModP p :=
  IsLocalization.Away.lift (jacDet40 ℤ * Δ)
    (g := (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).comp
      (MvPolynomial.map (Int.castRingHom (ZMod p))))
    (by
      rw [RingHom.comp_apply, map_mul, map_mul]
      have hinj := IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
      have hjac : MvPolynomial.map (Int.castRingHom (ZMod p)) (jacDet40 ℤ) ≠ 0 := by
        rw [map_jacDet40 (Int.castRingHom (ZMod p))]
        exact jacDet40_mod_ne_zero p hp
      refine isUnit_iff_ne_zero.mpr (mul_ne_zero ?_ ?_)
      · exact fun h0 ↦ hjac (hinj (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ hΔp (hinj (h0.trans (map_zero _).symm)))

/-- Any nonzero integral polynomial `P ∈ ℤ[u_0..u_41]` has a single nonzero integer coefficient `N`
such that `P mod p ≠ 0` for all primes `p ∤ N`. -/
theorem exists_avoidance_int (P : MvPolynomial (Fin 42) ℤ) (hP : P ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact (Nat.Prime p)], ¬ (p : ℤ) ∣ N →
      MvPolynomial.map (Int.castRingHom (ZMod p)) P ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hP
  refine ⟨P.coeff s, MvPolynomial.mem_support_iff.mp hs, fun p _ hnd h0 ↦ ?_⟩
  have hc := congrArg (fun f : MvPolynomial (Fin 42) (ZMod p) ↦ f.coeff s) h0
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc
  exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff s) p).mp hc)

/-- Any nonzero element of `SpreadTraceRing Δ` stays nonzero after reduction mod `p` for all primes
not dividing a single nonzero integer `N_bad`. -/
theorem spread_nonvanishing_mod_p (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0)
    (x : SpreadTraceRing Δ) (hx : x ≠ 0) :
    ∃ N_bad : ℤ, N_bad ≠ 0 ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)], ¬ (p : ℤ) ∣ N_bad →
        ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
          (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) Δ ≠ 0),
          spreadTraceToModP Δ p hp hΔp x ≠ 0 := by
  obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.mk'_surjective (Submonoid.powers (jacDet40 ℤ * Δ)) x
  dsimp only at hxs
  subst hxs
  have ha : a ≠ 0 := by
    intro h0; apply hx; rw [h0, IsLocalization.mk'_zero]
  obtain ⟨NΔ, hNΔ, hΔ_good⟩ := exists_avoidance_int Δ hΔ
  obtain ⟨Na, hNa, ha_good⟩ := exists_avoidance_int a ha
  refine ⟨dPhi_sub_Z.det * NΔ * Na, mul_ne_zero (mul_ne_zero seed_dPhi_minor_ne_zero hNΔ) hNa, ?_⟩
  intro p _ hnd
  have hp_det : ¬ (p : ℤ) ∣ dPhi_sub_Z.det := fun h ↦
    hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h NΔ) Na)
  have hp_Δ : ¬ (p : ℤ) ∣ NΔ := fun h ↦
    hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h dPhi_sub_Z.det) Na)
  have hp_a : ¬ (p : ℤ) ∣ Na := fun h ↦
    hnd (dvd_mul_of_dvd_right h (dPhi_sub_Z.det * NΔ))
  have hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) Δ ≠ 0 := hΔ_good p hp_Δ
  have hap : MvPolynomial.map (Int.castRingHom (ZMod p)) a ≠ 0 := ha_good p hp_a
  refine ⟨hp_det, hΔp, fun h0 ↦ ?_⟩
  have hmul := congrArg (· * spreadTraceToModP Δ p hp_det hΔp (algebraMap _ (SpreadTraceRing Δ) s.1)) h0
  rw [zero_mul, ← map_mul, IsLocalization.mk'_spec, spreadTraceToModP, IsLocalization.Away.lift_eq] at hmul
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
  exact hap (hinj (hmul.trans (map_zero _).symm))

/-- An integral spread-out model of the 33 curve-trace 2-forms `traceForm D a` over
`ℤ[u_0..u_41][1 / (jacDet40 ℤ * Δ)]`, giving clean mod-`p` reductions for all primes `p`
avoiding `dPhi_sub_Z.det` and the content of `Δ`. -/
structure SpreadTraceModel (D : CurveTraceData) where
  Δ : MvPolynomial (Fin 42) ℤ
  Δ_ne_zero : Δ ≠ 0
  integralCoeff : Fin 33 → SpreadTraceRing Δ
  compat : ∀ a : Fin 33, spreadTraceToField Δ Δ_ne_zero (integralCoeff a) = traceCoeff D a

namespace SpreadTraceModel

/-- Reduced scalar trace coefficient in `PfaffianFieldModP p`. -/
def traceCoeffModP {D : CurveTraceData} (M : SpreadTraceModel D) (p : ℕ) [Fact (Nat.Prime p)]
    (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) (a : Fin 33) :
    PfaffianFieldModP p :=
  spreadTraceToModP M.Δ p hp hΔp (M.integralCoeff a)

/-- Reduced curve-trace 2-form `ω_{a, p} ∈ deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2`. -/
def traceFormModP {D : CurveTraceData} (M : SpreadTraceModel D) (p : ℕ) [Fact (Nat.Prime p)]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) (a : Fin 33) :
    deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2 :=
  M.traceCoeffModP p Fact.out hΔp a • pfaffianTopFormModP p

/-- Reduced target trace 2-form `ω_p := traceFormModP ⟨28, by decide⟩`. -/
def omegaModP {D : CurveTraceData} (M : SpreadTraceModel D) (p : ℕ) [Fact (Nat.Prime p)]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) :
    deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2 :=
  M.traceFormModP p hΔp ⟨28, by decide⟩

/-- Every reduced trace 2-form `omegaModP` is closed in characteristic `p`. -/
theorem omegaModP_closed {D : CurveTraceData} (M : SpreadTraceModel D) (p : ℕ)
    [Fact (Nat.Prime p)] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) :
    deRhamDiff (GenericFieldModP p) (PfaffianFieldModP p) 2 (M.omegaModP p hΔp) = 0 :=
  pfaffianDeRhamModP_eq_zero p 3 le_rfl _

lemma omegaModP_ne_zero_iff {D : CurveTraceData} (M : SpreadTraceModel D) (p : ℕ)
    [Fact (Nat.Prime p)] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0) :
    M.omegaModP p hΔp ≠ 0 ↔ M.traceCoeffModP p Fact.out hΔp ⟨28, by decide⟩ ≠ 0 :=
  not_congr (smul_eq_zero.trans (or_iff_left (pfaffianTopFormModP_ne_zero p)))

/-- If `omega D ≠ 0` in characteristic zero, then there exists a single nonzero integer `N_bad`
such that `omegaModP ≠ 0` for all primes `p ∤ N_bad`. -/
theorem omegaModP_ne_zero_of_omega_ne_zero {D : CurveTraceData} (M : SpreadTraceModel D)
    (hω : omega D ≠ 0) :
    ∃ N_bad : ℤ, N_bad ≠ 0 ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)], ¬ (p : ℤ) ∣ N_bad →
        ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
          (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0),
          let _ : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
          M.omegaModP p hΔp ≠ 0 := by
  have hx : M.integralCoeff ⟨28, by decide⟩ ≠ 0 := by
    intro h0
    apply (omega_ne_zero_iff D).mp hω
    rw [← M.compat ⟨28, by decide⟩, h0, map_zero]
  obtain ⟨N_bad, hN, hgood⟩ := spread_nonvanishing_mod_p M.Δ M.Δ_ne_zero _ hx
  refine ⟨N_bad, hN, fun p _ hnd ↦ ?_⟩
  obtain ⟨hp, hΔp, hc⟩ := hgood p hnd
  let _ : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
  exact ⟨hp, hΔp, (M.omegaModP_ne_zero_iff p hΔp).mpr hc⟩

end SpreadTraceModel

end IntegralSpreadModel

/-! ## Section 5: First-Order Seed Binding `(ST)` and Nonvanishing of `omega` -/

section SeedTraceBinding

open QcrPfaffianSeed QcrPfaffianFamily QcrSeedTrace QcrSeedTraceST MvPolynomial
open HodgeComputer.CechDeRham

/-- The certified 40×40 seed Jacobian minor is invertible modulo 109. -/
theorem seed_dPhi_det_mod109_ne_zero : (dPhi_sub_Z.det : ZMod 109) ≠ 0 := by
  have hdet : (dPhi_sub_Z.map (Int.castRingHom (ZMod 109))).det * invM109.det = 1 := by
    rw [← Matrix.det_mul, seed_dPhi_mul_inv, Matrix.det_one]
  intro h0
  have h1 : (dPhi_sub_Z.map (Int.castRingHom (ZMod 109))).det = 0 :=
    (RingHom.map_det (Int.castRingHom (ZMod 109)) dPhi_sub_Z).symm.trans h0
  rw [h1, zero_mul] at hdet
  exact zero_ne_one hdet

private lemma eval₂Hom_seed109 (P : MvPolynomial (Fin 42) ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 109)) (fun j ↦ (tinySeedZ j : ZMod 109)) P =
      Int.castRingHom (ZMod 109) (MvPolynomial.eval tinySeedZ P) := by
  have h := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod 109)) tinySeedZ
  exact h.symm

/-- Evaluation of `SpreadU ℤ = ℤ[u_0..u_41][1 / jacDet40 ℤ]` at `tinySeedZ` modulo 109. -/
def seedEval109 : SpreadU ℤ →+* ZMod 109 :=
  IsLocalization.Away.lift (jacDet40 ℤ)
    (g := MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 109)) (fun j ↦ (tinySeedZ j : ZMod 109)))
    (by
      rw [eval₂Hom_seed109, eval_jacDet40_seed]
      exact isUnit_iff_ne_zero.mpr seed_dPhi_det_mod109_ne_zero)

private lemma pderiv_Phi_int (i : Fin 40) (j : Fin 42) :
    MvPolynomial.pderiv j (Phi ℤ i) =
      orbitCoordinates (fun k ↦ MvPolynomial.pderiv j (seedCoordinate ℤ k)) i := by
  change MvPolynomial.pderiv j (orbitCoordinates (seedCoordinate ℤ) i) = _
  generalize seedCoordinate ℤ = g
  let A := MvPolynomial (Fin 42) ℤ
  have hlin (v : Fin 40 → A) :
      orbitCoordinates v i =
        ∑ k : Fin 40, v k * MvPolynomial.C (orbitCoordinates (Pi.single k (1 : ℤ)) i) := by
    have hv : v = ∑ k : Fin 40, v k • Pi.single k (1 : A) := by
      funext m
      rw [Finset.sum_apply, Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [Pi.single_eq_of_ne (Ne.symm hkm)]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have h1 : orbitCoordinates v i =
        ((orbitLinearEquiv A).toLinearMap (∑ k : Fin 40, v k • Pi.single k (1 : A))) i := by
      conv_lhs => rw [hv]
      rfl
    rw [h1, map_sum (orbitLinearEquiv A).toLinearMap, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(orbitLinearEquiv A).toLinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hsingle : (fun t : Fin 40 ↦ (MvPolynomial.C : ℤ →+* A) ((Pi.single k (1 : ℤ) : Fin 40 → ℤ) t)) =
        Pi.single k (1 : A) := by
      funext t
      by_cases h : t = k
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hm := (map_orbitCoordinates (MvPolynomial.C : ℤ →+* A) (Pi.single k (1 : ℤ)) i).symm
    rw [hsingle] at hm
    exact hm
  rw [hlin g, map_sum (MvPolynomial.pderiv (R := ℤ) j),
    hlin (fun k ↦ MvPolynomial.pderiv j (g k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, zero_add, smul_eq_mul, mul_comm]

private lemma seedEval109_spreadCoordinateDerivation_ker (k : Fin 2) :
    QcrSeedTrace.seedDifferential.mulVec
      (fun j ↦ seedEval109 (spreadCoordinateDerivation ℤ k
        (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X j)))) = 0 := by
  have hker := spreadCoordinateDerivation_kernel ℤ k
  have hmap := congrArg (fun v : Fin 40 → SpreadU ℤ ↦ fun i ↦ seedEval109 (v i)) hker
  have hphi : ∀ i : Fin 40,
      ∑ j : Fin 42,
        seedEval109 (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ)
          (MvPolynomial.pderiv j (Phi ℤ i))) *
        seedEval109 (spreadCoordinateDerivation ℤ k
          (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X j))) = 0 := by
    intro i
    have hi : seedEval109 (∑ j : Fin 42,
        algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.pderiv j (Phi ℤ i)) *
        spreadCoordinateDerivation ℤ k
          (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X j))) = 0 :=
      (congrFun hmap i).trans (map_zero seedEval109)
    rw [map_sum] at hi
    exact (Finset.sum_congr rfl fun j _ ↦ (map_mul seedEval109 _ _).symm).trans hi
  let w : Fin 42 → ZMod 109 := fun j ↦
    seedEval109 (spreadCoordinateDerivation ℤ k
      (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X j)))
  have horb : orbitCoordinates (QcrSeedTrace.seedDifferential.mulVec w) = 0 := by
    funext i
    have hcoeff : ∀ j : Fin 42,
        seedEval109 (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ)
          (MvPolynomial.pderiv j (Phi ℤ i))) =
        orbitCoordinates (fun r ↦ QcrSeedTrace.seedDifferential r j) i := by
      intro j
      rw [seedEval109, IsLocalization.Away.lift_eq, pderiv_Phi_int,
        map_orbitCoordinates (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 109))
          (fun t ↦ (tinySeedZ t : ZMod 109)))]
      congr 1
      funext r
      rw [eval₂Hom_seed109]
      exact congrArg (Int.castRingHom (ZMod 109)) (dPhi_eq_eval_pderiv tinySeedZ r j).symm
    have hsum : orbitCoordinates (QcrSeedTrace.seedDifferential.mulVec w) i =
        ∑ j : Fin 42, orbitCoordinates (fun r ↦ QcrSeedTrace.seedDifferential r j) i * w j := by
      have hmv : QcrSeedTrace.seedDifferential.mulVec w =
          ∑ j : Fin 42, w j • (fun r ↦ QcrSeedTrace.seedDifferential r j) := by
        funext r
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hmv]
      change orbitLinearEquiv (ZMod 109)
        (∑ j : Fin 42, w j • (fun r ↦ QcrSeedTrace.seedDifferential r j)) i = _
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum]
    simpa [w, hcoeff] using hphi i
  have hinv := congrArg (seedCoordinates (R := ZMod 109)) horb
  rw [seedCoordinates_orbitCoordinates] at hinv
  have h0 : seedCoordinates (R := ZMod 109) 0 = 0 := (orbitLinearEquiv (ZMod 109)).symm.map_zero
  exact hinv.trans h0

private lemma seedEval109_tangent_eq (k : Fin 2) (a b : ZMod 109)
    (ha : (if (0 : Fin 2) = k then (1 : ZMod 109) else 0) = a)
    (hb : (if (1 : Fin 2) = k then (1 : ZMod 109) else 0) = b) (j : Fin 42) :
    seedEval109 (spreadCoordinateDerivation ℤ k
      (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X j))) =
      QcrSeedTrace.kernelTangent a b j := by
  let w : Fin 42 → ZMod 109 := fun t ↦
    seedEval109 (spreadCoordinateDerivation ℤ k
      (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X t)))
  have hw_ker : QcrSeedTrace.seedDifferential.mulVec (w - QcrSeedTrace.kernelTangent a b) = 0 := by
    rw [Matrix.mulVec_sub, seedEval109_spreadCoordinateDerivation_ker k,
      QcrSeedTrace.kernelTangent_mem a b, sub_self]
  have hw40 : (w - QcrSeedTrace.kernelTangent a b) 40 = 0 := by
    simp only [Pi.sub_apply, QcrSeedTrace.kernelTangent_R3, sub_eq_zero]
    have h := congrArg seedEval109 (spreadCoordinateDerivation_free ℤ k 0)
    change w (Fin.natAdd 40 (0 : Fin 2)) = _ at h
    rw [show Fin.natAdd 40 (0 : Fin 2) = (40 : Fin 42) by decide] at h
    rw [h, ← ha]
    split_ifs <;> simp
  have hw41 : (w - QcrSeedTrace.kernelTangent a b) 41 = 0 := by
    simp only [Pi.sub_apply, QcrSeedTrace.kernelTangent_s, sub_eq_zero]
    have h := congrArg seedEval109 (spreadCoordinateDerivation_free ℤ k 1)
    change w (Fin.natAdd 40 (1 : Fin 2)) = _ at h
    rw [show Fin.natAdd 40 (1 : Fin 2) = (41 : Fin 42) by decide] at h
    rw [h, ← hb]
    split_ifs <;> simp
  let d40 : Fin 40 → ZMod 109 := fun i ↦ (w - QcrSeedTrace.kernelTangent a b) (cols40 i)
  have hd40_zero : (dPhi_sub_Z.map (Int.castRingHom (ZMod 109))).mulVec d40 = 0 := by
    funext i
    have hi := congrFun hw_ker i
    change (∑ t : Fin 42, QcrSeedTrace.seedDifferential i t * (w - QcrSeedTrace.kernelTangent a b) t) = 0 at hi
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hi
    have h41' : (Fin.last 41 : Fin 42) = 41 := rfl
    have h40' : ((Fin.last 40).castSucc : Fin 42) = 40 := rfl
    rw [h41', h40', hw41, hw40, mul_zero, mul_zero, add_zero, add_zero] at hi
    exact hi
  have hd40_eq : d40 = 0 := by
    let M : Matrix (Fin 40) (Fin 40) (ZMod 109) := dPhi_sub_Z.map (Int.castRingHom (ZMod 109))
    have hdetM : M.det ≠ 0 := fun h0 ↦
      seed_dPhi_det_mod109_ne_zero ((RingHom.map_det (Int.castRingHom (ZMod 109)) dPhi_sub_Z).trans h0)
    have h := congrArg (M.adjugate.mulVec ·) hd40_zero
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left hdetM
  by_cases hj : j.val < 40
  · have hsub := congrFun hd40_eq ⟨j.val, hj⟩
    exact sub_eq_zero.mp hsub
  · have hcases : j = 40 ∨ j = 41 := by
      have := j.isLt
      rcases (by omega : j.val = 40 ∨ j.val = 41) with h40 | h41
      · left; exact Fin.ext h40
      · right; exact Fin.ext h41
    rcases hcases with rfl | rfl
    · exact sub_eq_zero.mp hw40
    · exact sub_eq_zero.mp hw41

/-- **Unconditional tangent specialization (1):** Evaluating the first integral dual coordinate
derivation `spreadCoordinateDerivation ℤ 0` at `tinySeedZ` mod 109 recovers `QcrSeedTrace.v1`
identically (determinant 1). -/
theorem spreadCoordinateDerivation_seedEval_zero (j : Fin 42) :
    seedEval109 (spreadCoordinateDerivation ℤ 0
      (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X j))) =
      QcrSeedTrace.v1 j :=
  seedEval109_tangent_eq 0 1 0 (by simp) (by simp) j

/-- **Unconditional tangent specialization (2):** Evaluating the second integral dual coordinate
derivation `spreadCoordinateDerivation ℤ 1` at `tinySeedZ` mod 109 recovers `QcrSeedTrace.v2`
identically (determinant 1). -/
theorem spreadCoordinateDerivation_seedEval_one (j : Fin 42) :
    seedEval109 (spreadCoordinateDerivation ℤ 1
      (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (MvPolynomial.X j))) =
      QcrSeedTrace.v2 j :=
  seedEval109_tangent_eq 1 0 1 (by simp) (by simp) j

/-- Seed evaluation `SpreadTraceRing Δ →+* ZMod 109` whenever `Δ` does not vanish at `tinySeedZ` mod 109. -/
def seedEvalTrace109 (Δ : MvPolynomial (Fin 42) ℤ)
    (hΔ109 : MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 109))
      (fun j ↦ (tinySeedZ j : ZMod 109)) Δ ≠ 0) :
    SpreadTraceRing Δ →+* ZMod 109 :=
  IsLocalization.Away.lift (jacDet40 ℤ * Δ)
    (g := MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 109)) (fun j ↦ (tinySeedZ j : ZMod 109)))
    (by
      rw [map_mul, eval₂Hom_seed109 (jacDet40 ℤ), eval_jacDet40_seed]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero seed_dPhi_det_mod109_ne_zero hΔ109))

/-- The `(ST)` seed trace binding certificate connecting the integral spread-out model of
`omega = traceForm ⟨28, by decide⟩` at `tinySeedZ` mod 109 (up to a unit scalar in `(ZMod 109)ˣ`)
to the projective Artinian trace of `QcrSeedTraceST.seedNumerator`. -/
structure SeedTraceBinding (D : CurveTraceData) (M : SpreadTraceModel D) where
  Δ_seed_ne_zero : MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 109))
    (fun j ↦ (tinySeedZ j : ZMod 109)) M.Δ ≠ 0
  scale : (ZMod 109)ˣ
  seedTraceValue : ZMod 109
  seed_eval_eq : seedEvalTrace109 M.Δ Δ_seed_ne_zero (M.integralCoeff ⟨28, by decide⟩) =
    (scale : ZMod 109) * seedTraceValue

/-- **Target trace coefficient nonvanishing from `(ST)`:** whenever `seedTraceValue ≠ 0`
in `ZMod 109`, `traceCoeff D ⟨28, by decide⟩ ≠ 0` in `PfaffianField`. -/
theorem traceCoeff_target_ne_zero_of_seed {D : CurveTraceData} {M : SpreadTraceModel D}
    (B : SeedTraceBinding D M) (hseed : B.seedTraceValue ≠ 0) :
    traceCoeff D ⟨28, by decide⟩ ≠ 0 := by
  have h109 : seedEvalTrace109 M.Δ B.Δ_seed_ne_zero (M.integralCoeff ⟨28, by decide⟩) ≠ 0 := by
    rw [B.seed_eval_eq]
    exact mul_ne_zero B.scale.ne_zero hseed
  have h := QcrSeedTraceST.trace_ne_zero_of_specialization
    (rho := seedEvalTrace109 M.Δ B.Δ_seed_ne_zero)
    (j := spreadTraceToField M.Δ M.Δ_ne_zero)
    (spreadTraceToField_injective M.Δ M.Δ_ne_zero)
    (red := fun x : SpreadTraceRing M.Δ ↦ seedEvalTrace109 M.Δ B.Δ_seed_ne_zero x)
    (lift := fun x : SpreadTraceRing M.Δ ↦ spreadTraceToField M.Δ M.Δ_ne_zero x)
    (tauR := LinearMap.id)
    (tauBar := LinearMap.id)
    (tauL := LinearMap.id)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (M.integralCoeff ⟨28, by decide⟩) h109
  change spreadTraceToField M.Δ M.Δ_ne_zero (M.integralCoeff ⟨28, by decide⟩) ≠ 0 at h
  rwa [M.compat ⟨28, by decide⟩] at h

/-- **Main characteristic-zero nonvanishing theorem from `(ST)`:**
given `B.seedTraceValue ≠ 0`, the target curve-trace 2-form `omega D` is nonzero in
`deRhamModule GenericField PfaffianField 2`. -/
theorem omega_ne_zero_of_seed {D : CurveTraceData} {M : SpreadTraceModel D}
    (B : SeedTraceBinding D M) (hseed : B.seedTraceValue ≠ 0) :
    omega D ≠ 0 :=
  (omega_ne_zero_iff D).mpr (traceCoeff_target_ne_zero_of_seed B hseed)

/-- **Uniform mod-`p` nonvanishing theorem from `(ST)`:**
given `B.seedTraceValue ≠ 0`, there exists a single nonzero integer `N_bad` such that
`M.omegaModP p ≠ 0` in `deRhamModule (GenericFieldModP p) (PfaffianFieldModP p) 2`
for ALL primes `p ∤ N_bad`. -/
theorem omegaModP_ne_zero_of_seed {D : CurveTraceData} {M : SpreadTraceModel D}
    (B : SeedTraceBinding D M) (hseed : B.seedTraceValue ≠ 0) :
    ∃ N_bad : ℤ, N_bad ≠ 0 ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)], ¬ (p : ℤ) ∣ N_bad →
        ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
          (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0),
          let _ : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
          M.omegaModP p hΔp ≠ 0 :=
  M.omegaModP_ne_zero_of_omega_ne_zero (omega_ne_zero_of_seed B hseed)

/-- **Direct step-down Artinian trace binding corollary:** when `B.seedTraceValue` equals
`QcrSeedTraceST.artinianTrace G hreg 6 hvan lam (projTwoOpenClass G 6 8 q)` certified by a
step-down identity `projTwoOpenClass G 6 8 q = traceCoefficient • projTwoOpenClass G 6 0 s`
with `lam (mk s) = 1`, `omega D ≠ 0` follows unconditionally from `QcrSeedTraceST.traceCoefficient_ne_zero`. -/
theorem omega_ne_zero_of_step_down {D : CurveTraceData} {M : SpreadTraceModel D}
    (B : SeedTraceBinding D M)
    {A : Type*} [CommRing A] [Algebra (ZMod 109) A]
    {x y : A} (G : ProjectiveGradedPieces (ZMod 109) A x y)
    (hreg : ProjectiveRegularPair x y) (hvan : G.ArtinianAbove 8)
    (lam : ProjectiveLevel G 6 0 →ₗ[ZMod 109] ZMod 109)
    (s : G.piece 8) (q : G.piece 24)
    (hs : lam (Submodule.Quotient.mk s) = 1)
    (hstep : projTwoOpenClass G 6 8 q = QcrSeedTraceST.traceCoefficient • projTwoOpenClass G 6 0 s)
    (hbind : B.seedTraceValue = artinianTrace G hreg 6 hvan lam (projTwoOpenClass G 6 8 q)) :
    omega D ≠ 0 :=
  omega_ne_zero_of_seed B (by
    rw [hbind, QcrSeedTraceST.artinianTrace_of_step_down G hreg hvan lam s q _ hs hstep]
    exact QcrSeedTraceST.traceCoefficient_ne_zero)

end SeedTraceBinding

end QcrTraceForm
