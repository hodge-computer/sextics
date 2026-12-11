import Proposal.GeometricHodgeTwistConstantSections
import Proposal.GeometricAffineChartSections
import Proposal.GeometricHodgeThreefoldLiteral
import Proposal.GeometricLiteralThreefoldResidueGluing
import Proposal.GeometricLiteralThreefoldResidueContraction
import Proposal.GeometricLiteralAbelJacobiQChartTarget

/-!
# Canonical constants on the original monic weighted threefold

The degree-zero Laurent coefficient gives the actual constant coming from
the structure morphism, rather than an unspecified additive coordinate.
Thus the canonical scalar map onto global functions is surjective.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2HodgeGlobalConstants

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient)
open CycleQ2HodgeTwistMonomials (evaluate monomial)
open CycleQ2HodgeTwistTorusChart (structureChart structureLaurentSections)
open CycleQ2HodgeTwistGlobal (globalMap globalMap_injective)
open CycleQ2HodgeTwistConstantSections (constant coefficient constant_coefficient structureSections)
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricDifferentialSheaf (coefficientOn)
open CycleQ2GeometricProjectiveCurve.Twisted (res res_comp)

private theorem restrict_top (X : Scheme.{0}) (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

private theorem chartScalar_map (φ : CoeffRing →+* ℂ) (i : Fin 4) :
    CommRingCat.ofHom (schemeCoefficient (toBase φ)) ≫ (threefold φ).presheaf.map
        (homOfLE (show coordinateOpen φ i ≤ ⊤ from le_top)).op =
      CommRingCat.ofHom (chartCoefficient φ i) ≫ Proj.awayToSection (grade φ) (coord φ i.castSucc) := by
  let U := coordinateOpen φ i
  let e := coordinateChart φ i
  have hb : e.inv ≫ U.ι ≫ toBase φ = Spec.map (CommRingCat.ofHom (chartCoefficient φ i)) :=
    coordinateChart_overBase φ i
  have h : U.ι ≫ toBase φ = e.hom ≫ Spec.map (CommRingCat.ofHom (chartCoefficient φ i)) :=
    (Iso.hom_inv_id_assoc e _).symm.trans (congrArg (fun k => e.hom ≫ k) hb)
  have he := congrArg (fun k : U.toScheme ⟶ Spec (CommRingCat.of ℂ) =>
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ k.appTop ≫ U.topIso.hom) h
  simp only [Scheme.Hom.comp_appTop, U, e, coordinateChart, Proj.basicOpenIsoSpec_hom,
    Proj.basicOpenToSpec_app_top, Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, restrict_top] at he
  simpa only [schemeCoefficient, CommRingCat.ofHom_hom, Category.assoc,
    Proj.basicOpenIsoAway_hom, Iso.inv_hom_id, Category.comp_id, threefold, coordinateOpen] using he

theorem chartScalar (φ : CoeffRing →+* ℂ) (i : Fin 4) (c : ℂ) :
    coefficientOn (threefold φ).sheaf (schemeCoefficient (toBase φ)) (coordinateOpen φ i) c =
      (Proj.awayToSection (grade φ) (coord φ i.castSucc)) (chartCoefficient φ i c) :=
  congrArg (fun k : CommRingCat.of ℂ ⟶ Γ(threefold φ, coordinateOpen φ i) => k.hom c)
    (chartScalar_map φ i)

theorem torusScalar (φ : CoeffRing →+* ℂ) (c : ℂ) :
    coefficientOn (threefold φ).sheaf (schemeCoefficient (toBase φ)) (torus φ) c =
      commonCoefficient φ c := by
  have e := congrArg (res (threefold φ).sheaf (torus_le φ 0)) (chartScalar φ 0 c)
  change res _ _ (res _ _ (schemeCoefficient (toBase φ) c)) = commonCoefficient φ c at e
  rw [res_comp] at e
  exact e

variable (φ : CoeffRing →+* ℂ) (h : IsUnit (φ vertexCoefficient))

private theorem torus_evaluate (s : Γ(threefold φ, torus φ)) :
    evaluate φ (torus φ) (torus_le φ) (commonCoefficient φ) 0
      ((structureChart φ h).coordinates s) = s := by
  let W := torus φ
  let e := CycleQ2HodgeThreefoldTwist.chartFrame φ 0 0 W (torus_le φ 0)
  let p := e.symm s
  have hn := CycleQ2HodgeTwistAnchor.face_frame_evaluation φ 0 h Finset.univ (Finset.mem_univ _) 0 p
  change e (CycleQ2GeometricSheafLocalIso.res
    (CycleQ2GeometricModuleLocalIso.addSheaf (CycleQ2HodgeThreefoldTwist.twist φ 0))
      (show W ≤ W from le_rfl) p) = _ at hn
  rw [CycleQ2GeometricSheafLocalIso.res_self] at hn
  exact hn.symm.trans (e.apply_symm_apply s)

private theorem evaluate_constant (c : ℂ) :
    evaluate φ (torus φ) (torus_le φ) (commonCoefficient φ) 0 (constant c).val =
      commonCoefficient φ c := by
  classical
  simp [evaluate, constant, Fin.sum_univ_three, monomial, CycleQ2HodgeTwistMonomials.units]

include h in
theorem restrict_torus_injective : Function.Injective
    (res (threefold φ).sheaf (show torus φ ≤ ⊤ from le_top)) := by
  intro a b hab
  apply globalMap_injective (structureLaurentSections φ h) (coordinateOpens_cover φ h)
  apply Subtype.ext
  change (structureChart φ h).coordinates (res (threefold φ).sheaf le_top a) =
    (structureChart φ h).coordinates (res (threefold φ).sheaf le_top b)
  exact congrArg (structureChart φ h).coordinates hab

/-- The previously computed Laurent coefficient is the canonical scalar itself. -/
theorem section_eq_scalar (s : Γ(threefold φ, ⊤)) :
    s = schemeCoefficient (toBase φ) (structureSections φ h s) := by
  apply restrict_torus_injective φ h
  let p := globalMap (structureLaurentSections φ h) s
  have hp : (constant (structureSections φ h s)).val = p.val :=
    congrArg Subtype.val (constant_coefficient p)
  calc
    res (threefold φ).sheaf le_top s =
        evaluate φ (torus φ) (torus_le φ) (commonCoefficient φ) 0 p.val :=
      (torus_evaluate φ h _).symm
    _ = commonCoefficient φ (structureSections φ h s) := by rw [← hp, evaluate_constant]
    _ = _ := (torusScalar φ _).symm

include h in
/-- Every actual global function comes from the original structure morphism. -/
theorem scalar_surjective : Function.Surjective (schemeCoefficient (toBase φ)) :=
  fun s => ⟨structureSections φ h s, (section_eq_scalar φ h s).symm⟩

/-- The isomorphism is the canonical ring map, with its multiplication intact. -/
def scalarEquiv : ℂ ≃+* Γ(threefold φ, ⊤) := by
  letI : Nontrivial Γ(threefold φ, ⊤) := (structureSections φ h).symm.injective.nontrivial
  exact RingEquiv.ofBijective (schemeCoefficient (toBase φ))
    ⟨RingHom.injective _, scalar_surjective φ h⟩

open CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2LiteralAmbientSmooth (incidenceFiberToComplex)

/-- Transport uses the actual isomorphism over the original complex point. -/
theorem original_scalar_surjective : Function.Surjective (schemeCoefficient (incidenceFiberToComplex 57)) := by
  intro s
  obtain ⟨c,hc⟩ := scalar_surjective literalEval literal_vertex_unit (literalIso.hom.appTop s)
  refine ⟨c, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso literalIso.hom.appTop).injective
  have hf := CycleQ2GeometricAffineChartSections.schemeCoefficient_comp
    literalIso.hom (incidenceFiberToComplex 57) c
  rw [literalIso_overComplex] at hf
  exact hf.symm.trans hc

end CycleQ2HodgeGlobalConstants
end

#print axioms CycleQ2HodgeGlobalConstants.chartScalar
#print axioms CycleQ2HodgeGlobalConstants.section_eq_scalar
#print axioms CycleQ2HodgeGlobalConstants.scalar_surjective
#print axioms CycleQ2HodgeGlobalConstants.scalarEquiv
#print axioms CycleQ2HodgeGlobalConstants.original_scalar_surjective

/-!
## The top trace on the original fixed threefold and its canonical sheaf

The Laurent comparison is transported by the actual section maps of
`literalIso`. The canonical comparison then uses the glued native residue
frame. Both derived traces use the same three Mayer--Vietoris boundaries
on the original four weight-one opens.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldTopTrace

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2GeometricProjectiveHOne (structureAdditiveSheaf overIsoOfPatchIso)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover)
open CycleQ2LiteralThreefoldHodgeCech (Threefold)
open CycleQ2HodgeTwistCech (Vertex NormalForm sections)
open CycleQ2HodgeTwistCoordinates (Chart HasLaurentSections read nativeTopSectionTrace)
open CycleQ2HodgeTwistTopDerived
open CycleQ2GeometricSheafLocalIso (res res_self)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2GeometricCanonicalGluing (LocalFrame)

local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

abbrev Structure := structureAdditiveSheaf Threefold
abbrev Face (S : Finset Vertex) : Threefold.Opens := S.inf fixedOpen
abbrev Torus : Threefold.Opens := Face Finset.univ

private theorem torus_le_face (S : Finset Vertex) : Torus ≤ Face S :=
  Finset.le_inf (fun i _ => Finset.inf_le (Finset.mem_univ i))

/-- The original scheme isomorphism identifies every standard intersection. -/
theorem literalIso_preimage_face (S : Finset Vertex) :
    literalIso.hom ⁻¹ᵁ Face S = S.inf (coordinateOpen literalEval) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Face]
  | insert i S hi ih =>
    simp only [Face, Finset.inf_insert, Scheme.Hom.preimage_inf,
      literalIso_preimage] at ih ⊢
    exact congrArg (coordinateOpen literalEval i ⊓ ·) ih

private theorem iso_appLE_bijective {X Y : Scheme.{0}} (e : X ≅ Y)
    (U : Y.Opens) (V : X.Opens) (h : e.hom ⁻¹ᵁ U = V) :
    Function.Bijective (e.hom.appLE U V h.ge) := by
  subst V
  rw [Scheme.Hom.appLE_eq_app]
  exact ConcreteCategory.bijective_of_isIso (e.hom.app U)

/-- This equivalence is the original scheme's section pullback. -/
def faceSectionEquiv (S : Finset Vertex) :
    Γ(Threefold, Face S) ≃+* Γ(threefold literalEval, S.inf (coordinateOpen literalEval)) :=
  RingEquiv.ofBijective
    (literalIso.hom.appLE (Face S) (S.inf (coordinateOpen literalEval))
      (literalIso_preimage_face S).ge).hom
    (iso_appLE_bijective literalIso (Face S) _ (literalIso_preimage_face S))

/-- Unfolding of the equivalence; the only place where its definition is opened. -/
theorem faceSectionEquiv_eq (S : Finset Vertex) : faceSectionEquiv S = RingEquiv.ofBijective
    (literalIso.hom.appLE (Face S) (S.inf (coordinateOpen literalEval))
      (literalIso_preimage_face S).ge).hom
    (iso_appLE_bijective literalIso (Face S) _ (literalIso_preimage_face S)) := rfl

/-- The equivalence applied to a section is the section pullback itself. -/
theorem faceSectionEquiv_apply (S : Finset Vertex) (s : Γ(Threefold, Face S)) :
    faceSectionEquiv S s = literalIso.hom.appLE (Face S) (S.inf (coordinateOpen literalEval))
      (literalIso_preimage_face S).ge s := by
  rw [faceSectionEquiv_eq S]
  rfl

/-- Restriction in the additive structure sheaf is the ring restriction, for any scheme. -/
private theorem res_structure_eq {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
    res (structureAdditiveSheaf X) h s = X.presheaf.map (homOfLE h).op s := rfl

/-- Additive restriction as ring restriction, with the small open named in two ways. -/
private theorem res_structure_heq {X : Scheme.{0}} {U V V' : X.Opens} (e : V = V')
    (h : V ≤ U) (h' : V' ≤ U) (s : Γ(X, U)) :
    HEq (res (structureAdditiveSheaf X) h s) (X.presheaf.map (homOfLE h').op s) := by
  subst e
  rfl

/-- The restriction square of a scheme morphism, with the small source open named in two
ways. Stated for an arbitrary morphism, so that its use never unfolds the morphism. -/
private theorem restriction_square_heq {X Y : Scheme.{0}} (j : X ⟶ Y)
    {U O : Y.Opens} {V W W' : X.Opens} (e : W = W') (hO : O ≤ U) (hV : V ≤ j ⁻¹ᵁ U)
    (hW : W' ≤ V) (hWO : W ≤ j ⁻¹ᵁ O) (s : Γ(Y, U)) :
    HEq (j.appLE O W hWO (Y.presheaf.map (homOfLE hO).op s))
      (X.presheaf.map (homOfLE hW).op (j.appLE U V hV s)) := by
  subst e
  exact heq_of_eq (CycleQ2ChartSectionPullback.restriction_square j hO hV hW hWO s)

theorem faceSectionEquiv_restrict (S : Finset Vertex) (s : Γ(Threefold, Face S)) :
    faceSectionEquiv Finset.univ (res Structure (torus_le_face S) s) =
      res (structureAdditiveSheaf (threefold literalEval))
        (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S) (faceSectionEquiv S s) := by
  have e₁ : res Structure (torus_le_face S) s = _ :=
    eq_of_heq (res_structure_heq (X := CycleQ2LiteralAmbientSmooth.IncidenceFiber 57)
      (U := Face S) (V := Torus) (V' := Face Finset.univ) rfl
      (torus_le_face S) (torus_le_face S) s)
  have key := eq_of_heq (restriction_square_heq literalIso.hom
    (U := Face S) (O := Face Finset.univ) (V := S.inf (coordinateOpen literalEval))
    (W := (Finset.univ : Finset Vertex).inf (coordinateOpen literalEval))
    (W' := CycleQ2HodgeTwistAnchor.torus literalEval) rfl
    (torus_le_face S) (literalIso_preimage_face S).ge
    (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S)
    (literalIso_preimage_face Finset.univ).ge s)
  have e₃ := faceSectionEquiv_apply S s
  have e₄ := res_structure_eq (X := threefold literalEval)
    (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S) (faceSectionEquiv S s)
  have c₃ := congrArg (fun y => (threefold literalEval).presheaf.map
    (homOfLE (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S)).op y) e₃
  have c₃' := c₃.symm
  have e₄' := e₄.symm
  refine (congrArg (fun x => faceSectionEquiv Finset.univ x) e₁).trans ?_
  refine (faceSectionEquiv_apply Finset.univ _).trans ?_
  refine key.trans ?_
  exact c₃'.trans e₄'

/-- Laurent coordinates of the actual fixed-fiber structure sections. Reducible so that
its common open is recognised as the torus without unfolding any section. -/
@[reducible] def structureChart : Chart Structure fixedOpen ℂ where
  common := Torus
  le i := Finset.inf_le (Finset.mem_univ i)
  coordinates :=
    (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit).coordinates.comp
      (faceSectionEquiv Finset.univ).toAddEquiv.toAddMonoidHom

/-- The transported chart's coordinate map on an arbitrary torus section. -/
theorem structureChart_coordinates_apply (x : Sections Structure Torus) :
    structureChart.coordinates x =
      (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit).coordinates
        (faceSectionEquiv Finset.univ x) := rfl

/-- Reading a section is restricting it and taking coordinates, for any chart. -/
private theorem read_eq {X : TopCat.{0}} {A : Type} [AddCommGroup A] {F : AbSheaf X}
    {U : Vertex → Opens X} (C : Chart F U A) {W : Opens X} (h : C.common ≤ W)
    (p : Sections F W) : read C h p = C.coordinates (res F h p) := rfl

/-- Reading in the weighted model's torus chart, for an opaque section. -/
private theorem read_torusChart (S : Finset Vertex)
    (p : Γ(threefold literalEval, S.inf (coordinateOpen literalEval))) :
    read (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit)
        (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S) p =
      (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit).coordinates
        (res (structureAdditiveSheaf (threefold literalEval))
          (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S) p) := rfl

/-- Additive restriction with the small open named in two ways. -/
private theorem res_open_heq {X : TopCat.{0}} (F : AbSheaf X) {W P P' : Opens X} (e : P = P')
    (h : P ≤ W) (h' : P' ≤ W) (p : Sections F W) : HEq (res F h p) (res F h' p) := by
  subst e
  rfl

theorem read_structure_face (S : Finset Vertex) (s : Γ(Threefold, Face S)) :
    read structureChart (torus_le_face S) s =
      read (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit)
        (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S) (faceSectionEquiv S s) := by
  have a := read_eq structureChart (torus_le_face S) s
  have a' : _ = res Structure (torus_le_face S) s :=
    eq_of_heq (res_open_heq Structure (P := structureChart.common) (P' := Torus) rfl
      (torus_le_face S) (torus_le_face S) s)
  have b := structureChart_coordinates_apply (res Structure (torus_le_face S) s)
  have c := congrArg
    (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit).coordinates
    (faceSectionEquiv_restrict S s)
  have d := (read_torusChart S (faceSectionEquiv S s)).symm
  have a'' := congrArg (fun x => structureChart.coordinates x) a'
  exact a.trans (a''.trans (b.trans (c.trans d)))

/-- Laurent sections transfer along bijections of sections that commute with reading. Stated
for arbitrary sheaves and charts, so that its use never unfolds either chart. -/
private theorem hasLaurentSections_of_bijective {X X' : TopCat.{0}} {A : Type} [AddCommGroup A]
    {F : AbSheaf X} {F' : AbSheaf X'} {U : Vertex → Opens X} {U' : Vertex → Opens X'}
    (C : Chart F U A) (C' : Chart F' U' A) (t : ℤ)
    (E : ∀ S : Finset Vertex, Sections F (S.inf U) → Sections F' (S.inf U'))
    (hb : ∀ S, Function.Bijective (E S))
    (hE : ∀ (S : Finset Vertex) (h : C.common ≤ S.inf U) (h' : C'.common ≤ S.inf U')
      (s : Sections F (S.inf U)), read C h s = read C' h' (E S s))
    (H : HasLaurentSections C' t) : HasLaurentSections C t where
  injective S hS := by
    intro x y hxy
    apply (hb S).1
    apply H.injective S hS
    exact (hE S _ _ x).symm.trans (hxy.trans (hE S _ _ y))
  range_eq S hS := by
    ext p
    rw [← H.range_eq S hS]
    constructor
    · rintro ⟨s, rfl⟩
      exact AddMonoidHom.mem_range.mpr ⟨E S s, (hE S _ _ s).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨x, rfl⟩ := (hb S).2 s
      exact AddMonoidHom.mem_range.mpr ⟨x, hE S _ _ x⟩

/-- Reading does not depend on how the group structure, the chart, the open, the inclusion or
the section are named. Stated for arbitrary data, so that its use never unfolds a chart. -/
private theorem read_heq {X : TopCat.{0}} {A : Type} (i₁ i₂ : AddCommGroup A) (ei : i₁ = i₂)
    {F : AbSheaf X} {U : Vertex → Opens X} (C : @Chart X F U A i₁) (C' : @Chart X F U A i₂)
    (hC : HEq C C') {W W' : Opens X} (eW : W = W') (h : @Chart.common X F U A i₁ C ≤ W)
    (h' : @Chart.common X F U A i₂ C' ≤ W')
    (p : Sections F W) (p' : Sections F W') (hp : HEq p p') :
    HEq (@read X A i₁ F U C W h p) (@read X A i₂ F U C' W' h' p') := by
  subst ei
  subst eW
  cases hC
  cases hp
  rfl

theorem structureLaurentSections : HasLaurentSections structureChart 0 :=
  hasLaurentSections_of_bijective structureChart
    (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit) 0
    (fun S s => faceSectionEquiv S s) (fun S => (faceSectionEquiv S).bijective)
    (by
      intro S h h' s
      have a := eq_of_heq (read_heq _ _ (by exact rfl) structureChart structureChart HEq.rfl
        (by exact rfl) h (torus_le_face S) s s HEq.rfl)
      have b := read_structure_face S s
      have c := eq_of_heq (read_heq _ Complex.addCommGroup (by exact rfl)
        (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit)
        (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit) HEq.rfl
        (by exact rfl) (CycleQ2HodgeTwistAnchor.torus_le_face literalEval S) h'
        (faceSectionEquiv S s) (faceSectionEquiv S s) HEq.rfl)
      exact a.trans (b.trans c))
    (CycleQ2HodgeTwistTorusChart.structureLaurentSections literalEval literal_vertex_unit)

theorem face_affine (S : Finset Vertex) (hS : S.Nonempty) : IsAffineOpen (Face S) := by
  obtain ⟨i,hi⟩ := hS
  have h : IsAffineOpen (S.inf (coordinateOpen literalEval)) := by
    rw [← CycleQ2HodgeTwistFaces.face_inf literalEval i S hi]
    exact CycleQ2HodgeTwistFaces.face_affine literalEval i _
  have e : literalIso.inv ⁻¹ᵁ (S.inf (coordinateOpen literalEval)) = Face S := by
    rw [← literalIso_preimage_face, ← Scheme.Hom.comp_preimage, literalIso.inv_hom_id]
    rfl
  exact e ▸ h.preimage literalIso.inv

theorem structure_face_acyclic : FaceAcyclic Structure fixedOpen := by
  intro S hS n
  exact CycleQ2GeometricAffineHThree.frame_subsingleton (face_affine S hS).isoSpec
    Structure (Iso.refl _) (n+1)
    (CycleQ2GeometricAffineHThree.affine_H_positive_subsingleton n Γ(Threefold,Face S))

def structureSectionTrace : Γ(Threefold,Torus) →+ ℂ :=
  nativeTopSectionTrace structureLaurentSections

/-- The native top trace is the distinguished Laurent coefficient of the read section, for any
chart with Laurent sections and however the top intersection and the section are named. -/
private theorem nativeTopSectionTrace_eq_read {X : TopCat.{0}} {A : Type} [AddCommGroup A]
    {F : AbSheaf X} {U : Vertex → Opens X} {C : Chart F U A} (H : HasLaurentSections C 0)
    {W : Opens X} (e : Finset.univ.inf U = W) (h : C.common ≤ W)
    (s : Sections F (Finset.univ.inf U)) (s' : Sections F W) (hs : HEq s s') :
    nativeTopSectionTrace H s = (read C h s') 2 CycleQ2HodgeTwistCech.negativeExponent := by
  subst e
  cases hs
  rfl

/-- The transported top trace as a Laurent coefficient, for an opaque torus section. -/
theorem structureSectionTrace_apply (s : Γ(Threefold,Torus)) :
    structureSectionTrace s = (read structureChart (torus_le_face Finset.univ) s) 2
      CycleQ2HodgeTwistCech.negativeExponent := by
  have a := nativeTopSectionTrace_eq_read structureLaurentSections (by exact rfl)
    (torus_le_face Finset.univ) s s HEq.rfl
  have b : structureSectionTrace s = nativeTopSectionTrace structureLaurentSections s := rfl
  exact b.trans a

/-- The weighted model's top trace as a Laurent coefficient, for an opaque section. -/
private theorem torusTrace_eq_read
    (p : Γ(threefold literalEval, Finset.univ.inf (coordinateOpen literalEval))) :
    CycleQ2HodgeTwistTorusChart.structureTopSectionTrace literalEval literal_vertex_unit p =
      (read (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit)
        (CycleQ2HodgeTwistAnchor.torus_le_face literalEval Finset.univ) p) 2
          CycleQ2HodgeTwistCech.negativeExponent := rfl

theorem structureSectionTrace_pullback (s : Γ(Threefold,Torus)) :
    structureSectionTrace s = CycleQ2HodgeTwistTorusChart.structureTopSectionTrace
      literalEval literal_vertex_unit (faceSectionEquiv Finset.univ s) := by
  have h := congrArg (fun v => v 2 CycleQ2HodgeTwistCech.negativeExponent)
    (read_structure_face Finset.univ s)
  have h1 := structureSectionTrace_apply s
  have h2 := (torusTrace_eq_read (faceSectionEquiv Finset.univ s)).symm
  exact h1.trans (h.trans h2)

def structureTrace : Structure.H' 3 ⊤ ≃+ ℂ :=
  derivedTopTraceEquiv Structure fixedOpen structureLaurentSections fixedOpen_cover
    structure_face_acyclic

theorem structureTrace_connecting (s : Γ(Threefold,Torus)) :
    structureTrace (nativeTopConnecting Structure fixedOpen fixedOpen_cover s) =
      structureSectionTrace s :=
  derivedTopTrace_connecting Structure fixedOpen structureLaurentSections fixedOpen_cover
    structure_face_acyclic s

section Framed

variable (M : SheafOfModules.{0}
    (CycleQ2GeometricProjectiveCurve.TwistedModule.ringSheaf Threefold.sheaf))
  (e : LocalFrame Threefold.sheaf M ⊤)

/-- A global native frame transports the same actual Laurent coordinates. -/
@[reducible] def framedChart : Chart (addSheaf M) fixedOpen ℂ where
  common := Torus
  le i := Finset.inf_le (Finset.mem_univ i)
  coordinates := structureChart.coordinates.comp
    (e.app Torus le_top).toAddEquiv.toAddMonoidHom

/-- The framed chart over an arbitrary coordinate map on torus sections. The lemmas below are
proved for this opaque map and then specialised, so that no proof unfolds the Laurent
coordinates of the original threefold. -/
@[reducible] private def framedChartOf (c : Sections Structure Torus →+ NormalForm ℂ) :
    Chart (addSheaf M) fixedOpen ℂ where
  common := Torus
  le i := Finset.inf_le (Finset.mem_univ i)
  coordinates := c.comp (e.app Torus le_top).toAddEquiv.toAddMonoidHom

private theorem read_framedChartOf (c : Sections Structure Torus →+ NormalForm ℂ)
    (S : Finset Vertex) (s : M.val.obj (op (Face S))) :
    read (framedChartOf M e c) (torus_le_face S) s =
      c (res Structure (torus_le_face S) (e.app (Face S) le_top s)) := by
  change c (e.app Torus le_top (res (addSheaf M) (torus_le_face S) s)) = _
  have hn := e.naturality (torus_le_face S) le_top s
  exact congrArg c hn.symm

/-- The framed chart is the framed chart over the structure coordinates. Compared as charts,
before anything is read through them. -/
private theorem framedChart_eq :
    framedChart M e = framedChartOf M e structureChart.coordinates := rfl

theorem read_framed_face (S : Finset Vertex) (s : M.val.obj (op (Face S))) :
    read (framedChart M e) (torus_le_face S) s =
      read structureChart (torus_le_face S) (e.app (Face S) le_top s) := by
  have b := eq_of_heq (read_heq _ _ (by exact rfl) (framedChart M e)
    (framedChartOf M e structureChart.coordinates) (heq_of_eq (framedChart_eq M e)) (by exact rfl)
    (torus_le_face S) (torus_le_face S) s s HEq.rfl)
  have h := read_framedChartOf M e structureChart.coordinates S s
  have r : res Structure (torus_le_face S) (e.app (Face S) le_top s) = _ :=
    eq_of_heq (res_open_heq Structure (P := Torus) (P' := structureChart.common) (by exact rfl)
      (torus_le_face S) (torus_le_face S) (e.app (Face S) le_top s))
  have r' := congrArg (fun y => structureChart.coordinates y) r
  have q := (read_eq structureChart (torus_le_face S) (e.app (Face S) le_top s)).symm
  exact b.trans (h.trans (r'.trans q))

/-- The frame on a standard intersection, as a plain map of sections. Named, so that the
statements below mention it without unfolding it. -/
private def frameMap (S : Finset Vertex) (s : Sections (addSheaf M) (S.inf fixedOpen)) :
    Sections Structure (S.inf fixedOpen) :=
  e.app (Face S) le_top s

private theorem frameMap_eq (S : Finset Vertex) (s : M.val.obj (op (Face S))) :
    frameMap M e S s = e.app (Face S) le_top s := rfl

private theorem frameMap_bijective (S : Finset Vertex) : Function.Bijective (frameMap M e S) :=
  (e.app (Face S) le_top).bijective

theorem framedLaurentSections : HasLaurentSections (framedChart M e) 0 :=
  hasLaurentSections_of_bijective (framedChart M e) structureChart 0
    (frameMap M e) (frameMap_bijective M e)
    (by
      intro S h h' s
      have a := eq_of_heq (read_heq _ _ (by exact rfl) (framedChart M e) (framedChart M e)
        HEq.rfl (by exact rfl) h (torus_le_face S) s s HEq.rfl)
      have b := read_framed_face M e S s
      have c := eq_of_heq (read_heq _ _ (by exact rfl) structureChart structureChart HEq.rfl
        (by exact rfl) (torus_le_face S) h' (e.app (Face S) le_top s)
        (frameMap M e S s) (heq_of_eq (frameMap_eq M e S s).symm))
      exact a.trans (b.trans c))
    structureLaurentSections

include e in
theorem framed_face_acyclic : FaceAcyclic (addSheaf M) fixedOpen := by
  intro S hS n
  let fr : CycleQ2GeometricSheafLocalIso.PatchIso (addSheaf M) Structure (Face S) :=
    { app O hO := (e.app O le_top).toAddEquiv
      naturality hPO hO s := e.naturality hPO le_top s }
  exact CycleQ2GeometricAffineHThree.frame_subsingleton (face_affine S hS).isoSpec
    (addSheaf M) (overIsoOfPatchIso fr) (n+1)
    (CycleQ2GeometricAffineHThree.affine_H_positive_subsingleton n Γ(Threefold,Face S))

def framedSectionTrace : M.val.obj (op Torus) →+ ℂ :=
  nativeTopSectionTrace (framedLaurentSections M e)

theorem framedSectionTrace_frame (s : M.val.obj (op Torus)) :
    framedSectionTrace M e s = structureSectionTrace (e.app Torus le_top s) := by
  have b : framedSectionTrace M e s =
      nativeTopSectionTrace (framedLaurentSections M e) s := rfl
  have a := nativeTopSectionTrace_eq_read (framedLaurentSections M e) (by exact rfl)
    (torus_le_face Finset.univ) s s HEq.rfl
  have h := congrArg (fun v => v 2 CycleQ2HodgeTwistCech.negativeExponent)
    (read_framed_face M e Finset.univ s)
  have d := (structureSectionTrace_apply (e.app (Face Finset.univ) le_top s)).symm
  have ex : e.app (Face Finset.univ) le_top s = e.app Torus le_top s := rfl
  have d' := congrArg (fun x => structureSectionTrace x) ex
  exact b.trans (a.trans (h.trans (d.trans d')))

def framedTrace : (addSheaf M).H' 3 ⊤ ≃+ ℂ :=
  derivedTopTraceEquiv (addSheaf M) fixedOpen (framedLaurentSections M e)
    fixedOpen_cover (framed_face_acyclic M e)

theorem framedTrace_connecting (s : M.val.obj (op Torus)) :
    framedTrace M e (nativeTopConnecting (addSheaf M) fixedOpen fixedOpen_cover s) =
      framedSectionTrace M e s :=
  derivedTopTrace_connecting (addSheaf M) fixedOpen (framedLaurentSections M e)
    fixedOpen_cover (framed_face_acyclic M e) s

/-- The generator is pulled back through the original scheme isomorphism
and multiplied by the specified actual global frame. -/
def framedGenerator (a : ℂ) : M.val.obj (op Torus) :=
  (e.app Torus le_top).symm ((faceSectionEquiv Finset.univ).symm
    (CycleQ2HodgeTwistTorusChart.structureTopGenerator literalEval literal_vertex_unit a))

/-- A linear equivalence applied after its inverse, with the coercions as this file writes
them. Stated for an arbitrary equivalence. -/
private theorem linearEquiv_apply_symm_apply {R P Q : Type*} [Semiring R] [AddCommMonoid P]
    [AddCommMonoid Q] [Module R P] [Module R Q] (f : P ≃ₗ[R] Q) (y : Q) : f (f.symm y) = y :=
  f.apply_symm_apply y

theorem framedSectionTrace_generator (a : ℂ) :
    framedSectionTrace M e (framedGenerator M e a) = a := by
  have s1 := framedSectionTrace_frame M e (framedGenerator M e a)
  have g1 : framedGenerator M e a = (e.app Torus le_top).symm
      ((faceSectionEquiv Finset.univ).symm
        (CycleQ2HodgeTwistTorusChart.structureTopGenerator literalEval literal_vertex_unit a)) :=
    rfl
  have s2 := congrArg (fun z => structureSectionTrace (e.app Torus le_top z)) g1
  have s2' := congrArg (fun z => structureSectionTrace z)
    (linearEquiv_apply_symm_apply (e.app Torus le_top)
      ((faceSectionEquiv Finset.univ).symm
        (CycleQ2HodgeTwistTorusChart.structureTopGenerator literalEval literal_vertex_unit a)))
  have s3 := structureSectionTrace_pullback ((faceSectionEquiv Finset.univ).symm
    (CycleQ2HodgeTwistTorusChart.structureTopGenerator literalEval literal_vertex_unit a))
  have s4 := congrArg
    (fun z => CycleQ2HodgeTwistTorusChart.structureTopSectionTrace literalEval literal_vertex_unit z)
    (RingEquiv.apply_symm_apply (faceSectionEquiv Finset.univ)
      (CycleQ2HodgeTwistTorusChart.structureTopGenerator literalEval literal_vertex_unit a))
  have s5 := CycleQ2HodgeTwistTorusChart.structureTopSectionTrace_generator
    literalEval literal_vertex_unit a
  exact s1.trans (s2.trans (s2'.trans (s3.trans (s4.trans s5))))

def framedClass (a : ℂ) : (addSheaf M).H' 3 ⊤ :=
  nativeTopConnecting (addSheaf M) fixedOpen fixedOpen_cover (framedGenerator M e a)

theorem framedTrace_class (a : ℂ) : framedTrace M e (framedClass M e a) = a := by
  rw [framedClass, framedTrace_connecting, framedSectionTrace_generator]

theorem framedClass_ne_zero {a : ℂ} (ha : a ≠ 0) : framedClass M e a ≠ 0 := by
  intro hz
  apply ha
  have he := congrArg (framedTrace M e) hz
  rwa [framedTrace_class, map_zero] at he

end Framed

open CycleQ2LiteralThreefoldCanonicalFrame

/-- Trace on the actual canonical three-form sheaf of `IncidenceFiber 57`. -/
def canonicalTrace : CanonicalAdditiveSheaf.H' 3 ⊤ ≃+ ℂ :=
  framedTrace CanonicalForms globalFrame

def canonicalSectionTrace : CanonicalForms.val.obj (op Torus) →+ ℂ :=
  framedSectionTrace CanonicalForms globalFrame

theorem canonicalSectionTrace_coefficient (s : CanonicalForms.val.obj (op Torus)) :
    canonicalSectionTrace s = CycleQ2HodgeTwistTorusChart.structureTopSectionTrace
      literalEval literal_vertex_unit
      (faceSectionEquiv Finset.univ (canonicalIso.hom.val.app (op Torus) s)) := by
  rw [canonicalIso_hom]
  exact (framedSectionTrace_frame CanonicalForms globalFrame s).trans
    (structureSectionTrace_pullback _)

theorem canonicalTrace_connecting (s : CanonicalForms.val.obj (op Torus)) :
    canonicalTrace (nativeTopConnecting CanonicalAdditiveSheaf fixedOpen fixedOpen_cover s) =
      canonicalSectionTrace s :=
  framedTrace_connecting CanonicalForms globalFrame s

def canonicalClass (a : ℂ) : CanonicalAdditiveSheaf.H' 3 ⊤ :=
  framedClass CanonicalForms globalFrame a

theorem canonicalTrace_class (a : ℂ) : canonicalTrace (canonicalClass a) = a :=
  framedTrace_class CanonicalForms globalFrame a

theorem canonicalClass_one_ne_zero : canonicalClass 1 ≠ 0 :=
  framedClass_ne_zero CanonicalForms globalFrame one_ne_zero

end CycleQ2LiteralThreefoldTopTrace
end

#print axioms CycleQ2LiteralThreefoldTopTrace.structureLaurentSections
#print axioms CycleQ2LiteralThreefoldTopTrace.canonicalSectionTrace_coefficient
#print axioms CycleQ2LiteralThreefoldTopTrace.canonicalTrace_connecting
#print axioms CycleQ2LiteralThreefoldTopTrace.canonicalClass_one_ne_zero

/-!
## The original chart pullback in the localized cubic coordinates

The shifted native chart algebra and the unshifted cubic are compared
through the actual projective chart morphisms. Consequently the scalar
map below is the pullback by `literalIso`, followed by the same genuine
homogeneous localization used to define the Laurent trace.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldCubicSectionComparison

open CategoryTheory AlgebraicGeometry
open CycleQ2GeometricHodgeThreefold
open CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2LiteralAbelJacobiContraction (T)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedChart chartInclusion)
open CycleQ2LiteralAmbientCylinder (point nativeToIncidence)
open CycleQ2LiteralAbelJacobiQCoordinates
open CycleQ2LiteralAbelJacobiQChartSource (sexticInclusion)
open CycleQ2LiteralAbelJacobiQChartTarget
open CycleQ2NativeSexticChartComparison (toAffine toAffine_fraction toAffine_inclusion)
open CycleQ2LiteralThreefoldCubicCoordinates (LocalCubic localizedMap)
open CycleQ2HodgeEulerChartBinding (affineChart)
open CycleQ2GeometricHodgeThreefoldCubic (Stage chartEquivAdjoinRoot)
open CycleQ2GeometricAffineChartSections (chartSection chartSection_top chartSection_naturality)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2HodgeTwistFaces (face face_inf sectionsEquiv toFace toFace_section)
open CycleQ2HodgeTwistCubicFaces (faceStage faceStage_toFace)
open CycleQ2LiteralThreefoldTopTrace (Face faceSectionEquiv literalIso_preimage_face)

private theorem toAffine_eq_native (i : Fin 4) :
    toAffine point i =
      (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i).toRingHom.comp (nativeToT i) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := sexticFraction_surjective point i a
  rw [toAffine_fraction, RingHom.comp_apply, nativeToT_fraction]
  change CycleQ2HodgeEuler.chartMap literalEval i (CycleQ2HodgeEuler.dehom i p) =
    CycleQ2HodgeEuler.chartMap literalEval i
      (CycleQ2LiteralThreefoldCubicCoordinates.unshiftHom i
        (CycleQ2IncidenceDehomogenizedChart.dehomogenize i p))
  rw [CycleQ2LiteralThreefoldCubicCoordinates.unshiftHom_dehomogenize]

/-- The native algebra equivalence describes the original fixed-fiber
chart square, including the original projective isomorphism. -/
theorem affineChart_toLiteral (i : Fin 4) :
    (affineChart literalEval i).inv ≫ (coordinateOpen literalEval i).ι ≫ literalIso.hom =
      Spec.map (CommRingCat.ofHom
        (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i).toRingHom) ≫
        chartInclusion i := by
  have he : Spec.map (CommRingCat.ofHom (toAffine point i)) =
      Spec.map (CommRingCat.ofHom
        (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (nativeToT i)) := by
    rw [toAffine_eq_native]
    change Spec.map (CommRingCat.ofHom (nativeToT i) ≫ CommRingCat.ofHom
      (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i).toRingHom) = _
    rw [Spec.map_comp]
  have h := congrArg (fun f => f ≫ nativeToIncidence.hom) (toAffine_inclusion point i)
  rw [he] at h
  have h' : (affineChart literalEval i).inv ≫ (coordinateOpen literalEval i).ι ≫
      literalIso.hom =
      Spec.map (CommRingCat.ofHom
        (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i).toRingHom) ≫
        nativeChartInclusion i ≫ nativeToIncidence.hom := by
    simpa only [literalIso, Iso.trans_hom, nativeChartInclusion, sexticInclusion,
      Category.assoc] using h
  rw [nativeChartInclusion_toIncidence] at h'
  exact h'

/-- An algebra equivalence used as a ring homomorphism has the same values. Stated for an
arbitrary equivalence. -/
private theorem algEquiv_toRingHom_apply {R A B : Type} [CommSemiring R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (E : A ≃ₐ[R] B) (a : A) :
    E.toRingHom a = E a := rfl

/-- A chart section does not depend on how the open is named. Stated for an arbitrary chart,
so that its use never unfolds the chart. -/
private theorem chartSection_open_heq {X : Scheme.{0}} {U : X.Opens} {A : Type} [CommRing A]
    (e : U.toScheme ≅ Spec (CommRingCat.of A)) {W W' : X.Opens} (hWW : W = W')
    (h : W ≤ U) (h' : W' ≤ U) (a : A) :
    HEq (chartSection e (Over.mk (homOfLE h)) a) (chartSection e (Over.mk (homOfLE h')) a) := by
  subst hWW
  rfl

/-- Pulling back an original native chart coefficient gives exactly its
unshifted chart polynomial on every standard intersection. -/
theorem faceSectionEquiv_chartAlgebraMap (i : Fin 4) (S : Finset (Fin 4))
    (hi : i ∈ S) (a : T i) :
    faceSectionEquiv S
      (CycleQ2LiteralThreefoldHodgeCech.chartAlgebraMap i (Face S) (Finset.inf_le hi) a) =
      chartSection (affineChart literalEval i)
        (Over.mk (homOfLE (Finset.inf_le hi)))
        (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i a) := by
  have c1 : CycleQ2LiteralThreefoldHodgeCech.chartAlgebraMap i (Face S) (Finset.inf_le hi) a =
      chartSection (fixedChart i).symm
        (Over.mk (@homOfLE (CycleQ2LiteralAmbientSmooth.IncidenceFiber 57).Opens _ (Face S) (fixedOpen i)
          (Finset.inf_le hi))) a := rfl
  have c1' := congrArg (fun x => faceSectionEquiv S x) c1
  have c2 := CycleQ2LiteralThreefoldTopTrace.faceSectionEquiv_apply S
    (chartSection (fixedChart i).symm
      (Over.mk (@homOfLE (CycleQ2LiteralAmbientSmooth.IncidenceFiber 57).Opens _ (Face S) (fixedOpen i)
          (Finset.inf_le hi))) a)
  have key := CycleQ2ChartSectionPullback.chartSection_pullback literalIso.hom (fixedChart i).symm
    (affineChart literalEval i)
    (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i).toRingHom
    (literalIso_preimage i).ge (affineChart_toLiteral i)
    (Face S) (Finset.inf_le hi)
    (@Finset.inf _ CycleQ2HodgeTwistCech.Vertex _ _ S (coordinateOpen literalEval))
    (Finset.inf_le hi) (literalIso_preimage_face S).ge a
  refine c1'.trans (c2.trans (key.trans ?_))
  refine (congrArg _ (rfl : _ = CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i a)).trans ?_
  have c5 := eq_of_heq (chartSection_open_heq (affineChart literalEval i)
    (W := @Finset.inf _ CycleQ2HodgeTwistCech.Vertex _ _ S (coordinateOpen literalEval))
    (W' := S.inf (coordinateOpen literalEval)) (by exact rfl)
    (Finset.inf_le hi) (Finset.inf_le hi)
    (CycleQ2LiteralThreefoldCubicCoordinates.chartEquiv i a))
  exact c5

private theorem coordinateChartSection_top (i : Fin 4) (p : ChartRing literalEval i) :
    chartSection (coordinateChart literalEval i)
        (Over.mk (𝟙 (coordinateOpen literalEval i))) p =
      Proj.awayToSection (grade literalEval) (coord literalEval i.castSucc) p := by
  have h : CommRingCat.ofHom (chartSection (coordinateChart literalEval i)
      (Over.mk (𝟙 (coordinateOpen literalEval i)))) =
      Proj.awayToSection (grade literalEval) (coord literalEval i.castSucc) := by
    rw [chartSection_top]
    simp only [coordinateChart, Proj.basicOpenIsoSpec_hom,
      Proj.basicOpenToSpec_app_top, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (fun k => Proj.awayToSection (grade literalEval)
      (coord literalEval i.castSucc) ≫ k)
        (Iso.inv_hom_id (Proj.basicOpen (grade literalEval)
          (coord literalEval i.castSucc)).topIso)).trans (Category.comp_id _)
  exact ConcreteCategory.congr_hom h p

/-- The identity morphism pulls a section back to itself. -/
private theorem id_appLE_apply {X : Scheme.{0}} (U : X.Opens) (h : U ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U)
    (x : Γ(X, U)) : (𝟙 X : X ⟶ X).appLE U U h x = x := by
  have h1 : (𝟙 X : X ⟶ X).appLE U U h = 𝟙 _ := by
    change (𝟙 X : X ⟶ X).appLE U ((𝟙 X : X ⟶ X) ⁻¹ᵁ U) _ = 𝟙 _
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app]
  rw [h1]
  rfl

private theorem affineChartSection (i : Fin 4) (W : (threefold literalEval).Opens)
    (hW : W ≤ coordinateOpen literalEval i) (p : ChartRing literalEval i) :
    chartSection (affineChart literalEval i) (Over.mk (homOfLE hW))
        (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i p) =
      (threefold literalEval).presheaf.map (homOfLE hW).op
        (Proj.awayToSection (grade literalEval) (coord literalEval i.castSucc) p) := by
  have hc : (affineChart literalEval i).inv ≫ (coordinateOpen literalEval i).ι ≫
      𝟙 (threefold literalEval) =
      Spec.map (CommRingCat.ofHom
        (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i).toRingHom) ≫
        (coordinateChart literalEval i).inv ≫ (coordinateOpen literalEval i).ι := by
    change (Spec.map (CommRingCat.ofHom
      (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i).toRingHom) ≫
      (coordinateChart literalEval i).inv) ≫ (coordinateOpen literalEval i).ι ≫ 𝟙 _ = _
    simp only [Category.comp_id, Category.assoc]
  have ht : chartSection (coordinateChart literalEval i)
        (Over.mk (𝟙 (coordinateOpen literalEval i))) p =
      chartSection (affineChart literalEval i)
        (Over.mk (𝟙 (coordinateOpen literalEval i)))
        (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i p) := by
    have h0 := CycleQ2ChartSectionPullback.chartSection_pullback_top
      (𝟙 (threefold literalEval)) (coordinateChart literalEval i) (affineChart literalEval i)
      (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i).toRingHom
      (le_refl _) hc p
    rw [id_appLE_apply] at h0
    exact h0
  rw [coordinateChartSection_top] at ht
  exact (chartSection_naturality (affineChart literalEval i)
      (Over.homMk (homOfLE hW) : Over.mk (homOfLE hW) ⟶
        Over.mk (𝟙 (coordinateOpen literalEval i)))
      (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i p)).symm.trans
    (congrArg ((threefold literalEval).presheaf.map (homOfLE hW).op) ht.symm)

/-- Actual scheme sections of a standard intersection, expressed in its
original cubic localization. The first map only identifies equal opens. -/
def toCubicSections (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Γ(threefold literalEval, S.inf (coordinateOpen literalEval)) ≃+*
      LocalCubic i (inverted i S) :=
  (CycleQ2GeometricProjectiveCurve.Twisted.resEquiv (threefold literalEval).sheaf
    (face_inf literalEval i S hi).le (face_inf literalEval i S hi).ge).trans
      ((sectionsEquiv literalEval i (inverted i S)).symm.trans
        (faceStage literalEval i literal_vertex_unit (inverted i S)))

theorem toCubicSections_chartSection (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S)
    (a : CycleQ2HodgeEuler.chart literalEval i) :
    toCubicSections i S hi
        (chartSection (affineChart literalEval i) (Over.mk (homOfLE (Finset.inf_le hi))) a) =
      algebraMap (Stage literalEval i literal_vertex_unit) (LocalCubic i (inverted i S))
        (chartEquivAdjoinRoot literalEval i literal_vertex_unit a) := by
  obtain ⟨p, rfl⟩ := (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i).surjective a
  let hW : face literalEval i (inverted i S) ≤ coordinateOpen literalEval i :=
    (face_inf literalEval i S hi).le.trans (Finset.inf_le hi)
  have he :
      CycleQ2GeometricProjectiveCurve.Twisted.resEquiv (threefold literalEval).sheaf
        (face_inf literalEval i S hi).le (face_inf literalEval i S hi).ge
        (chartSection (affineChart literalEval i)
          (Over.mk (homOfLE (Finset.inf_le hi)))
          (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i p)) =
      sectionsEquiv literalEval i (inverted i S) (toFace literalEval i (inverted i S) p) := by
    calc
      _ = chartSection (affineChart literalEval i) (Over.mk (homOfLE hW))
          (CycleQ2HodgeEulerChartBinding.chartEquiv literalEval i p) :=
        chartSection_naturality (affineChart literalEval i)
          (Over.homMk (homOfLE (face_inf literalEval i S hi).le) :
            Over.mk (homOfLE hW) ⟶ Over.mk (homOfLE (Finset.inf_le hi))) _
      _ = (threefold literalEval).presheaf.map (homOfLE hW).op
          (Proj.awayToSection (grade literalEval) (coord literalEval i.castSucc) p) :=
        affineChartSection i _ hW p
      _ = _ := (toFace_section literalEval i (inverted i S) p).symm
  have h1 := congrArg (fun z => faceStage literalEval i literal_vertex_unit (inverted i S)
    ((sectionsEquiv literalEval i (inverted i S)).symm z)) he
  rw [RingEquiv.symm_apply_apply] at h1
  exact h1.trans (faceStage_toFace literalEval i literal_vertex_unit (inverted i S) p)

/-- The original native coefficient map, actual `literalIso` section
pullback and localized cubic map form a commuting square on every face. -/
theorem toCubicSections_chartAlgebraMap (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S)
    (a : T i) :
    toCubicSections i S hi
      (faceSectionEquiv S
        (CycleQ2LiteralThreefoldHodgeCech.chartAlgebraMap i (Face S) (Finset.inf_le hi) a)) =
      localizedMap i (inverted i S) a := by
  rw [faceSectionEquiv_chartAlgebraMap i S hi, toCubicSections_chartSection i S hi]
  rfl

end CycleQ2LiteralThreefoldCubicSectionComparison
end

#print axioms CycleQ2LiteralThreefoldCubicSectionComparison.affineChart_toLiteral
#print axioms CycleQ2LiteralThreefoldCubicSectionComparison.toCubicSections_chartAlgebraMap
