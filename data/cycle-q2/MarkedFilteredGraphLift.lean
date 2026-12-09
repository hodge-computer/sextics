import Proposal.FilteredGraphChanges
import Proposal.MarkedFilteredSupportPurity
import Proposal.FilteredOrdinaryCechBinding
import Proposal.GeometricIntrinsicOrdinaryComparison

/-! A genuine F² lift of the original normalized graph class on its
smooth boundary complement.  The native closed logarithmic corrections
supply chart agreement in F² itself.  The actual regular coefficient
rows supply filtered descent.  Forgetting the lift is then identified
with the existing normalized graph class by its published uniqueness
statement, not by assuming the forgetful map injective.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2MarkedFilteredGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2FiniteExactAffineAtlas (HasFrame)
open CycleQ2ClosedGraphSupport (complement support)
open CycleQ2FilteredGraphSupport (classOf)
open CycleQ2SmoothSurfaceGysin (Chart)
open CycleQ2SmoothTwoChartAgreement (locus_of_span pairFrame restriction)
open CycleQ2MarkedOpenGysin (exists_chart exists_matrix)
open CycleQ2MarkedClosureOpen (goodOpen source_mem_iff)
open CycleQ2NoetherianSupport (res)

variable {k : Type} [Field k] [CharZero k] {M Z Y : Scheme.{0}}
  (q : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 q]
  (e : Z ⟶ Y) [IsClosedImmersion e] (j : M ⟶ Z) [IsOpenImmersion j]
  [SmoothOfRelativeDimension 2 (j ≫ e ≫ q)]

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from Y)) :=
  HasDerivedCategory.standard _

private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from Y)) 0
private abbrev K : DerivedCategory.{1} (AbSheaf (show TopCat from Y)) :=
  DerivedCategory.Q.obj (CycleQ2FilteredLogSupport.complex q 4)

/-- The same original closure equation chart, with its original ordered
logarithm, now valued in F². -/
abbrev chartClass (A : Chart q e) :=
  classOf e A.f A.g q 4
    (locus_of_span e A.U A.f A.g A.equations) (pairFrame q A.U A.frame A.f A.g)

private theorem span_restrict {T U : Y.affineOpens} (h : T.1 ≤ U.1)
    (f g : Γ(Y,U.1)) (hf : Ideal.span {f,g} = e.ker.ideal U) :
    Ideal.span {CycleQ2LocalPrincipalRestriction.res h f,CycleQ2LocalPrincipalRestriction.res h g} =
      e.ker.ideal T := by
  rw [← e.ker.map_ideal (U := T) (V := U) h,← hf,Ideal.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

private theorem same_chart_agreement (U : Y.affineOpens) (hU : HasFrame q 4 U.1)
    (x : M) (hx : e (j x) ∈ U.1) (f g f' g' : Γ(Y,U.1))
    (hf : Ideal.span {f,g} = e.ker.ideal U) (hg : Ideal.span {f',g'} = e.ker.ideal U)
    (ho : IsAffineOpen (CycleQ2LocalPrincipalGysin.cover f g).X₁ ∧
      HasFrame q 4 (CycleQ2LocalPrincipalGysin.cover f g).X₁)
    (hn : IsAffineOpen (CycleQ2LocalPrincipalGysin.cover f' g').X₁ ∧
      HasFrame q 4 (CycleQ2LocalPrincipalGysin.cover f' g').X₁) :
    ∃ (V : Y.affineOpens) (h : V.1 ≤ U.1), e (j x) ∈ V.1 ∧
      restriction e h ≫ classOf e f g q 4 (locus_of_span e U f g hf) ho =
        restriction e h ≫ classOf e f' g' q 4 (locus_of_span e U f' g' hg) hn := by
  obtain ⟨a,b,c,d,he,he',hd⟩ := exists_matrix q e j U x hx f g f' g' hf hg
  subst f'
  subst g'
  exact CycleQ2FilteredGraphPivotRestriction.exists_comparison e q 4 U hU (e (j x))
    f g a b c d hd (locus_of_span e U f g hf) (locus_of_span e U _ _ hg)

private theorem restriction_comp {T V U : Y.Opens} (h : T ≤ V) (a : V ≤ U) :
    restriction e h ≫ restriction e a = restriction e (h.trans a) := by
  unfold CycleQ2SmoothTwoChartAgreement.restriction
  rw [← Functor.map_comp,CycleQ2RelativeSupportComposition.supportMap_comp]

/-- Coordinate independence for the original closure ideal, proved at
the original marked points. No smoothness of the discarded closure is
used. -/
theorem chart_agreement (A B : Chart q e) (x : M)
    (hxA : e (j x) ∈ A.U.1) (hxB : e (j x) ∈ B.U.1) :
    ∃ (T : Y.affineOpens) (a : T.1 ≤ A.U.1) (b : T.1 ≤ B.U.1),
      e (j x) ∈ T.1 ∧ restriction e a ≫ chartClass q e A =
        restriction e b ≫ chartClass q e B := by
  have hx : e (j x) ∈ A.U.1 ⊓ B.U.1 := ⟨hxA,hxB⟩
  obtain ⟨V',⟨hV,hfr⟩,hxV,hVW⟩ :=
    (Opens.isBasis_iff_nbhd.mp (CycleQ2FiniteExactAffineAtlas.isBasis q 4)) hx
  let V : Y.affineOpens := ⟨V',hV⟩
  have a : V.1 ≤ A.U.1 := hVW.trans inf_le_left
  have b : V.1 ≤ B.U.1 := hVW.trans inf_le_right
  let af := CycleQ2LocalPrincipalRestriction.res a A.f
  let ag := CycleQ2LocalPrincipalRestriction.res a A.g
  let bf := CycleQ2LocalPrincipalRestriction.res b B.f
  let bg := CycleQ2LocalPrincipalRestriction.res b B.g
  have ha := pairFrame q V hfr af ag
  have hb := pairFrame q V hfr bf bg
  obtain ⟨T,m,hxT,hcomp⟩ := same_chart_agreement q e j V hfr x hxV af ag bf bg
    (span_restrict e a A.f A.g A.equations) (span_restrict e b B.f B.g B.equations) ha hb
  have hrA := CycleQ2FilteredGraphRestriction.classOf_restrict e a A.f A.g
    (locus_of_span e A.U A.f A.g A.equations) q 4 (pairFrame q A.U A.frame A.f A.g) ha
  have hrB := CycleQ2FilteredGraphRestriction.classOf_restrict e b B.f B.g
    (locus_of_span e B.U B.f B.g B.equations) q 4 (pairFrame q B.U B.frame B.f B.g) hb
  refine ⟨T,m.trans a,m.trans b,hxT,?_⟩
  rw [← restriction_comp e m a,← restriction_comp e m b,Category.assoc,Category.assoc]
  exact (congrArg (fun v => restriction e m ≫ v) hrA).trans
    (hcomp.trans (congrArg (fun v => restriction e m ≫ v) hrB).symm)

/-- Filtered normalization uses every original equation chart inside the
open.  It retains the original closure support source. -/
def Normalized (O : Y.Opens) (z : E.obj (support e O) ⟶ (K q)⟦(4:ℤ)⟧) : Prop :=
  ∀ (A : Chart q e) (hA : A.U.1 ≤ O), res (complement e) hA z = chartClass q e A

variable [NoetherianSpace Y]

/-- The normalized graph class exists inside the genuine F² complex on
every open avoiding the original closure boundary. -/
theorem exists_normalized (O : Y.Opens) (hO : O ≤ goodOpen e j) :
    ∃ z : E.obj (support e O) ⟶ (K q)⟦(4:ℤ)⟧, Normalized q e O z := by
  let Ch := {A : Chart q e // A.U.1 ≤ O}
  let U : Option Ch → Y.Opens
    | none => O ⊓ complement e
    | some A => A.val.U.1
  have hU : ∀ n, U n ≤ O := by
    intro n
    cases n with
    | none => exact inf_le_left
    | some A => exact A.property
  let c : ∀ n, E.obj (support e (U n)) ⟶ (K q)⟦(4:ℤ)⟧ := fun n =>
    match n with
    | none => 0
    | some A => chartClass q e A.val
  have cover : ∀ y ∈ O, ∃ n, y ∈ U n := by
    intro y hy
    by_cases he : y ∈ Set.range e
    · obtain ⟨a,rfl⟩ := he
      obtain ⟨x,rfl⟩ := (source_mem_iff e j a).mp (hO hy)
      obtain ⟨A,hx,hA⟩ := exists_chart q e j x O hy
      exact ⟨some ⟨A,hA⟩,hx⟩
    · exact ⟨none,hy,he⟩
  have agree : ∀ n m (y : Y), y ∈ U n → y ∈ U m →
      ∃ (T : Y.Opens) (a : T ≤ U n) (b : T ≤ U m),
        y ∈ T ∧ res (complement e) a (c n) = res (complement e) b (c m) := by
    intro n m y hn hm
    by_cases he : y ∈ Set.range e
    · obtain ⟨a,rfl⟩ := he
      obtain ⟨x,rfl⟩ := (source_mem_iff e j a).mp (hO (hU n hn))
      cases n with
      | none => exact False.elim (hn.2 ⟨j x,rfl⟩)
      | some A =>
        cases m with
        | none => exact False.elim (hm.2 ⟨j x,rfl⟩)
        | some B =>
          obtain ⟨T,a,b,hx,hab⟩ := chart_agreement q e j A.val B.val x hn hm
          exact ⟨T.1,a,b,hx,hab⟩
    · refine ⟨(U n ⊓ U m) ⊓ complement e,inf_le_left.trans inf_le_left,
        inf_le_left.trans inf_le_right,⟨⟨hn,hm⟩,he⟩,?_⟩
      exact (E.map_isZero
        (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph e _ inf_le_right)).eq_of_src _ _
  obtain ⟨z,hz⟩ := CycleQ2MarkedFilteredSupportPurity.glue_four_on q e j O hO U hU c cover agree
  exact ⟨z,fun A hA => hz (some ⟨A,hA⟩)⟩

/-- The actual morphism that forgets the stupid filtration. -/
abbrev forget : K q ⟶ DerivedCategory.Q.obj (relativeDeRhamInt q 4) :=
  DerivedCategory.Q.map (CycleQ2FilteredLogSupport.inclusion q 4)

abbrev forgetFour : (K q)⟦(4:ℤ)⟧ ⟶
    (DerivedCategory.Q.obj (relativeDeRhamInt q 4))⟦(4:ℤ)⟧ :=
  (shiftFunctor (DerivedCategory (AbSheaf (show TopCat from Y))) (4:ℤ)).map (forget q)

omit [NoetherianSpace Y] [SmoothOfRelativeDimension 2 (j ≫ e ≫ q)] in
theorem chartClass_forget (A : Chart q e) :
    chartClass q e A ≫ forgetFour q = CycleQ2SmoothSurfaceGysin.chartClass q e A :=
  CycleQ2FilteredLogSupport.classOf_forget q 4 A.f A.g e
    (locus_of_span e A.U A.f A.g A.equations) (pairFrame q A.U A.frame A.f A.g)

omit [NoetherianSpace Y] [SmoothOfRelativeDimension 2 (j ≫ e ≫ q)] in
/-- Forgetting the filtered normalization gives precisely the published
ordinary normalization on every original equation chart. -/
theorem normalized_forget (O : Y.Opens)
    (z : E.obj (support e O) ⟶ (K q)⟦(4:ℤ)⟧) (hz : Normalized q e O z) :
    CycleQ2MarkedOpenGysin.Normalized q e O (z ≫ forgetFour q) := by
  intro A hA
  change restriction e hA ≫ (z ≫ forgetFour q) = _
  rw [← Category.assoc]
  change res (complement e) hA z ≫ forgetFour q = _
  rw [hz A hA,chartClass_forget]

variable [Algebra ℂ k]

/-- A lift of the already constructed normalized class, on the original
smooth open.  No choice of a new unfiltered graph class is made. -/
theorem exists_lift_of_normalized (O : Y.Opens) (hO : O ≤ goodOpen e j)
    (Γ : E.obj (support e O) ⟶
      (DerivedCategory.Q.obj (relativeDeRhamInt q 4))⟦(4:ℤ)⟧)
    (hΓ : CycleQ2MarkedOpenGysin.Normalized q e O Γ) :
    ∃ z : E.obj (support e O) ⟶ (K q)⟦(4:ℤ)⟧,
      Normalized q e O z ∧ z ≫ forgetFour q = Γ := by
  obtain ⟨z,hz⟩ := exists_normalized q e j O hO
  refine ⟨z,hz,?_⟩
  exact CycleQ2MarkedOpenGysin.normalized_unique q e j O hO
    (z ≫ forgetFour q) Γ (normalized_forget q e O z hz) hΓ

/-- Applied to the published full-closure support class, this supplies
only its filtered restriction to the smooth boundary complement.  It
makes no filtered extension claim across the omitted boundary. -/
theorem exists_lift_of_full_normalization
    (Γ : E.obj (support e ⊤) ⟶
      (DerivedCategory.Q.obj (relativeDeRhamInt q 4))⟦(4:ℤ)⟧)
    (hΓ : CycleQ2MarkedOpenGysin.Normalized q e (goodOpen e j)
      (res (complement e) (show goodOpen e j ≤ ⊤ from le_top) Γ)) :
    ∃ z : E.obj (support e (goodOpen e j)) ⟶ (K q)⟦(4:ℤ)⟧,
      Normalized q e (goodOpen e j) z ∧
      z ≫ forgetFour q = res (complement e) le_top Γ :=
  exists_lift_of_normalized q e j (goodOpen e j) le_rfl _ hΓ

end CycleQ2MarkedFilteredGraph
end

#print axioms CycleQ2MarkedFilteredGraph.chart_agreement
#print axioms CycleQ2MarkedFilteredGraph.exists_lift_of_normalized
#print axioms CycleQ2MarkedFilteredGraph.exists_lift_of_full_normalization

noncomputable section

namespace CycleQ2MarkedFilteredGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRham relativeDeRhamInt)
open CycleQ2ClosedGraphSupport (complement support)
open CycleQ2MarkedClosureOpen (goodOpen)
open CycleQ2NoetherianSupport (res)
open CycleQ2SharedIntrinsic (nativeSectionMorphism ordinaryEquiv ordinaryImage)

attribute [local instance] HasExt.standard HasDerivedCategory.standard

variable {k : Type} [Field k] [CharZero k] [Algebra ℂ k]
  {M Z Y : Scheme.{0}} [Y.IsSeparated] [NoetherianSpace Y]
  (q : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 q]
  (e : Z ⟶ Y) [IsClosedImmersion e] (j : M ⟶ Z) [IsOpenImmersion j]
  [SmoothOfRelativeDimension 2 (j ≫ e ≫ q)]

private instance nativeBound : (relativeDeRhamInt q 4).IsStrictlyGE 0 :=
  ⟨fun n hn => (relativeDeRham q 4).isZero_extend_X
    (ComplexShape.embeddingUpIntGE 0) n hn⟩

private theorem nativeSection_bijective (O : Y.Opens) (hO : IsAffineOpen O) (p : ℕ) :
    Function.Bijective (((nativeSectionMorphism q 4).app O).f (Int.ofNat p)) := by
  let E := ((sheafToPresheaf (Opens.grothendieckTopology (show TopCat from Y))
    AddCommGrpCat).mapIso (CycleQ2SharedIntrinsic.natTerm (relativeDeRham q 4) p)).app (op O)
  change Function.Bijective (fun ω =>
    E.inv (CycleQ2NativeCarrierTransport.sectionMap q 4 p O ω))
  exact (ConcreteCategory.bijective_of_isIso E.inv).comp
    (CycleQ2NativeCarrierTransport.sectionMap_bijective q 4 p hO)

/-- The actual ordinary image of the original full-closure graph class
has a genuine F² representative after the prescribed open pullback
avoiding the original closure boundary. The cohomology class on the
right is the existing `ordinaryImage`, with its existing comparison.
The normalized F² lift and its coefficient cocycle are retained. -/
theorem ordinaryImage_restrict_filtered
    {X : Scheme.{0}} [X.IsSeparated] (a : X ⟶ Y) [IsOpenImmersion a]
    (ha : a.opensRange ≤ goodOpen e j)
    (covY : Nonempty (FinAffineCover Y)) (covX : Nonempty (FinAffineCover X))
    (Γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from Y)) 0).obj
      (support e ⊤) ⟶ (DerivedCategory.Q.obj (relativeDeRhamInt q 4))⟦(4 : ℤ)⟧)
    (hΓ : CycleQ2MarkedOpenGysin.Normalized q e (goodOpen e j)
      (res (complement e) (show goodOpen e j ≤ ⊤ from le_top) Γ)) :
    ∃ (V : FinAffineCover X) (z : (cechDeRhamBicomplex (a ≫ q) V).totObj 4)
      (hz : (cechDeRhamBicomplex (a ≫ q) V).totD 4 z = 0),
      CycleQ2FilteredCup.FiltrationTwo (a ≫ q) V z ∧
      H_dR_equiv (a ≫ q) covX V 4 ((cechDeRhamComplex (a ≫ q) V).mkH 4 z hz) =
        H_dR_pullback (f := a) (sY := q) rfl covX covY 4 (ordinaryImage q e covY Γ) ∧
      ∃ ζ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from Y)) 0).obj
          (support e a.opensRange) ⟶
          (DerivedCategory.Q.obj (CycleQ2FilteredLogSupport.complex q 4))⟦(4 : ℤ)⟧,
        Normalized q e a.opensRange ζ ∧
        ζ ≫ forgetFour q = res (complement e) (show a.opensRange ≤ ⊤ from le_top) Γ ∧
        CycleQ2FilteredOrdinaryCechBinding.RepresentsPullbackLift q
          (relativeDeRhamInt q 4) (nativeSectionMorphism q 4)
          (fun O hO n => CycleQ2AffineExteriorComparison.term_acyclic q 4 hO n)
          a V ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from Y)) 0).map
            (CycleQ2SupportMV.π (complement e) a.opensRange) ≫ ζ) z := by
  let E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from Y)) 0
  let O := a.opensRange
  let ΓO := res (complement e) (show O ≤ ⊤ from le_top) Γ
  have hΓO : CycleQ2MarkedOpenGysin.Normalized q e O ΓO := by
    have hn := CycleQ2MarkedOpenGysin.normalized_restrict q e ha
      (res (complement e) (show goodOpen e j ≤ ⊤ from le_top) Γ) hΓ
    simpa only [ΓO, res, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      CycleQ2SupportMV.inc_comp] using hn
  obtain ⟨ζ, hζ, hforget⟩ := exists_lift_of_normalized q e j O ha ΓO hΓO
  let γ := E.map (CycleQ2SupportMV.π (complement e) O) ≫ ζ
  have hγ : γ ≫ (DerivedCategory.Q.map (CycleQ2BrutalTwoSupported.inclusion
        (relativeDeRhamInt q 4)))⟦(4 : ℤ)⟧' =
      E.map (freeOpenMap (show O ≤ ⊤ from le_top)) ≫
        ordinaryEquiv q 4 covY 4 (ordinaryImage q e covY Γ) := by
    change (E.map (CycleQ2SupportMV.π (complement e) O) ≫ ζ) ≫ forgetFour q =
      E.map (freeOpenMap (show O ≤ ⊤ from le_top)) ≫
        (ordinaryEquiv q 4 covY 4)
          ((ordinaryEquiv q 4 covY 4).symm (E.map (CycleQ2SupportMV.π (complement e) ⊤) ≫ Γ))
    rw [Category.assoc, hforget, AddEquiv.apply_symm_apply]
    change E.map (CycleQ2SupportMV.π (complement e) O) ≫
        E.map (CycleQ2SupportMV.inc (complement e) (show O ≤ ⊤ from le_top)) ≫ Γ =
      E.map (freeOpenMap (show O ≤ ⊤ from le_top)) ≫
        E.map (CycleQ2SupportMV.π (complement e) ⊤) ≫ Γ
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    exact congrArg (fun f => E.map f ≫ Γ)
      (CycleQ2SupportMV.natural (complement e) (show O ≤ ⊤ from le_top))
  obtain ⟨V, z, hz, hfil, hclass, hrep⟩ :=
    CycleQ2FilteredOrdinaryCechBinding.exists_filtered_pullback q
    (relativeDeRhamInt q 4) (CycleQ2MarkedOrdinaryComparison.sectionResolution (relativeDeRhamInt q 4))
    (nativeSectionMorphism q 4) (fun O hO => CycleQ2SharedIntrinsic.nativeSectionMorphism_qis q 4 hO)
    (nativeSection_bijective q)
    (fun O hO n => CycleQ2AffineExteriorComparison.term_acyclic q 4 hO n)
    a covY covX (ordinaryImage q e covY Γ) γ hγ
  exact ⟨V, z, hz, hfil, hclass, ζ, hζ, hforget, hrep⟩

end CycleQ2MarkedFilteredGraph
end

#print axioms CycleQ2MarkedFilteredGraph.ordinaryImage_restrict_filtered
