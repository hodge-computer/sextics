import Proposal.BrutalTwoSupportedVanishing
import Proposal.GeometricMarkedFundamentalClass

/-! Actual coefficient purity and filtered purity on the smooth part of
the original graph closure.  The support is the original closed immersion;
only the open on which it is smooth is restricted.  No assertion is made
about filtered extension across the closure boundary.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2AdaptedFilteredSupport

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf freeOpen)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2AdaptedAffineFrame (ExactOnOpen)
open CycleQ2LocalPrincipalGysin (cover union_le supportedQuotient)
open CycleQ2SupportedCechLower
  (restriction_bijective supported_zero_vanishing supported_one_vanishing)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (W : FramedOpen p 4) [IsNoetherianRing Γ(X,W.1)]
  (u : Fin 4 → Γ(X,W.1)) (hu : ExactOnOpen p u)

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  HasDerivedCategory.standard _
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

/-- Actual regular augmented rows give supported coefficient vanishing
in degrees zero and one for every original form term.  In particular,
this includes both Ω² and Ω³, rather than only the top form term. -/
theorem term_below_two (j : ℤ) (n : ℕ) (hn : n < 2) :
    Subsingleton (Ext (supportedQuotient (u 0) (u 1))
      ((relativeDeRhamInt p 4).X j) n) := by
  letI : Algebra k Γ(X,W.1) := (sectionCoefficients p W.1).toAlgebra
  obtain ⟨b,hb⟩ := hu
  have rows := CycleQ2FramedCechFormRow.adapted_augmentedRows p W u b hb
  have hr := restriction_bijective (cover (u 0) (u 1)) (union_le (u 0) (u 1))
    ((relativeDeRhamInt p 4).X j) (rows.1 j) (rows.2 j)
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · exact supported_zero_vanishing _ _ _ hr.injective
  · exact supported_one_vanishing _ _ _ hr.surjective
      (CycleQ2FramedOpenFormCoefficients.term_acyclic p 4 W j 0)

/-- The same actual two-principal-open resolution has no coefficient
Ext in degrees above two.  All four required affine acyclicity inputs
are the published relative-form acyclicity statements. -/
theorem term_above_two (j : ℤ) (n : ℕ) :
    Subsingleton (Ext (supportedQuotient (u 0) (u 1))
      ((relativeDeRhamInt p 4).X j) (n+3)) := by
  let T := cover (u 0) (u 1)
  have hw := CycleQ2FramedOpenFormCoefficients.term_acyclic p 4 W
  have aff {V : X.Opens} (h : V ≤ W.1) (hv : IsAffineOpen V) (a : ℤ) (m : ℕ) :
      Subsingleton (Ext (freeOpen V) ((relativeDeRhamInt p 4).X a) (m+1)) :=
    CycleQ2FramedOpenFormCoefficients.term_acyclic p 4
      ⟨V,hv,CycleQ2FiniteExactAffineAtlas.hasFrame_of_affine_le
        p 4 h W.2.1 hv W.2.2⟩ a m
  have ht : IsAffineOpen T.X₁ := by
    change IsAffineOpen (X.basicOpen (u 0) ⊓ X.basicOpen (u 1))
    rw [← X.basicOpen_mul]
    exact W.2.1.basicOpen _
  exact CycleQ2SupportedCechExt.higher_vanishing T (union_le (u 0) (u 1)) _ n
    (hw j (n+2))
    (aff (X.basicOpen_le (u 0)) (W.2.1.basicOpen (u 0)) j (n+1))
    (aff (X.basicOpen_le (u 1)) (W.2.1.basicOpen (u 1)) j (n+1))
    (aff (T.f₁₂.le.trans (X.basicOpen_le (u 0))) ht j n)

/-- The genuine filtered supported group vanishes below degree four on
every adapted chart.  This is a statement about F² itself, not a
consequence of unfiltered support vanishing. -/
theorem below_four (n : ℤ) (hn : n < 4) :
    Subsingleton ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
        (supportedQuotient (u 0) (u 1)) ⟶
      (DerivedCategory.Q.obj
        (CycleQ2BrutalTwoSupported.complex (relativeDeRhamInt p 4)))⟦n⟧) :=
  CycleQ2BrutalTwoSupported.below_four _ _
    (fun j => term_below_two p W u hu j 0 (by decide))
    (fun j => term_below_two p W u hu j 1 (by decide))
    (fun j n => term_above_two p W u j n) n hn

end CycleQ2AdaptedFilteredSupport

namespace CycleQ2MarkedFilteredSupportPurity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2ClosedGraphSupport (support complement)
open CycleQ2MarkedClosureOpen (goodOpen source_mem_iff)
open CycleQ2SmoothSurfaceGysin (Chart)
open CycleQ2MarkedOpenGysin (exists_chart adapted_chart)
open CycleQ2SmoothTwoChartAgreement (locus_of_span)
open CycleQ2NoetherianSupport (res)

variable {k : Type} [Field k] [CharZero k] {M Z Y : Scheme.{0}}
  (q : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 q]
  (e : Z ⟶ Y) [IsClosedImmersion e] (j : M ⟶ Z) [IsOpenImmersion j]
  [SmoothOfRelativeDimension 2 (j ≫ e ≫ q)]

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from Y)) :=
  HasDerivedCategory.standard _
local instance : HasExt.{1} (AbSheaf (show TopCat from Y)) := HasExt.standard _

private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from Y)) 0

/-- The actual ambient filtered complex, before restricting its support. -/
abbrev complex : CochainComplex (AbSheaf (show TopCat from Y)) ℤ :=
  CycleQ2BrutalTwoSupported.complex (relativeDeRhamInt q 4)

abbrev target : DerivedCategory.{1} (AbSheaf (show TopCat from Y)) :=
  DerivedCategory.Q.obj (complex q)

theorem locally_below_four (O : Y.Opens) (hO : O ≤ goodOpen e j)
    (n : ℕ) (hn : n ≤ 3) (W : Y.Opens) (hW : W ≤ O)
    (z : E.obj (support e W) ⟶ (target q)⟦(n:ℤ)⟧) (y : Y) (hy : y ∈ W) :
    ∃ (T : Y.Opens) (h : T ≤ W), y ∈ T ∧ res (complement e) h z = 0 := by
  by_cases hy' : y ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hy'
    obtain ⟨x,rfl⟩ := (source_mem_iff e j a).mp (hO (hW hy))
    obtain ⟨A,hxA,hAW⟩ := exists_chart q e j x W hy
    obtain ⟨T,h,hxT,w,hw,hf,hg⟩ := adapted_chart q e j A x hxA
    let F : CycleQ2IntrinsicFramedAffineSite.FramedOpen q 4 := ⟨T.1,T.2,⟨w,hw⟩⟩
    letI : Smooth q := SmoothOfRelativeDimension.smooth 4 q
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
    letI : IsNoetherianRing Γ(Y,T.1) := IsLocallyNoetherian.component_noetherian T
    have hz := CycleQ2AdaptedFilteredSupport.below_four q F w hw (n:ℤ) (by omega)
    have hl : CycleQ2LocalPrincipalGysin.locus (w 0) (w 1) =
        (T.1 : Set Y) ∩ Set.range e := by
      rw [hf,hg]
      exact CycleQ2ClosedGraphRestriction.locus_restrict e h A.f A.g
        (locus_of_span e A.U A.f A.g A.equations)
    have he := CycleQ2ClosedGraphSupport.union_eq_complement e (w 0) (w 1) hl
    have hQ {V' W' T' : Y.Opens} (a : V' = W') (v : V' ≤ T') (w' : W' ≤ T') :
        CycleQ2RelativeOpenSupport.quotient v = CycleQ2RelativeOpenSupport.quotient w' := by
      subst W'
      rfl
    have hsrc : support e T.1 = CycleQ2LocalPrincipalGysin.supportedQuotient (w 0) (w 1) :=
      hQ he.symm _ _
    have hsmall : Subsingleton (E.obj (support e T.1) ⟶ (target q)⟦(n:ℤ)⟧) := by
      rw [hsrc]
      exact hz
    exact ⟨T.1,h.trans hAW,hxT,hsmall.allEq _ _⟩
  · refine ⟨W ⊓ complement e,inf_le_left,⟨hy,hy'⟩,?_⟩
    exact (E.map_isZero
      (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph e _ inf_le_right)).eq_of_src _ _

private theorem negative_zero (A : AbSheaf (show TopCat from Y))
    (f : E.obj A ⟶ (target q)⟦(-1:ℤ)⟧) : f = 0 := by
  haveI : (complex q).IsStrictlyGE 2 := inferInstance
  haveI : (target q).IsGE 2 :=
    (DerivedCategory.isGE_Q_obj_iff.{1} (complex q) 2).mpr inferInstance
  apply DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f 0 3 (by decide)
  · infer_instance
  · exact DerivedCategory.TStructure.t.isGE_shift (target q) 2 (-1) 3 (by decide)

variable [NoetherianSpace Y]

/-- Global vanishing on every open contained in the original smooth
boundary complement.  The closure outside this open is not changed. -/
theorem below_four_on (O : Y.Opens) (hO : O ≤ goodOpen e j)
    (n : ℕ) (hn : n ≤ 3) (W : Y.Opens) (hW : W ≤ O)
    (z : E.obj (support e W) ⟶ (target q)⟦(n:ℤ)⟧) : z = 0 := by
  induction n generalizing W with
  | zero =>
    refine CycleQ2NoetherianSupport.eq_of_local_on (complement e) (target q) 0 O
      ?_ hW (b := 0) ?_
    · intro D _ f
      exact negative_zero q (support e D) f
    · intro y hy
      obtain ⟨T,h,hyT,he⟩ := locally_below_four q e j O hO 0 hn W hW z y hy
      exact ⟨T,h,hyT,by simpa only [res,comp_zero] using he⟩
  | succ n ih =>
    refine CycleQ2NoetherianSupport.eq_of_local_on (complement e) (target q)
      ((n+1:ℕ):ℤ) O ?_ hW (b := 0) ?_
    · intro D hD f
      have he : ((n+1:ℕ):ℤ)-1 = (n:ℤ) := by omega
      rw [he] at f
      exact ih (by omega) D hD f
    · intro y hy
      obtain ⟨T,h,hyT,he⟩ := locally_below_four q e j O hO (n+1) hn W hW z y hy
      exact ⟨T,h,hyT,by simpa only [res,comp_zero] using he⟩

/-- The actual filtered degree-four support groups satisfy descent on
the smooth open.  The preceding-degree vanishing is supplied by the
proved regular coefficient rows, not an additional gluing hypothesis. -/
theorem glue_four_on (O : Y.Opens) (hO : O ≤ goodOpen e j)
    {ι : Type*} (U : ι → Y.Opens) (hU : ∀ n, U n ≤ O)
    (a : ∀ n, E.obj (support e (U n)) ⟶ (target q)⟦(4:ℤ)⟧)
    (cover : ∀ y ∈ O, ∃ n, y ∈ U n)
    (agree : ∀ n m (y : Y), y ∈ U n → y ∈ U m →
      ∃ (D : Y.Opens) (d : D ≤ U n) (h : D ≤ U m),
        y ∈ D ∧ res (complement e) d (a n) = res (complement e) h (a m)) :
    ∃ z : E.obj (support e O) ⟶ (target q)⟦(4:ℤ)⟧,
      ∀ n, res (complement e) (hU n) z = a n :=
  CycleQ2NoetherianSupport.global_on (complement e) (target q) 4 O
    (below_four_on q e j O hO 3 (by decide)) U hU a cover agree

end CycleQ2MarkedFilteredSupportPurity
end

#print axioms CycleQ2AdaptedFilteredSupport.term_below_two
#print axioms CycleQ2AdaptedFilteredSupport.below_four
#print axioms CycleQ2MarkedFilteredSupportPurity.below_four_on
#print axioms CycleQ2MarkedFilteredSupportPurity.glue_four_on
