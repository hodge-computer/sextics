import Proposal.FilteredLogarithmicSupport
import Proposal.GeometricLogarithmicGraphAgreement

/-! Actual generator changes in the stupid F² complex.  The native
restriction, scale, swap, shear, and matrix-pivot proofs are replayed
with the filtered logarithmic sections.  In particular, no injectivity
of the forgetful map on supported cohomology is used.

The section proofs retain the original two-open covers, restriction
maps, closed two-form corrections, and signs at pin aa6b96f.
Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2FilteredGraphSupport
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2FiniteExactAffineAtlas (HasFrame)
open CycleQ2LocalPrincipalGysin (cover locus)

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {W : X.Opens} (f g : Γ(X,W))

/-- The filtered logarithmic class with the same argument order as the
published graph-relative class. -/
abbrev classOf {k : Type} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) [SmoothOfRelativeDimension r p]
    (he : locus f g = (W : Set X) ∩ Set.range i)
    (h : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁) :=
  CycleQ2FilteredLogSupport.classOf p r f g i he h

end CycleQ2FilteredGraphSupport

namespace CycleQ2FilteredPrincipalRestriction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2LocalPrincipalGysin (cover union_le)
open CycleQ2FilteredLogSupport (localClass)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComparison (pullback_class)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2IntrinsicLogSupportClass (logForm logForm_closed)
open CycleQ2FilteredLogSupport (shiftedSection shiftedSection_restrict shiftedSection_closed)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2IntrinsicPrincipalScale (log_restrict)
open CycleQ2PrincipalLogRestriction (unit_restrict)
open CycleQ2PrincipalLogSupportClass (restrictionUnit restrictionUnit_val)
open CycleQ2FiniteExactAffineAtlas (HasFrame)

variable {X : Scheme.{0}} {V W : X.Opens} (e : V ≤ W)

abbrev res (f : Γ(X,W)) : Γ(X,V) :=
  X.presheaf.map (homOfLE e).op f

theorem basic_le (f : Γ(X,W)) : X.basicOpen (res e f) ≤ X.basicOpen f := by
  rw [res,X.basicOpen_res]
  exact inf_le_right

private theorem unit_res (f : Γ(X,W)) {T : X.Opens} (h : T ≤ X.basicOpen (res e f)) :
    restrictionUnit (res e f) h = restrictionUnit f (h.trans (basic_le e f)) := by
  apply Units.ext
  rw [restrictionUnit_val,restrictionUnit_val]
  dsimp only [res]
  rw [← CommRingCat.comp_apply,← Functor.map_comp]
  exact congrArg (fun p => X.presheaf.map p f) (Subsingleton.elim _ _)

variable {k : Type} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k))
  (r : ℕ) [SmoothOfRelativeDimension r p] (f g : Γ(X,W))

private abbrev A := AbSheaf (show TopCat from X)
local instance : HasDerivedCategory.{1} (A (X := X)) := HasDerivedCategory.standard _
private abbrev E := DerivedCategory.singleFunctor (A (X := X)) 0
private abbrev K := CycleQ2FilteredLogSupport.complex p r

private theorem relativeOfSection_congr {K' : CochainComplex (A (X := X)) ℤ} (q : ℤ)
    (S : (Opens.grothendieckTopology (show TopCat from X)).MayerVietorisSquare)
    {V' : X.Opens} (h : S.X₄ ≤ V') {z z' : ((K'⟦q⟧).X 0).obj.obj (op S.X₁)}
    (hz : ((K'⟦q⟧).d 0 1).hom.app (op S.X₁) z = 0)
    (hz' : ((K'⟦q⟧).d 0 1).hom.app (op S.X₁) z' = 0) (he : z = z') :
    CycleQ2RelativeOpenSupport.relativeOfSection q S h z hz =
      CycleQ2RelativeOpenSupport.relativeOfSection q S h z' hz' := by
  subst z'
  rfl

theorem class_restrict
    (ho : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁)
    (hn : IsAffineOpen (cover (res e f) (res e g)).X₁ ∧ HasFrame p r (cover (res e f) (res e g)).X₁) :
    (E (X := X)).map (supportMap (union_le (res e f) (res e g)) (union_le f g)
      (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃ ≫ localClass p r f g ho =
    localClass p r (res e f) (res e g) hn := by
  let U := (cover f g).X₁
  let T := (cover (res e f) (res e g)).X₁
  let B : FramedOpen p r := ⟨U,ho⟩
  let C : FramedOpen p r := ⟨T,hn⟩
  let h : T ≤ U := inf_le_inf (basic_le e f) (basic_le e g)
  let a := restrictionUnit f (show U ≤ X.basicOpen f from inf_le_left)
  let b := restrictionUnit g (show U ≤ X.basicOpen g from inf_le_right)
  let a' := restrictionUnit (res e f) (show T ≤ X.basicOpen (res e f) from inf_le_left)
  let b' := restrictionUnit (res e g) (show T ≤ X.basicOpen (res e g) from inf_le_right)
  let u := logForm p r B a b
  let v := logForm p r C a' b'
  let z := shiftedSection p r B u
  have hz := shiftedSection_closed p r B u (logForm_closed p r B a b)
  have he := pullback_class (K := K p r) 2 (basic_le e f) (basic_le e g)
    (union_le (res e f) (res e g)) (union_le f g) e z hz
  unfold localClass
  refine he.trans ?_
  have hu : CycleQ2IntrinsicLogSupportClass.ordinaryRestrict p r B (B' := C) (homOfLE h) u = v := by
    let : Algebra k Γ(X,U) := (sectionCoefficients p U).toAlgebra
    let : Algebra k Γ(X,T) := (sectionCoefficients p T).toAlgebra
    dsimp only [u,v]
    rw [log_restrict]
    have ha : Units.map (restrict p h).toRingHom a = a' :=
      (unit_restrict f inf_le_left h).trans (unit_res e f inf_le_left).symm
    have hb : Units.map (restrict p h).toRingHom b = b' :=
      (unit_restrict g inf_le_right h).trans (unit_res e g inf_le_right).symm
    rw [ha,hb]
  have hw := (shiftedSection_restrict p r B (B' := C) (homOfLE h) u).trans
    (congrArg (shiftedSection p r C) hu)
  exact relativeOfSection_congr 2 _ _ _ _ hw

end CycleQ2FilteredPrincipalRestriction

namespace CycleQ2FilteredGraphRestriction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2ClosedGraphSupport (complement union_eq_complement)
open CycleQ2FilteredGraphSupport (classOf)
open CycleQ2LocalPrincipalGysin (cover locus union_le)
open CycleQ2FilteredLogSupport (localClass)
open CycleQ2FilteredPrincipalRestriction (res basic_le class_restrict)
open CycleQ2PrincipalLogSupportClass (support_eq_zeroLocus)
open CycleQ2FiniteExactAffineAtlas (HasFrame)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComposition (supportMap_comp)

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {V W : X.Opens} (e : V ≤ W) (f g : Γ(X,W))
  (he : locus f g = (W : Set X) ∩ Set.range i)

include he in
theorem locus_restrict : locus (res e f) (res e g) = (V : Set X) ∩ Set.range i := by
  have h : (cover (res e f) (res e g)).X₄ = V ⊓ complement i := by
    change X.basicOpen (res e f) ⊔ X.basicOpen (res e g) = _
    rw [res,res,X.basicOpen_res,X.basicOpen_res,← inf_sup_left,
      show X.basicOpen f ⊔ X.basicOpen g = W ⊓ complement i from union_eq_complement i f g he,
      ← inf_assoc,inf_eq_left.mpr e]
  unfold locus
  rw [← support_eq_zeroLocus]
  change (V : Set X) ∩ ((cover (res e f) (res e g)).X₄ : Set X)ᶜ = _
  rw [h]
  ext x
  change (x ∈ V ∧ ¬ (x ∈ V ∧ x ∉ Set.range i)) ↔ x ∈ V ∧ x ∈ Set.range i
  tauto

variable {k : Type} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k))
  (r : ℕ) [SmoothOfRelativeDimension r p]

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _
private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0
private abbrev cle (i : Z ⟶ X) [IsClosedImmersion i] (W : X.Opens) : W ⊓ complement i ≤ W := inf_le_left

theorem classOf_restrict
    (ho : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁)
    (hn : IsAffineOpen (cover (res e f) (res e g)).X₁ ∧ HasFrame p r (cover (res e f) (res e g)).X₁) :
    E.map (supportMap (cle i V) (cle i W) (inf_le_inf e le_rfl) e).τ₃ ≫ classOf i f g p r he ho =
      classOf i (res e f) (res e g) p r (locus_restrict i e f g he) hn := by
  let hO := union_le f g
  let hN := union_le (res e f) (res e g)
  let ht : V ⊓ complement i ≤ W ⊓ complement i := inf_le_inf e le_rfl
  let hu : (cover (res e f) (res e g)).X₄ ≤ (cover f g).X₄ := sup_le_sup (basic_le e f) (basic_le e g)
  let ho' := (union_eq_complement i f g he).ge
  let hn' := (union_eq_complement i (res e f) (res e g) (locus_restrict i e f g he)).ge
  let m := (supportMap (cle i V) (cle i W) ht e).τ₃
  let mO := (supportMap (cle i W) hO ho' (show W ≤ W from le_rfl)).τ₃
  let mN := (supportMap (cle i V) hN hn' (show V ≤ V from le_rfl)).τ₃
  let u := (supportMap hN hO hu e).τ₃
  let lO := localClass p r f g ho
  let lN := localClass p r (res e f) (res e g) hn
  have hc : E.map m ≫ E.map mO = E.map mN ≫ E.map u := by
    refine (E.map_comp m mO).symm.trans ?_
    refine (congrArg E.map ?_).trans (E.map_comp mN u)
    exact (supportMap_comp (cle i V) (cle i W) hO ht ho' e le_rfl).trans
      (supportMap_comp (cle i V) hN hO hn' hu le_rfl e).symm
  change E.map m ≫ E.map mO ≫ lO = E.map mN ≫ lN
  calc
    _ = (E.map m ≫ E.map mO) ≫ lO := (Category.assoc _ _ _).symm
    _ = E.map mN ≫ E.map u ≫ lO := (congrArg (fun d ↦ d ≫ lO) hc).trans (Category.assoc _ _ _)
    _ = E.map mN ≫ lN := congrArg (fun d ↦ E.map mN ≫ d) (class_restrict e p r f g ho hn)

end CycleQ2FilteredGraphRestriction

namespace CycleQ2FilteredPrincipalScale

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicLogSupportClass (OrdinaryTwo ordinaryDerivative ordinaryRestrict logForm logForm_closed)
open CycleQ2FilteredLogSupport (shiftedSection shiftedSection_closed shiftedSection_restrict shiftedSection_add)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2PrincipalLogSupportClass (restrictionUnit restrictionUnit_val square)
open CycleQ2PrincipalLogRestriction (unit_restrict)
open CycleQ2DerivedDoubleSupport (supportQuotient ofClosedSection)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComparison (pullback_class eq_of_second_restriction)
open CycleQ2LocalPrincipalGysin (union_le)
open CycleQ2FilteredLogSupport (localClass)
open CycleQ2IntrinsicPrincipalScale (log_restrict)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2DoubleLogarithmicClass (twoLog pullback_twoLog twoLog_mul_left)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) [SmoothOfRelativeDimension r p]
  {Z : X.Opens} (f g : Γ(X,Z)) (e : Γ(X,Z)ˣ)

private abbrev A := AbSheaf (show TopCat from X)
private abbrev K : CochainComplex (A (X := X)) ℤ := CycleQ2FilteredLogSupport.complex p r
local instance : HasDerivedCategory.{1} (A (X := X)) := HasDerivedCategory.standard _
private abbrev E := DerivedCategory.singleFunctor (A (X := X)) 0

abbrev scaled := (e : Γ(X,Z)) * f
abbrev U := X.basicOpen f
abbrev U' := X.basicOpen (scaled f e)
abbrev V := X.basicOpen g

theorem scaledOpen_eq : U' f e = U f := by
  change X.basicOpen ((e : Γ(X,Z))*f) = X.basicOpen f
  rw [X.basicOpen_mul,X.basicOpen_of_isUnit e.isUnit,inf_eq_right.mpr (X.basicOpen_le f)]

abbrev refineLeft : U' f e ≤ U f := (scaledOpen_eq f e).le

private def restrictedUnit {W : X.Opens} (h : W ≤ Z) : Γ(X,W)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom e

private theorem unit_restrict_comp {W W' : X.Opens} (h : W' ≤ W) (hW : W ≤ Z) :
    letI : Algebra k Γ(X,W) := (sectionCoefficients p W).toAlgebra
    letI : Algebra k Γ(X,W') := (sectionCoefficients p W').toAlgebra
    Units.map (restrict p h).toRingHom (restrictedUnit e hW) = restrictedUnit e (h.trans hW) := by
  apply Units.ext
  simp only [restrictedUnit,Units.coe_map]
  change X.presheaf.map (homOfLE h).op
      ((X.presheaf.map (homOfLE hW).op) (e : Γ(X,Z))) = _
  rw [← CommRingCat.comp_apply,← Functor.map_comp]
  exact congrArg (fun a => X.presheaf.map a (e : Γ(X,Z))) (Subsingleton.elim _ _)

private theorem restrictionUnit_scaled {W : X.Opens} (h : W ≤ U' f e) :
    restrictionUnit (scaled f e) h =
      restrictedUnit e (h.trans (X.basicOpen_le (scaled f e))) *
        restrictionUnit f (h.trans (refineLeft f e)) := by
  apply Units.ext
  rw [restrictionUnit_val,Units.val_mul,restrictionUnit_val]
  let ρ := (X.presheaf.map (homOfLE (h.trans (X.basicOpen_le (scaled f e)))).op).hom
  change ρ ((e : Γ(X,Z)) * f) = ρ e * ρ f
  exact map_mul ρ _ _

private theorem unit_algRestrict {O W : X.Opens} (t : Γ(X,Z))
    (h : O ≤ X.basicOpen t) (j : W ≤ O) :
    letI : Algebra k Γ(X,O) := (sectionCoefficients p O).toAlgebra
    letI : Algebra k Γ(X,W) := (sectionCoefficients p W).toAlgebra
    Units.map (restrict p j).toRingHom (restrictionUnit t h) = restrictionUnit t (j.trans h) :=
  unit_restrict t h j

open CycleQ2FiniteExactAffineAtlas (HasFrame)

variable (hOld : IsAffineOpen (U f ⊓ V g) ∧ HasFrame p r (U f ⊓ V g))
  (hNew : IsAffineOpen (U' f e ⊓ V g) ∧ HasFrame p r (U' f e ⊓ V g))
  (hV : IsAffineOpen (V g) ∧ HasFrame p r (V g))

private abbrev Bo : FramedOpen p r := ⟨U f ⊓ V g,hOld⟩
private abbrev Bn : FramedOpen p r := ⟨U' f e ⊓ V g,hNew⟩
private abbrev Br : FramedOpen p r := ⟨V g,hV⟩
private abbrev oldLog := logForm p r (Bo p r f g hOld) (restrictionUnit f inf_le_left) (restrictionUnit g inf_le_right)
private abbrev newLog := logForm p r (Bn p r f g e hNew) (restrictionUnit (scaled f e) inf_le_left) (restrictionUnit g inf_le_right)
private abbrev correction := logForm p r (Br p r g hV) (restrictedUnit e (X.basicOpen_le g)) (restrictionUnit g le_rfl)
private abbrev leftIncl : U' f e ⊓ V g ≤ U f ⊓ V g := inf_le_inf (refineLeft f e) le_rfl

include hV in
private theorem difference :
    newLog p r f g e hNew =
      ordinaryRestrict p r (Bo p r f g hOld) (B' := Bn p r f g e hNew) (homOfLE (leftIncl f g e)) (oldLog p r f g hOld) +
      ordinaryRestrict p r (Br p r g hV) (B' := Bn p r f g e hNew) (homOfLE (show U' f e ⊓ V g ≤ V g from inf_le_right))
        (correction p r g e hV) := by
  rw [oldLog,correction,log_restrict,log_restrict,unit_algRestrict,unit_algRestrict,unit_algRestrict,unit_restrict_comp]
  rw [newLog,restrictionUnit_scaled]
  let W := U' f e ⊓ V g
  let : Algebra k Γ(X,W) := (sectionCoefficients p W).toAlgebra
  have h := twoLog_mul_left (K := k) (restrictedUnit e ((show W ≤ V g from inf_le_right).trans (X.basicOpen_le g)))
    (restrictionUnit f (show W ≤ U f from inf_le_left.trans (refineLeft f e)))
    (restrictionUnit g (show W ≤ V g from inf_le_right))
  change _ = _ at h
  exact h.trans (add_comm _ _)

include hV in
/-- The degree-four supported class is invariant under unit scaling. -/
theorem scale_invariant :
    (E (X := X)).map (supportMap (union_le (scaled f e) g) (union_le f g)
      (sup_le_sup (refineLeft f e) le_rfl) le_rfl).τ₃ ≫ localClass p r f g hOld =
      localClass p r (scaled f e) g hNew := by
  let w := shiftedSection p r (Br p r g hV) (correction p r g e hV)
  let m := shiftedSection p r (Bo p r f g hOld) (oldLog p r f g hOld)
  let n := shiftedSection p r (Bn p r f g e hNew) (newLog p r f g e hNew)
  have hw := shiftedSection_closed p r (Br p r g hV) (correction p r g e hV)
    (logForm_closed p r (Br p r g hV) (restrictedUnit e (X.basicOpen_le g)) (restrictionUnit g le_rfl))
  have hm := shiftedSection_closed p r (Bo p r f g hOld) (oldLog p r f g hOld)
    (logForm_closed p r (Bo p r f g hOld) (restrictionUnit f inf_le_left) (restrictionUnit g inf_le_right))
  have hn := shiftedSection_closed p r (Bn p r f g e hNew) (newLog p r f g e hNew)
    (logForm_closed p r (Bn p r f g e hNew) (restrictionUnit (scaled f e) inf_le_left) (restrictionUnit g inf_le_right))
  have he := pullback_class (K := K p r) 2 (refineLeft f e) (show V g ≤ V g from le_rfl)
    (union_le (scaled f e) g) (union_le f g) le_rfl m hm
  refine he.trans (Eq.symm ?_)
  apply eq_of_second_restriction (K := K p r) 2 (Opens.mayerVietorisSquare (U' f e) (V g))
    (union_le (scaled f e) g) _ n _ hn w hw
  have h₁ := shiftedSection_restrict p r (Bo p r f g hOld) (B' := Bn p r f g e hNew)
    (homOfLE (leftIncl f g e)) (oldLog p r f g hOld)
  have h₂ := shiftedSection_restrict p r (Br p r g hV) (B' := Bn p r f g e hNew)
    (homOfLE (show U' f e ⊓ V g ≤ V g from inf_le_right)) (correction p r g e hV)
  refine (congrArg (shiftedSection p r (Bn p r f g e hNew)) (difference p r f g e hOld hNew hV)).trans ?_
  exact (shiftedSection_add p r (Bn p r f g e hNew) _ _).trans (congrArg₂ (· + ·) h₁.symm h₂.symm)

end CycleQ2FilteredPrincipalScale

namespace CycleQ2FilteredPrincipalSwap

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FiniteExactAffineAtlas (HasFrame)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)
open CycleQ2IntrinsicLogSupportClass (OrdinaryTwo ordinaryDerivative ordinaryRestrict logForm logForm_closed)
open CycleQ2FilteredLogSupport (shiftedSection shiftedSection_closed shiftedSection_restrict shiftedSection_add)
open CycleQ2PrincipalLogSupportClass (restrictionUnit)
open CycleQ2LocalPrincipalGysin (cover union_le)
open CycleQ2FilteredLogSupport (localClass)
open CycleQ2IntrinsicPrincipalScale (log_restrict)
open CycleQ2PrincipalLogRestriction (unit_restrict)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2DerivedSupportSwap (overlapLE unionLE)
open CycleQ2RelativeSupportSwap (swap_class)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ)
  [SmoothOfRelativeDimension r p] {W : X.Opens} (f g : Γ(X,W))

private abbrev A := AbSheaf (show TopCat from X)
private abbrev K : CochainComplex (A (X := X)) ℤ := CycleQ2FilteredLogSupport.complex p r
local instance : HasDerivedCategory.{1} (A (X := X)) := HasDerivedCategory.standard _
private abbrev E := DerivedCategory.singleFunctor (A (X := X)) 0

private theorem shifted_neg (B : FramedOpen p r) (ω : OrdinaryTwo p r B) :
    shiftedSection p r B (-ω) = -shiftedSection p r B ω := by
  have h₀ : shiftedSection p r B 0 = 0 := by
    have h := shiftedSection_add p r B 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have h := shiftedSection_add p r B (-ω) ω
  rw [neg_add_cancel,h₀] at h
  exact eq_neg_of_add_eq_zero_left h.symm

variable (hOld : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁)
  (hNew : IsAffineOpen (cover g f).X₁ ∧ HasFrame p r (cover g f).X₁)

private abbrev Bo : FramedOpen p r := ⟨(cover f g).X₁,hOld⟩
private abbrev Bn : FramedOpen p r := ⟨(cover g f).X₁,hNew⟩
private abbrev old := logForm p r (Bo p r f g hOld) (restrictionUnit f inf_le_left) (restrictionUnit g inf_le_right)
private abbrev new := logForm p r (Bn p r f g hNew) (restrictionUnit g inf_le_left) (restrictionUnit f inf_le_right)

private theorem unit_algRestrict {T O : X.Opens} (t : Γ(X,W)) (h : O ≤ X.basicOpen t) (j : T ≤ O) :
    letI : Algebra k Γ(X,O) := (sectionCoefficients p O).toAlgebra
    letI : Algebra k Γ(X,T) := (sectionCoefficients p T).toAlgebra
    Units.map (restrict p j).toRingHom (restrictionUnit t h) = restrictionUnit t (j.trans h) :=
  unit_restrict t h j

private theorem reverse_log :
    new p r f g hNew = -ordinaryRestrict p r (Bo p r f g hOld)
      (B' := Bn p r f g hNew) (homOfLE (overlapLE (X.basicOpen f) (X.basicOpen g))) (old p r f g hOld) := by
  erw [old,log_restrict,unit_algRestrict,unit_algRestrict]
  let : Algebra k Γ(X,X.basicOpen g ⊓ X.basicOpen f) :=
    (sectionCoefficients p (X.basicOpen g ⊓ X.basicOpen f)).toAlgebra
  exact CycleQ2DoubleLogarithmicClass.twoLog_swap (K := k)
    (restrictionUnit f (show X.basicOpen g ⊓ X.basicOpen f ≤ X.basicOpen f from inf_le_right))
    (restrictionUnit g (show X.basicOpen g ⊓ X.basicOpen f ≤ X.basicOpen g from inf_le_left))

/-- The support quotient maps are the ordinary ones on the equal unions. -/
theorem swap_invariant :
    (E (X := X)).map (supportMap (union_le g f) (union_le f g)
      (unionLE (X.basicOpen f) (X.basicOpen g)) le_rfl).τ₃ ≫ localClass p r f g hOld =
      localClass p r g f hNew := by
  have hO := shiftedSection_closed p r (Bo p r f g hOld) (old p r f g hOld)
    (logForm_closed p r (Bo p r f g hOld) _ _)
  have hN := shiftedSection_closed p r (Bn p r f g hNew) (new p r f g hNew)
    (logForm_closed p r (Bn p r f g hNew) _ _)
  refine swap_class (K := K p r) (X.basicOpen f) (X.basicOpen g) 2 (union_le f g) (union_le g f)
    (shiftedSection p r (Bo p r f g hOld) (old p r f g hOld)) hO
    (shiftedSection p r (Bn p r f g hNew) (new p r f g hNew)) hN ?_
  let j : Bn p r f g hNew ⟶ Bo p r f g hOld :=
    homOfLE (overlapLE (X.basicOpen f) (X.basicOpen g))
  have h := shiftedSection_restrict p r (Bo p r f g hOld) (B' := Bn p r f g hNew) j (old p r f g hOld)
  exact (congrArg (shiftedSection p r (Bn p r f g hNew)) (reverse_log p r f g hOld hNew)).trans
    ((shifted_neg p r (Bn p r f g hNew) _).trans (congrArg Neg.neg h.symm))

end CycleQ2FilteredPrincipalSwap

namespace CycleQ2FilteredGraphGeneratorChanges

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2ClosedGraphSupport (complement union_eq_complement)
open CycleQ2FilteredGraphSupport (classOf)
open CycleQ2LocalPrincipalGysin (cover locus union_le)
open CycleQ2FilteredLogSupport (localClass)
open CycleQ2PrincipalLogSupportClass (support_eq_zeroLocus)
open CycleQ2FiniteExactAffineAtlas (HasFrame)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComposition (supportMap_comp)
open CycleQ2FilteredPrincipalScale (scaled scaledOpen_eq)

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {W : X.Opens} {k : Type} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k))
  (r : ℕ) [SmoothOfRelativeDimension r p]

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _
private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0

theorem locus_eq_of_union_eq (f g f' g' : Γ(X,W)) (hu : (cover f g).X₄ = (cover f' g').X₄) :
    locus f g = locus f' g' := by
  unfold locus
  rw [← support_eq_zeroLocus f g,← support_eq_zeroLocus f' g']
  exact congrArg (fun U : X.Opens ↦ (W : Set X) ∩ (U : Set X)ᶜ) hu

theorem classOf_eq (f g f' g' : Γ(X,W))
    (he : locus f g = (W : Set X) ∩ Set.range i)
    (he' : locus f' g' = (W : Set X) ∩ Set.range i)
    (ho : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁)
    (hn : IsAffineOpen (cover f' g').X₁ ∧ HasFrame p r (cover f' g').X₁)
    (u : (cover f' g').X₄ ≤ (cover f g).X₄)
    (ht : E.map (supportMap (union_le f' g') (union_le f g) u le_rfl).τ₃ ≫ localClass p r f g ho =
      localClass p r f' g' hn) :
    classOf i f g p r he ho = classOf i f' g' p r he' hn := by
  let leW : W ⊓ complement i ≤ W := inf_le_left
  let e := (union_eq_complement i f g he).ge
  let e' := (union_eq_complement i f' g' he').ge
  let f₁ := (supportMap leW (union_le f' g') e' (show W ≤ W from le_rfl)).τ₃
  let f₂ := (supportMap (union_le f' g') (union_le f g) u (show W ≤ W from le_rfl)).τ₃
  let f₃ := (supportMap leW (union_le f g) e (show W ≤ W from le_rfl)).τ₃
  have hc : E.map f₃ = E.map f₁ ≫ E.map f₂ :=
    (congrArg E.map (supportMap_comp leW (union_le f' g') (union_le f g) e' u le_rfl le_rfl)).symm.trans
      (E.map_comp f₁ f₂)
  let L := localClass p r f g ho
  change E.map f₃ ≫ L = E.map f₁ ≫ localClass p r f' g' hn
  calc
    _ = (E.map f₁ ≫ E.map f₂) ≫ L := congrArg (fun u ↦ u ≫ L) hc
    _ = E.map f₁ ≫ E.map f₂ ≫ L := Category.assoc _ _ _
    _ = _ := congrArg (fun u ↦ E.map f₁ ≫ u) ht

theorem swap_locus (f g : Γ(X,W)) : locus g f = locus f g :=
  locus_eq_of_union_eq g f f g (sup_comm _ _)

theorem classOf_swap (f g : Γ(X,W))
    (he : locus f g = (W : Set X) ∩ Set.range i)
    (ho : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁)
    (hn : IsAffineOpen (cover g f).X₁ ∧ HasFrame p r (cover g f).X₁) :
    classOf i f g p r he ho = classOf i g f p r ((swap_locus f g).trans he) hn :=
  classOf_eq i p r f g g f he _ ho hn _
    (CycleQ2FilteredPrincipalSwap.swap_invariant p r f g ho hn)

theorem scale_locus (f g : Γ(X,W)) (e : Γ(X,W)ˣ) : locus (scaled f e) g = locus f g :=
  locus_eq_of_union_eq (scaled f e) g f g
    (congrArg (fun U ↦ U ⊔ X.basicOpen g) (scaledOpen_eq f e))

theorem classOf_scale (f g : Γ(X,W)) (e : Γ(X,W)ˣ)
    (he : locus f g = (W : Set X) ∩ Set.range i)
    (ho : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁)
    (hn : IsAffineOpen (cover (scaled f e) g).X₁ ∧ HasFrame p r (cover (scaled f e) g).X₁)
    (hR : IsAffineOpen (X.basicOpen g) ∧ HasFrame p r (X.basicOpen g)) :
    classOf i f g p r he ho = classOf i (scaled f e) g p r ((scale_locus f g e).trans he) hn :=
  classOf_eq i p r f g (scaled f e) g he _ ho hn _
    (CycleQ2FilteredPrincipalScale.scale_invariant p r f g e ho hn hR)

end CycleQ2FilteredGraphGeneratorChanges

namespace CycleQ2FilteredPrincipalShear

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2RelativeNativeShearCorrection
open CycleQ2IntrinsicLogSupportClass (logForm_closed)
open CycleQ2FilteredLogSupport (shiftedSection shiftedSection_restrict shiftedSection_closed shiftedSection_add)
open CycleQ2PrincipalLogSupportClass (square restrictionUnit shear_refined_cover shear_refined_cover_new)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComparison (pullback_class eq_of_second_restriction)
open CycleQ2LocalPrincipalGysin (union_le)
open CycleQ2FilteredLogSupport (localClass)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (r : ℕ)
  [SmoothOfRelativeDimension r p] {W : X.Opens} (f g a : Γ(X,W))
  (hOld : allowed p r (oldOverlap f g)) (hNew : allowed p r (newOverlap f g a))
  (hRight : allowed p r (commonRight f g a)) (hOverlap : allowed p r (commonOverlap f g a))

private abbrev A := AbSheaf (show TopCat from X)
private abbrev K : CochainComplex (A (X := X)) ℤ := CycleQ2FilteredLogSupport.complex p r
local instance : HasDerivedCategory.{1} (A (X := X)) := HasDerivedCategory.standard _

private abbrev E := DerivedCategory.singleFunctor (A (X := X)) 0
private abbrev S := Opens.mayerVietorisSquare (left f) (commonRight f g a)

private abbrev newSection := shiftedSection p r (newFrame p r f g a hNew) (newLog p r f g a hNew)
private abbrev oldSection := shiftedSection p r (oldFrame p r f g hOld) (oldLog p r f g hOld)

private theorem newClosed :
    (((K p r)⟦(2:ℤ)⟧).d 0 1).hom.app (op (newOverlap f g a)) (newSection p r f g a hNew) = 0 :=
  shiftedSection_closed p r (newFrame p r f g a hNew) _ (logForm_closed p r (newFrame p r f g a hNew) _ _)

private theorem oldClosed :
    (((K p r)⟦(2:ℤ)⟧).d 0 1).hom.app (op (oldOverlap f g)) (oldSection p r f g hOld) = 0 :=
  shiftedSection_closed p r (oldFrame p r f g hOld) _ (logForm_closed p r (oldFrame p r f g hOld) _ _)

private abbrev P := (((K p r)⟦(2:ℤ)⟧).X 0).obj

private abbrev common_le : (S f g a).X₄ ≤ W :=
  sup_le (X.basicOpen_le f) (inf_le_left.trans (X.basicOpen_le g))

include hRight hOverlap in
/-- Equality of the two genuine derived classes on the common cover.
The common cover has the same union as each original cover by
`shear_refined_cover` and `shear_refined_cover_new`. -/
theorem shear_invariant :
    (E (X := X)).map (supportMap (common_le f g a) (union_le f (changed f g a))
        (sup_le_sup le_rfl inf_le_right) le_rfl).τ₃ ≫
      localClass p r f (changed f g a) hNew =
    (E (X := X)).map (supportMap (common_le f g a) (union_le f g)
        (sup_le_sup le_rfl inf_le_left) le_rfl).τ₃ ≫
      localClass p r f g hOld := by
  let U := left f
  let V := right g
  let V' := newRight f g a
  let R := commonRight f g a
  let hU : U ≤ U := le_rfl
  let hV : R ≤ V := inf_le_left
  let hV' : R ≤ V' := inf_le_right
  let n := newSection p r f g a hNew
  let m := oldSection p r f g hOld
  have hn := newClosed p r f g a hNew
  have hm := oldClosed p r f g hOld
  have eNew := pullback_class (K := K p r) 2 hU hV' (common_le f g a)
    (union_le f (changed f g a)) le_rfl n hn
  have eOld := pullback_class (K := K p r) 2 hU hV (common_le f g a)
    (union_le f g) le_rfl m hm
  refine eNew.trans (Eq.trans ?_ eOld.symm)
  obtain ⟨η,hη,hcorr⟩ := exists_correction p r f g a hOld hNew hRight hOverlap
  let w := shiftedSection p r (rightFrame p r f g a hRight) η
  have hw := shiftedSection_closed p r (rightFrame p r f g a hRight) η hη
  apply eq_of_second_restriction (K := K p r) 2 (S f g a) (common_le f g a)
    _ _ _ _ w hw
  change (P p r).map (homOfLE (left_new f g a)).op n =
    (P p r).map (homOfLE (left_old f g a)).op m +
      (P p r).map (homOfLE (show commonOverlap f g a ≤ R from inf_le_right)).op w
  dsimp only [n,m,w,P,newSection,oldSection]
  rw [shiftedSection_restrict p r (newFrame p r f g a hNew)
        (B' := overlapFrame p r f g a hOverlap) (homOfLE (left_new f g a)),
      shiftedSection_restrict p r (oldFrame p r f g hOld)
        (B' := overlapFrame p r f g a hOverlap) (homOfLE (left_old f g a)),
      shiftedSection_restrict p r (rightFrame p r f g a hRight)
        (B' := overlapFrame p r f g a hOverlap)
          (homOfLE (show commonOverlap f g a ≤ commonRight f g a from inf_le_right)),
      ← shiftedSection_add]
  apply congrArg (shiftedSection p r (overlapFrame p r f g a hOverlap))
  rw [hcorr]
  abel

end CycleQ2FilteredPrincipalShear

namespace CycleQ2FilteredGraphShear

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2ClosedGraphSupport (complement union_eq_complement)
open CycleQ2FilteredGraphSupport (classOf)
open CycleQ2LocalPrincipalGysin (cover locus union_le)
open CycleQ2FilteredLogSupport (localClass)
open CycleQ2PrincipalLogSupportClass (support_eq_zeroLocus shear_refined_cover shear_refined_cover_new)
open CycleQ2RelativeNativeShearCorrection (allowed oldOverlap newOverlap commonRight commonOverlap)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComposition (supportMap_comp)

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {W : X.Opens} (f g a : Γ(X,W))
  (he : locus f g = (W : Set X) ∩ Set.range i)

include he in

theorem shear_locus : locus f (g + a*f) = (W : Set X) ∩ Set.range i := by
  have h := (shear_refined_cover_new f g a).symm.trans (shear_refined_cover f g a)
  unfold locus at *
  rw [← support_eq_zeroLocus f (g+a*f), h, support_eq_zeroLocus]
  exact he

variable {k : Type} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k))
  (r : ℕ) [SmoothOfRelativeDimension r p]

theorem classOf_shear
    (hOld : allowed p r (oldOverlap f g))
    (hNew : allowed p r (newOverlap f g a))
    (hRight : allowed p r (commonRight f g a))
    (hOverlap : allowed p r (commonOverlap f g a)) :
    classOf i f (g + a*f) p r (shear_locus i f g a he) hNew = classOf i f g p r he hOld := by
  letI : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _
  let T := X.basicOpen f ⊔ commonRight f g a
  let hT : T ≤ W := sup_le (X.basicOpen_le f) (inf_le_left.trans (X.basicOpen_le g))
  let hZ : W ⊓ complement i ≤ W := inf_le_left
  have ht : W ⊓ complement i ≤ T :=
    ((shear_refined_cover f g a).trans (union_eq_complement i f g he)).ge
  let m := (supportMap hZ hT ht (show W ≤ W from le_rfl)).τ₃
  let E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0
  let v := CycleQ2RelativeNativeShearCorrection.changed f g a
  let hO := union_le f g
  let hN := union_le f v
  let toOld : T ≤ (cover f g).X₄ := sup_le_sup le_rfl inf_le_left
  let toNew : T ≤ (cover f v).X₄ := sup_le_sup le_rfl inf_le_right
  let mO := (supportMap hT hO toOld (show W ≤ W from le_rfl)).τ₃
  let mN := (supportMap hT hN toNew (show W ≤ W from le_rfl)).τ₃
  let lO := localClass p r f g hOld
  let lN := localClass p r f v hNew
  have hn : E.map mN ≫ lN = E.map mO ≫ lO :=
    CycleQ2FilteredPrincipalShear.shear_invariant p r f g a hOld hNew hRight hOverlap
  have hcO : E.map m ≫ E.map mO =
      E.map (supportMap hZ hO (ht.trans toOld) (show W ≤ W from le_rfl)).τ₃ :=
    (E.map_comp m mO).symm.trans (congrArg E.map (supportMap_comp hZ hT hO ht toOld le_rfl le_rfl))
  have hcN : E.map m ≫ E.map mN =
      E.map (supportMap hZ hN (ht.trans toNew) (show W ≤ W from le_rfl)).τ₃ :=
    (E.map_comp m mN).symm.trans (congrArg E.map (supportMap_comp hZ hT hN ht toNew le_rfl le_rfl))
  have hLeft := (Category.assoc (E.map m) (E.map mN) lN).symm.trans (congrArg (fun u ↦ u ≫ lN) hcN)
  have hRight' := (Category.assoc (E.map m) (E.map mO) lO).symm.trans (congrArg (fun u ↦ u ≫ lO) hcO)
  exact hLeft.symm.trans ((congrArg (fun u ↦ E.map m ≫ u) hn).trans hRight')

end CycleQ2FilteredGraphShear

namespace CycleQ2FilteredGraphUnitPivot

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2ClosedGraphSupport (support)
open CycleQ2FilteredGraphSupport (classOf)
open CycleQ2FiniteExactAffineAtlas (HasFrame hasFrame_of_affine_le)
open CycleQ2LocalPrincipalGysin (cover locus)
open CycleQ2FilteredGraphGeneratorChanges (classOf_swap classOf_scale swap_locus scale_locus)
open CycleQ2FilteredGraphShear (classOf_shear)
open CycleQ2IntrinsicDeRhamSheaves (relativeDeRhamInt)

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {k : Type} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k))
  (r : ℕ) [SmoothOfRelativeDimension r p] (W : X.affineOpens) (hW : HasFrame p r W.1)

include hW in
private theorem principalFrame (f : Γ(X,W.1)) : IsAffineOpen (X.basicOpen f) ∧ HasFrame p r (X.basicOpen f) :=
  ⟨W.2.basicOpen f,hasFrame_of_affine_le p r (X.basicOpen_le f) W.2 (W.2.basicOpen f) hW⟩

include hW in
private theorem pairFrame (f g : Γ(X,W.1)) : IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁ := by
  change IsAffineOpen (X.basicOpen f ⊓ X.basicOpen g) ∧ HasFrame p r (X.basicOpen f ⊓ X.basicOpen g)
  rw [← X.basicOpen_mul]
  exact principalFrame p r W hW (f*g)

include hW in
private theorem threeFrame (f g h : Γ(X,W.1)) :
    IsAffineOpen (X.basicOpen f ⊓ (X.basicOpen g ⊓ X.basicOpen h)) ∧
    HasFrame p r (X.basicOpen f ⊓ (X.basicOpen g ⊓ X.basicOpen h)) := by
  rw [← X.basicOpen_mul,← X.basicOpen_mul]
  exact principalFrame p r W hW (f*(g*h))

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _

private abbrev represents (f g : Γ(X,W.1)) := locus f g = (W.1 : Set X) ∩ Set.range i

private def value (f g : Γ(X,W.1)) :
    (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (support i W.1) ⟶
      (DerivedCategory.Q.obj (CycleQ2FilteredLogSupport.complex p r))⟦(4:ℤ)⟧ := by
  classical
  exact if h : represents i W f g then classOf i f g p r h (pairFrame p r W hW f g) else 0

private theorem value_swap (f g : Γ(X,W.1)) :
    value i p r W hW g f = value i p r W hW f g := by
  by_cases h : represents i W f g
  · have h' : represents i W g f := (swap_locus f g).trans h
    simp only [value,dif_pos h,dif_pos h']
    exact (classOf_swap i p r f g h (pairFrame p r W hW f g) (pairFrame p r W hW g f)).symm
  · have h' : ¬ represents i W g f := fun hs ↦ h ((swap_locus f g).symm.trans hs)
    simp only [value,dif_neg h,dif_neg h']

private theorem value_scale (f g : Γ(X,W.1)) (u : Γ(X,W.1)ˣ) :
    value i p r W hW ((u : Γ(X,W.1))*f) g = value i p r W hW f g := by
  by_cases h : represents i W f g
  · have h' : represents i W ((u : Γ(X,W.1))*f) g := (scale_locus f g u).trans h
    simp only [value,dif_pos h,dif_pos h']
    exact (classOf_scale i p r f g u h (pairFrame p r W hW f g) (pairFrame p r W hW _ g)
      (principalFrame p r W hW g)).symm
  · have h' : ¬ represents i W ((u : Γ(X,W.1))*f) g := fun hs ↦ h ((scale_locus f g u).symm.trans hs)
    simp only [value,dif_neg h,dif_neg h']

private theorem value_shear (f g t : Γ(X,W.1)) :
    value i p r W hW f (g+t*f) = value i p r W hW f g := by
  have hl : locus f (g+t*f) = locus f g := by
    apply CycleQ2FilteredGraphGeneratorChanges.locus_eq_of_union_eq
    exact (CycleQ2PrincipalLogSupportClass.shear_refined_cover_new f g t).symm.trans
      (CycleQ2PrincipalLogSupportClass.shear_refined_cover f g t)
  by_cases h : represents i W f g
  · have h' : represents i W f (g+t*f) := hl.trans h
    simp only [value,dif_pos h,dif_pos h']
    exact classOf_shear i f g t h p r (pairFrame p r W hW f g) (pairFrame p r W hW f _)
      (pairFrame p r W hW g (g+t*f)) (threeFrame p r W hW f g (g+t*f))
  · have h' : ¬ represents i W f (g+t*f) := fun hs ↦ h (hl.symm.trans hs)
    simp only [value,dif_neg h,dif_neg h']

theorem classOf_change (f g a b c d : Γ(X,W.1)) (hd : IsUnit (a*d-b*c))
    (hp : IsUnit a ∨ IsUnit c) (he : represents i W f g)
    (he' : represents i W (a*f+b*g) (c*f+d*g)) :
    classOf i (a*f+b*g) (c*f+d*g) p r he' (pairFrame p r W hW _ _) =
      classOf i f g p r he (pairFrame p r W hW f g) := by
  have h := CycleQ2LocalPairChange.invariant_of_pivot (value i p r W hW)
    (value_scale i p r W hW) (value_shear i p r W hW) (value_swap i p r W hW) f g a b c d hd hp
  simpa only [value,dif_pos he,dif_pos he'] using h

end CycleQ2FilteredGraphUnitPivot

namespace CycleQ2FilteredGraphPivotRestriction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2FilteredGraphSupport (classOf)
open CycleQ2FiniteExactAffineAtlas (HasFrame hasFrame_of_affine_le)
open CycleQ2LocalPrincipalGysin (cover locus)
open CycleQ2FilteredPrincipalRestriction (res)
open CycleQ2FilteredGraphRestriction (locus_restrict classOf_restrict)
open CycleQ2RelativeSupportRefinement (supportMap)

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {k : Type} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k))
  (r : ℕ) [SmoothOfRelativeDimension r p] (W : X.affineOpens) (hW : HasFrame p r W.1)

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) := HasDerivedCategory.standard _
private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0
private abbrev cle (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens) : U ⊓ complement i ≤ U := inf_le_left

private theorem frame_of_pair (U : X.affineOpens) (h : HasFrame p r U.1) (f g : Γ(X,U.1)) :
    IsAffineOpen (cover f g).X₁ ∧ HasFrame p r (cover f g).X₁ := by
  change IsAffineOpen (X.basicOpen f ⊓ X.basicOpen g) ∧ HasFrame p r (X.basicOpen f ⊓ X.basicOpen g)
  rw [← X.basicOpen_mul]
  have ha := U.2.basicOpen (f*g)
  exact ⟨ha,hasFrame_of_affine_le p r (X.basicOpen_le _) U.2 ha h⟩

include hW in
theorem exists_comparison (x : X) (f g a b c d : Γ(X,W.1)) (hd : x ∈ X.basicOpen (a*d-b*c))
    (ho : locus f g = (W.1 : Set X) ∩ Set.range i)
    (hn : locus (a*f+b*g) (c*f+d*g) = (W.1 : Set X) ∩ Set.range i) :
    ∃ (V : X.affineOpens) (h : V.1 ≤ W.1), x ∈ V.1 ∧
      let m := E.map (supportMap (cle i V.1) (cle i W.1) (inf_le_inf h le_rfl) h).τ₃
      m ≫ classOf i f g p r ho (frame_of_pair p r W hW f g) =
        m ≫ classOf i (a*f+b*g) (c*f+d*g) p r hn (frame_of_pair p r W hW _ _) := by
  obtain ⟨V,h,hx,hu,hp⟩ := CycleQ2LocalPairPivotChart.exists_pivot_chart W x a b c d hd
  let ρ := (X.presheaf.map (homOfLE h).op).hom
  let f' := a*f+b*g
  let g' := c*f+d*g
  let q := ρ a * ρ f + ρ b * ρ g
  let t := ρ c * ρ f + ρ d * ρ g
  have hr : ρ f' = q := by simp only [f',q,map_add,map_mul]
  have hs : ρ g' = t := by simp only [g',t,map_add,map_mul]
  have hV := hasFrame_of_affine_le p r h W.2 V.2 hW
  have ho' : locus (ρ f) (ρ g) = (V.1 : Set X) ∩ Set.range i := locus_restrict i h f g ho
  have hn' : locus (ρ f') (ρ g') = (V.1 : Set X) ∩ Set.range i := locus_restrict i h f' g' hn
  have hqt : locus q t = (V.1 : Set X) ∩ Set.range i := by
    rw [← hr,← hs]
    exact hn'
  have hd' : IsUnit (ρ a * ρ d - ρ b * ρ c) := by
    change IsUnit (ρ (a*d-b*c)) at hu
    simpa only [map_sub,map_mul] using hu
  have hchange : classOf i q t p r hqt (frame_of_pair p r V hV q t) =
      classOf i (ρ f) (ρ g) p r ho' (frame_of_pair p r V hV _ _) :=
    CycleQ2FilteredGraphUnitPivot.classOf_change i p r V hV (ρ f) (ρ g) (ρ a) (ρ b) (ρ c) (ρ d) hd' hp ho' hqt
  have hcongr (u v s' t' : Γ(X,V.1)) (hu' : u = s') (hv' : v = t')
      (e : locus u v = (V.1 : Set X) ∩ Set.range i) (e' : locus s' t' = (V.1 : Set X) ∩ Set.range i) :
      classOf i u v p r e (frame_of_pair p r V hV u v) =
      classOf i s' t' p r e' (frame_of_pair p r V hV s' t') := by
    subst s'; subst t'; rfl
  refine ⟨V,h,hx,?_⟩
  have left := classOf_restrict i h f g ho p r (frame_of_pair p r W hW f g) (frame_of_pair p r V hV _ _)
  have right := classOf_restrict i h f' g' hn p r (frame_of_pair p r W hW f' g') (frame_of_pair p r V hV _ _)
  exact left.trans (hchange.symm.trans ((hcongr q t (ρ f') (ρ g') hr.symm hs.symm hqt hn').trans right.symm))

end CycleQ2FilteredGraphPivotRestriction

end

#print axioms CycleQ2FilteredGraphRestriction.classOf_restrict
#print axioms CycleQ2FilteredGraphGeneratorChanges.classOf_scale
#print axioms CycleQ2FilteredGraphGeneratorChanges.classOf_swap
#print axioms CycleQ2FilteredGraphShear.classOf_shear
#print axioms CycleQ2FilteredGraphPivotRestriction.exists_comparison
