import Proposal.IncidenceMonicWedge
import Proposal.IncidenceCupBaseChange

/-!
# The pulled hyperplane cup of a closed split fiber

The scalar in the product time-wedge comparison is the number of factors
of the fiber algebra. The two incidence atlases may be chosen separately,
provided their two-form rows represent the same class after pullback.
No comparison of the supported primitives is needed.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported (Atlas rowProduct rowProduct_closed pullThree timeWedge
  timeWedge_closed)
open CycleQ2IncidenceSupported.Hyperplane (ofLinear charts cupCocycle PrincipalFiber
  linearEdge linearEdge_closed pull_hyperplane_class)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow)
open CycleQ2IncidencePointTrace (GoodFiber closed_fiber_degree)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2AffineResidueEvaluation (specBase)
open scoped KaehlerDifferential

open CycleQ2IncidencePointSupport (Charts Cocycle PairRefinement)

/-- The signed class identity on a refinement of the product cover. -/
def ProductDegree {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} (A : KProdData sX sY sP)
    (B : FinAffineCover X) (C : FinAffineCover Y) {R : FinAffineCover P}
    (μ : Refinement (A.cover B C) R)
    (ω : deRhamSec sX ⊤ 1) (w : cechObj sY C.open_ 3 3) (hw : cechDiff sY C.open_ 3 3 w = 0)
    (x : H_cech sP R 4 3) (m : ℕ) : Prop :=
  (3 : ℕ) • (-x) = m • μ.mapH 4 3
    ((cechFormComplex sP (A.cover B C) 4).mkH 3 (timeWedge A B C ω w)
      (timeWedge_closed A B C ω w hw))

private theorem degree_on_product {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} (A : KProdData sX sY sP)
    (B : FinAffineCover X) (C : FinAffineCover Y) {J : FinAffineCover P}
    {R : Charts P} (ρ : Refinement (A.cover B C) J) (ν : Refinement J R.U)
    (ω : deRhamSec sX ⊤ 1) (w : cechObj sY C.open_ 3 3) (hw : cechDiff sY C.open_ 3 3 w = 0)
    (v : cechObj sP J.open_ 4 3) (e : ρ.cochainMap 4 3 (timeWedge A B C ω w) = v)
    (z : Cocycle sP R 4) {x : H_cech sP R.U 4 3} (hc : x = z.ambientClass) (m : ℕ)
    (h : ∀ hv : cechDiff sP J.open_ 4 3 v = 0,
      PairRefinement.degreeComparison z ν m ((cechFormComplex sP J 4).mkH 3 v hv)) :
    ProductDegree A B C (ν.comp ρ) ω w hw x m := by
  subst x
  exact degree_from_wedge A B C ρ ν ω w hw v e z.ambientClass m h

variable {k E : Type} [Field k] [CharZero k] [Field E] [CharZero E] [Algebra k E]
  (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (grad : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)] [(threefold φ).IsSeparated]
  [IsLocallyNoetherian (threefold φ)]

local notation "s" => toBase φ
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "T" => V φ hm

variable {X Y Z S : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  {sS : S ⟶ Spec (CommRingCat.of k)} {U : FinAffineCover X}
  {B : FinAffineCover (threefold φ)} {ψ : CoeffRing →+* k}
  {f : threefold φ ⟶ X} (hf : f ≫ sX = toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)))
  (a : Fin B.m → Fin U.m) (ha : ∀ i, B.open_ i ≤ f ⁻¹ᵁ U.open_ (a i))
  (q : X ⟶ threefold ψ) (p : threefold φ ⟶ threefold ψ)
  (ω : deRhamSec sX ⊤ 1) (τ : E)
  (A : Fin U.m → Fin 4 → k) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen ψ (A i))
  (hB : ∀ i, B.open_ i ≤ p ⁻¹ᵁ linearOpen ψ (A (a i)))
  (F : Atlas (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (ν : Refinement F.V B) (b : Fin 4 → k)
  (g : Y ⟶ threefold φ) (l : Z ⟶ Y) [IsClosedImmersion g] [IsClosedImmersion l]
  {ι : Type} [Fintype ι] [Nonempty ι]
  (D : KProdData (specBase k E) sS (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (N : FinAffineCover S)

local notation "O" => FinAffineCover.ofAffine (Spec (CommRingCat.of E))
local notation "W" => KProdData.cover D (O) N
local notation "dτ" => timeForm k (s) τ ⊤
local notation "H" => ofLinear p (dτ) B (A ∘ a) hB b
local notation "C" => charts (H) F ν
local notation "z" => cupCocycle (H) F ν
local notation "y" => linearEdge q ω U A hA

/-- The degree identity needed for descent is computed directly on
the pullback of the original cup. -/
theorem pulled_fiber_degree
    (hq : f ≫ q = p)
    (hω : deRhamMap (secPullback hf (le_preimage_top f ⊤)) 1 ω = (dτ))
    (hτ : ∀ η : Ω[E⁄k], ∃ c : E, c • KaehlerDifferential.D k E τ = η)
    (hg : g.ker = F.I) (hl : PrincipalFiber (r) p (A ∘ a) hB b g l)
    (ho : GoodFiber φ (l ≫ g)) (e : Sec ((l ≫ g) ≫ (s)) ⊤ ≃ₐ[E] (ι → E))
    (σ : Refinement (W) (T)) (ρ : Refinement (T) (C).U)
    (x : cechObj sX U.open_ 2 2) (hx : cechDiff sX U.open_ 2 2 x = 0)
    (hd : ∃ d, pullRow hf B U a ha 2 2 x - F.refinedTwo ν = cechDiff (r) B.open_ 2 1 d)
    (u : deRhamSec (specBase k E) ⊤ 1)
    (w : cechObj sS N.open_ 3 3) (hw : cechDiff sS N.open_ 3 3 w = 0)
    (v : cechObj (r) (T).open_ 3 3)
    (hv : cechDiff (s) (T).open_ 3 3 (changeRow k (s) (T).open_ 3 3 v) = 0)
    (ht : orderedSectionTrace φ grad hm (changeRow k (s) (T).open_ 3 3 v (I φ hm)) = 3)
    (he : σ.cochainMap 4 3 (timeWedge D (O) N u w) =
      prefixForm (dτ) (fun _ => le_top) v) :
    ProductDegree D (O) N (ρ.comp σ) u w hw
      (pullThree hf U B a ha 4 (rowProduct x 1 (y))
        (rowProduct_closed x hx _ (linearEdge_closed q ω U A hA)))
      (Finset.univ : Finset ι).card := by
  have hc := pull_hyperplane_class hf a ha q p hq ω (dτ) hω A hA hB F ν b x hx hd
  refine degree_on_product D (O) N σ ρ u w hw _ he (z) hc (Finset.univ : Finset ι).card ?_
  intro h
  exact closed_fiber_degree φ hm p τ F ν (A ∘ a) hB b g l grad hτ hg hl ho e ρ v hv ht h

end CycleQ2IncidenceCupGlobal

section Projections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2IncidenceSupported.TimeKernel (timeForm)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2HodgeTwistCoefficientChange (morphism)
open scoped KaehlerDifferential

namespace CycleQ2IncidenceCupGlobal

section Time

variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E]

/-- Negating the time coordinate accounts for the sign in the test edge. -/
theorem negative_time_coordinate {P : Scheme.{0}} (π : P ⟶ Spec (CommRingCat.of E))
    (τ : L) (u : deRhamModule k L 1)
    (hu : u = ⟨ExteriorAlgebra.ι L (KaehlerDifferential.D k L τ), by simp⟩) :
    deRhamMap (secPullback (f := π) (sY := specBase k E) rfl (le_preimage_top π ⊤)) 1
      (-extendForm k L E u) = timeForm k π (algebraMap L E (-τ)) ⊤ := by
  have e : -u = (⟨ExteriorAlgebra.ι L (KaehlerDifferential.D k L (-τ)), by simp⟩ :
      deRhamModule k L 1) := by
    rw [hu]
    apply Subtype.ext
    change -ExteriorAlgebra.ι L (KaehlerDifferential.D k L τ) =
      ExteriorAlgebra.ι L (KaehlerDifferential.D k L (-τ))
    rw [map_neg, map_neg]
  rw [← (extendForm k L E).map_neg, e, extendForm_time]

theorem negative_time_spans [Algebra.IsSeparable L E] (e : Module.Basis (Fin 1) L Ω[L⁄k])
    (τ : L) (he : e 0 = KaehlerDifferential.D k L τ) (x : Ω[E⁄k]) :
    ∃ a : E, a • KaehlerDifferential.D k E (algebraMap L E (-τ)) = x := by
  obtain ⟨z, hz⟩ := spans_after_extension k L E e τ he x
  exact ⟨-z, by rw [map_neg, map_neg, neg_smul, smul_neg, neg_neg, hz]⟩

variable {X X' Y P P' : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  {sX' : X' ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)} {sP' : P' ⟶ Spec (CommRingCat.of k)}
  (A : KProdData sX sY sP) (B : KProdData sX' sY sP')
  {f : P' ⟶ P} {g : X' ⟶ X} (hf : f ≫ sP = sP') (hg : g ≫ sX = sX')

private theorem time_on_square (he : f ≫ A.π₁ = B.π₁ ≫ g) (ω : deRhamSec sX ⊤ 1) :
    deRhamMap (secPullback hf (le_preimage_top f ⊤)) 1
      (-deRhamMap (secPullback A.h₁ (le_preimage_top A.π₁ ⊤)) 1 ω) =
    deRhamMap (secPullback B.h₁ (le_preimage_top B.π₁ ⊤)) 1
      (-deRhamMap (secPullback hg (le_preimage_top g ⊤)) 1 ω) := by
  have eq : (secPullback hf (le_preimage_top f ⊤)).comp
      (secPullback A.h₁ (le_preimage_top A.π₁ ⊤)) =
      (secPullback B.h₁ (le_preimage_top B.π₁ ⊤)).comp (secPullback hg (le_preimage_top g ⊤)) := by
    apply AlgHom.ext
    intro a
    refine (KunnethPullbackAux.appLE_appLE_apply f A.π₁ ⊤ ⊤ ⊤ (le_preimage_top _ _)
      (le_preimage_top _ _) a).trans ?_
    rw [KunnethPullbackAux.appLE_eq_of_eq he]
    exact (KunnethPullbackAux.appLE_appLE_apply B.π₁ g ⊤ ⊤ ⊤ (le_preimage_top _ _)
      (le_preimage_top _ _) a).symm
  rw [map_neg, map_neg, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← deRhamMap_comp, ← deRhamMap_comp, eq]

end Time

variable {C D : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of genericField)) (j : D ⟶ C) [IsOpenImmersion j]
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E]

local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "B" => monicProduct E
local notation "f" => fromSplit c j v hv E (B)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (GenericField c) E)) ≫ v

omit [IsOpenImmersion j] in
/-- The spatial map of the marked test becomes coefficient extension. -/
theorem fromSplit_spatial :
    (f) ≫ spatial (j ≫ c) = morphism coeff (algebraMap genericField E) := by
  rw [spatial, fromSplit, pullback.lift_snd_assoc]
  change (morphism coeff (algebraMap genericField E) ≫ genericHodgeIso.hom) ≫
    genericHodgeIso.inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {P : Scheme.{0}} {sP : P ⟶ Spec (CommRingCat.of genericField)}
  (A' : KProdData (specBase genericField E) ambientToField sP)

/-- The time form in the pulled test is the negative extension of the
generic value on any nonempty time chart. -/
theorem fromSplit_time (O : D.Opens) [Nonempty O] (ω : deRhamSec (j ≫ c) ⊤ 1) :
    deRhamMap (secPullback (fromSplit_base c j v hv E A')
      (le_preimage_top (fromSplit c j v hv E A') ⊤)) 1
      (-deRhamMap (secPullback (A).h₁ (le_preimage_top (A).π₁ ⊤)) 1 ω) =
    deRhamMap (secPullback A'.h₁ (le_preimage_top A'.π₁ ⊤)) 1
      (-extendForm genericField (GenericField c) E
        (deRhamMap (toTargetField c j O) 1 (deRhamSecRes (j ≫ c) le_top 1 ω))) := by
  have h := deRhamSecRes_secPullback (extended_over_base c j v hv E) (le_top : O ≤ ⊤)
    (le_refl ⊤) (extended_le c j v hv E O) (le_preimage_top (g) ⊤) 1 ω
  rw [deRhamSecRes_id, LinearMap.id_apply] at h
  refine (time_on_square (A) A' (fromSplit_base c j v hv E A') (extended_over_base c j v hv E)
    (pullback.lift_fst _ _ _) ω).trans ?_
  exact congrArg (fun u => deRhamMap (secPullback A'.h₁ (le_preimage_top A'.π₁ ⊤)) 1 (-u))
    (h.trans (extendForm_generic c j v hv E O _).symm)

end CycleQ2IncidenceCupGlobal
end Projections
end

#print axioms CycleQ2IncidenceCupGlobal.pulled_fiber_degree
#print axioms CycleQ2IncidenceCupGlobal.fromSplit_spatial
#print axioms CycleQ2IncidenceCupGlobal.fromSplit_time
#print axioms CycleQ2IncidenceCupGlobal.negative_time_coordinate
#print axioms CycleQ2IncidenceCupGlobal.negative_time_spans
