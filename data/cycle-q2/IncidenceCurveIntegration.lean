import HodgeComputer.Constructions.CechDeRham.CurveTrace
import Proposal.IncidenceTraceRow
import HodgeComputer.Constructions.CechDeRham.CurveTraceRefinement
import HodgeComputer.Constructions.CechDeRham.LaurentRational
import HodgeComputer.Constructions.CechDeRham.LaurentResidueBasis
import Proposal.IncidenceLocalCurve
import Proposal.IncidenceFinitePencil

/-!
# The upper column on a model of the incidence curve

An integral model need not be smooth. Pull back the coherent edge of the
upper column and split it across two affine opens of the model. The overlap
two-form computes the generic trace after restriction, with no choice of
a primitive on the generic fiber.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceBoundaryColumn

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedFilteredPullback CycleQ2DoublePoleCech

variable {k : Type} [Field k] {X Y Z : Scheme.{0}} [X.IsSeparated]
  {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
  {u : Z ⟶ Spec (CommRingCat.of k)} {q : X ⟶ Y} (hq : q ≫ t = s)
  (U : FinAffineCover X) (V : FinAffineCover Y)
  (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ q ⁻¹ᵁ V.open_ (ρ i))
  (R : ResidueSections t V)

omit [X.IsSeparated] in
theorem edge_closed :
    cechDiff s U.open_ 2 1 (pullRow hq U V ρ hρ 2 1 R.edges) = 0 := by
  unfold pullRow
  rw [CycleQ2RelativeHodgePullback.differential, R.δ_edges, map_zero]

/-- The coherent pullback of the edge class. -/
def edgeClass : H_cech s U 2 1 :=
  (cechFormComplex s U 2).mkH 1 _ (edge_closed hq U V ρ hρ R)

variable {U₀ Uinf : X.Opens} (h₀ : IsAffineOpen U₀) (hinf : IsAffineOpen Uinf)
  {g : Z ⟶ X} (hg : g ≫ s = u)
  (hU : ∀ i, IsAffineOpen (g ⁻¹ᵁ U.open_ i))

omit [X.IsSeparated] in
theorem edge_composite :
    cechPullback hg (V := (U.pullbackOfAffine g hU).open_) (W := U.open_)
        (fun _ => le_rfl) 2 1 (pullRow hq U V ρ hρ 2 1 R.edges) =
      pullRow (f := g ≫ q) (by rw [Category.assoc, hq, hg]) (U.pullbackOfAffine g hU) V
        ρ (fun i _ hx => hρ i hx) 2 1 R.edges := by
  funext α
  change ((deRhamMap (secPullback hg _) 2).comp (deRhamMap (secPullback hq _) 2))
      (R.edges (ρ ∘ α)) =
    deRhamMap (secPullback (f := g ≫ q) (by rw [Category.assoc, hq, hg]) _) 2
      (R.edges (ρ ∘ α))
  rw [← deRhamMap_comp]
  refine congrArg (fun φ => deRhamMap φ 2 (R.edges (ρ ∘ α))) ?_
  ext a
  change (q.appLE _ _ _ ≫ g.appLE _ _ _).hom a = ((g ≫ q).appLE _ _ _).hom a
  have hs {A : Y.Opens} {B : X.Opens} {C : Z.Opens}
      (i : B ≤ q ⁻¹ᵁ A) (j : C ≤ g ⁻¹ᵁ B) (l : C ≤ (g ≫ q) ⁻¹ᵁ A) :
      q.appLE A B i ≫ g.appLE B C j = (g ≫ q).appLE A C l := by
    rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
      ← Category.assoc, ← Scheme.Hom.comp_app]
    rfl
  exact congrArg (fun m => CommRingCat.Hom.hom m a) (hs _ _ _)

variable [Z.IsSeparated] (h₀' : IsAffineOpen (g ⁻¹ᵁ U₀)) (hinf' : IsAffineOpen (g ⁻¹ᵁ Uinf))
  {N : Type} [AddCommGroup N] [Module k N]
  (T : TwoOpenResidue u (g ⁻¹ᵁ U₀) (g ⁻¹ᵁ Uinf) 2 N)

include h₀ hinf in
/-- The trace on the generic fiber can be evaluated on a form over the model. -/
theorem exists_model_form :
    ∃ a : TwoOpenLift s U₀ Uinf U.open_ 2 (pullRow hq U V ρ hρ 2 1 R.edges),
      T.mapH h₀' hinf' (U.pullbackOfAffine g hU)
        (edgeClass (q := g ≫ q) (by rw [Category.assoc, hq, hg]) (U.pullbackOfAffine g hU)
          V ρ (fun i _ hx => hρ i hx) R) =
        T.residue (deRhamMap (secPullback hg (U := U₀ ⊓ Uinf)
          (V := g ⁻¹ᵁ U₀ ⊓ g ⁻¹ᵁ Uinf) (fun _ hx => hx)) 2 a.θ₀inf) := by
  obtain ⟨a⟩ := exists_twoOpen_overlap_form s h₀ hinf U.open_ U.isAffine U.covers 2 _
    (edge_closed hq U V ρ hρ R)
  refine ⟨a, ?_⟩
  have e := edge_composite hq U V ρ hρ R hg hU
  let W := U.pullbackOfAffine g hU
  have aux {b d : cechObj u W.open_ 2 1} (l : TwoOpenLift u (g ⁻¹ᵁ U₀) (g ⁻¹ᵁ Uinf)
      W.open_ 2 b) (hd : cechDiff u W.open_ 2 1 d = 0) (h : b = d) :
      T.mapH h₀' hinf' W ((cechFormComplex u W 2).mkH 1 d hd) = T.residue l.θ₀inf := by
    subst d
    exact T.mapH_mkH h₀' hinf' W b hd l
  exact aux (a.pullback hg) (edge_closed (q := g ≫ q) (by rw [Category.assoc, hq, hg])
    W V ρ (fun i _ hx => hρ i hx) R) e

end CycleQ2IncidenceBoundaryColumn

#print axioms CycleQ2IncidenceBoundaryColumn.exists_model_form
end

/-!
## The trace of the pulled-back edge does not depend on the source cover

Given two choices of charts subordinate to the same morphism, append their
indexed families, retaining the selected target chart for each entry. Both
original families refine this cover. The actual pullback cochains on the two
families are then restrictions of a single cochain, so the residue agrees.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryColumn

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedFilteredPullback CycleQ2DoublePoleCech

variable {k : Type} [Field k] {X Y : Scheme.{0}}
  {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
  {q : X ⟶ Y} (hq : q ≫ t = s)
  (U : FinAffineCover X) (V : FinAffineCover Y)
  (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ q ⁻¹ᵁ V.open_ (ρ i))
  (R : ResidueSections t V)

/-- Pulling back a coherent row and restricting the source charts commute. -/
theorem pullRow_refine {W : FinAffineCover X} (a : Refinement U W)
    (p r : ℕ) (c : cechObj t V.open_ p r) :
    a.cochainMap p r (pullRow hq U V ρ hρ p r c) =
      pullRow hq W V (ρ ∘ a.index) (fun i => (a.le_open i).trans (hρ _)) p r c := by
  funext α
  let β := ρ ∘ a.index ∘ α
  have h := CycleQ2RelativeHodgePullback.inter_le U.open_ V.open_ ρ hρ (a.index ∘ α)
  have he := deRhamSecRes_secPullback hq (le_refl (V.inter β)) (a.inter_le α)
    ((a.inter_le α).trans h) h p (c β)
  rw [deRhamSecRes_id, LinearMap.id_apply] at he
  exact he

/-- The coherent edge class is functorial for refinements respecting the
chosen target indices. -/
theorem edgeClass_refine {W : FinAffineCover X} (a : Refinement U W)
    (σ : Fin W.m → Fin V.m) (hσ : ∀ i, W.open_ i ≤ q ⁻¹ᵁ V.open_ (σ i))
    (he : ρ ∘ a.index = σ) :
    a.mapH 2 1 (edgeClass hq U V ρ hρ R) = edgeClass hq W V σ hσ R := by
  subst σ
  let C := cechFormComplex s W 2
  have aux {x y : C.obj 1} (hx : C.d 1 x = 0) (hy : C.d 1 y = 0) (e : x = y) :
      C.mkH 1 x hx = C.mkH 1 y hy := by subst y; rfl
  have hc : cechDiff s W.open_ 2 1 (a.cochainMap 2 1 (pullRow hq U V ρ hρ 2 1 R.edges)) = 0 := by
    rw [a.cochainMap_diff, edge_closed, map_zero]
  exact aux hc (edge_closed hq W V _ hσ R) (pullRow_refine hq U V ρ hρ a 2 1 R.edges)

/-- Keep both lists of source charts, including any repeated opens. -/
private def appendCover (A B : FinAffineCover X) : FinAffineCover X where
  m := A.m + B.m
  open_ := Fin.append A.open_ B.open_
  isAffine k := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left]
      exact A.isAffine i
    · rw [Fin.append_right]
      exact B.isAffine j
  covers := by
    apply top_unique
    refine A.covers.ge.trans (iSup_le fun i => ?_)
    exact (Fin.append_left A.open_ B.open_ i).ge.trans
      (le_iSup (Fin.append A.open_ B.open_) (Fin.castAdd B.m i))

variable [X.IsSeparated] {W₀ Winf : X.Opens} (h₀ : IsAffineOpen W₀)
  (hinf : IsAffineOpen Winf) {N : Type} [AddCommGroup N] [Module k N]
  (T : TwoOpenResidue s W₀ Winf 2 N)

/-- For a fixed column and morphism the two-open residue is independent of the
finite affine source cover and of all subordinate choices of target chart. -/
theorem edgeTrace_independent (U' : FinAffineCover X)
    (ρ' : Fin U'.m → Fin V.m) (hρ' : ∀ i, U'.open_ i ≤ q ⁻¹ᵁ V.open_ (ρ' i)) :
    T.mapH h₀ hinf U (edgeClass hq U V ρ hρ R) =
      T.mapH h₀ hinf U' (edgeClass hq U' V ρ' hρ' R) := by
  let W := appendCover U U'
  let σ : Fin W.m → Fin V.m := Fin.append ρ ρ'
  have hσ (i : Fin W.m) : W.open_ i ≤ q ⁻¹ᵁ V.open_ (σ i) := by
    change Fin.append U.open_ U'.open_ i ≤ q ⁻¹ᵁ V.open_ (Fin.append ρ ρ' i)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact hρ i
    · rw [Fin.append_right, Fin.append_right]
      exact hρ' j
  let a : Refinement W U :=
    ⟨Fin.castAdd U'.m, fun i => (Fin.append_left U.open_ U'.open_ i).ge⟩
  let b : Refinement W U' :=
    ⟨Fin.natAdd U.m, fun i => (Fin.append_right U.open_ U'.open_ i).ge⟩
  have ha : σ ∘ a.index = ρ := funext (Fin.append_left ρ ρ')
  have hb : σ ∘ b.index = ρ' := funext (Fin.append_right ρ ρ')
  rw [← edgeClass_refine hq W V σ hσ R a ρ hρ ha,
    ← edgeClass_refine hq W V σ hσ R b ρ' hρ' hb,
    T.mapH_refine h₀ hinf a, T.mapH_refine h₀ hinf b]

end CycleQ2IncidenceBoundaryColumn

#print axioms CycleQ2IncidenceBoundaryColumn.edgeTrace_independent
end

/-!
## Laurent residues in the stalks of the complete time curve

Given the integral overlap of a model over a local ring of the curve, it
suffices to specify a field component on the generic overlap. Restriction
determines the map from the model into that field. The residue obtained
on the generic component then lies in the local differential module, even
when the chosen generic basis has a pole.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryResidue

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open HodgeComputer.CechDeRham.IntegralTrace
open HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
open CycleQ2IncidenceTraceExtension CycleQ2CurveGenericSections
open scoped LaurentPolynomial KaehlerDifferential

variable {k : Type} [Field k] [CharZero k]

section Algebra

variable {A L : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [Field L] [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L] [IsFractionRing A L]
  (M : Type) [Field M] [Algebra k M] [Algebra (RatFunc L) M] [IsScalarTower k (RatFunc L) M]
  [FiniteDimensional (RatFunc L) M]
  (b : Module.Basis (Fin 1) A Ω[A⁄k]) (e : Module.Basis (Fin 1) L Ω[L⁄k])
  {B F : Type} [CommRing B] [CommRing F] [Algebra k B] [Algebra k F]
  [Algebra A[T;T⁻¹] B] [IsScalarTower k A[T;T⁻¹] B] [Algebra.IsIntegral A[T;T⁻¹] B]
  [Algebra L[T;T⁻¹] F] [IsScalarTower k L[T;T⁻¹] F] [Algebra.IsIntegral L[T;T⁻¹] F]
  [Algebra F M] [IsScalarTower k F M]
  (hM : ∀ z : L[T;T⁻¹], algebraMap F M (algebraMap L[T;T⁻¹] F z) =
    algebraMap (RatFunc L) M (laurentMap L L z))
  (f : B →ₐ[k] F)
  (hf : ∀ z : A[T;T⁻¹], f (algebraMap A[T;T⁻¹] B z) =
    algebraMap L[T;T⁻¹] F (laurentBaseChangeAlgHom k A L z))

include b hf in
/-- An overlap form over the model computes a regular residue on every generic component. -/
theorem residue_mem_range (θ : deRhamModule k B 2) :
    residue L M e F hM (deRhamMap f 2 θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom k A L) 1) := by
  let m := (IsScalarTower.toAlgHom k F M).comp f
  let : Algebra B M := m.toRingHom.toAlgebra
  have : IsScalarTower k B M := IsScalarTower.of_algebraMap_eq fun x => (m.commutes x).symm
  have hB (z : A[T;T⁻¹]) : algebraMap B M (algebraMap A[T;T⁻¹] B z) =
      algebraMap (RatFunc L) M (laurentMap A L z) := by
    change algebraMap F M (f _) = _
    rw [hf, hM, laurentMap_baseChange]
  have : Algebra.FormallyEtale A L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors A)
  refine ⟨residue L M b B hB θ, ?_⟩
  exact (residue_baseChange L M b B hB F hM f (AlgHom.ext fun _ => rfl) θ).trans
    (residue_basis_independent L M (baseChangeKaehlerBasis b) e F hM _)

end Algebra

variable {C D : Scheme.{0}} [IsIntegral C] [Nonempty D] (c : C ⟶ Spec (CommRingCat.of k))
  (j : D ⟶ C) [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
  (x : C) (hx : x ∉ j.opensRange)

local notation "A" => Stalk c x
local notation "L" => GenericField c

include hx hstalk hdim in
/-- At a missing point, Laurent integrality alone suffices on the model.
The field extension and the basis are chosen on the generic fiber. -/
theorem regularAt_residue
    (M : Type) [Field M] [Algebra k M] [Algebra (RatFunc L) M] [IsScalarTower k (RatFunc L) M]
    [FiniteDimensional (RatFunc L) M]
    (e : Module.Basis (Fin 1) L Ω[L⁄k])
    {B F : Type} [CommRing B] [CommRing F] [Algebra k B] [Algebra k F]
    [Algebra A[T;T⁻¹] B] [IsScalarTower k A[T;T⁻¹] B] [Algebra.IsIntegral A[T;T⁻¹] B]
    [Algebra L[T;T⁻¹] F] [IsScalarTower k L[T;T⁻¹] F] [Algebra.IsIntegral L[T;T⁻¹] F]
    [Algebra F M] [IsScalarTower k F M]
    (hM : ∀ z : L[T;T⁻¹], algebraMap F M (algebraMap L[T;T⁻¹] F z) =
      algebraMap (RatFunc L) M (laurentMap L L z))
    (f : B →ₐ[k] F)
    (hf : ∀ z : A[T;T⁻¹], f (algebraMap A[T;T⁻¹] B z) =
      algebraMap L[T;T⁻¹] F (laurentBaseChangeAlgHom k A L z))
    (θ : deRhamModule k B 2) :
    RegularAt c x (residue L M e F hM (deRhamMap f 2 θ)) := by
  let : IsDiscreteValuationRing A := boundary_dvr c j hstalk hdim x hx
  exact regularAt_of_mem_range c x _ (residue_mem_range M (stalkBasis c hstalk hdim x)
    e hM f hf θ)

end CycleQ2IncidenceBoundaryResidue

#print axioms CycleQ2IncidenceBoundaryResidue.regularAt_residue
end

/-!
## Regularity of the curve trace of a pulled-back column

Use a cover of the model to split the two-form edge. On the generic
curve this choice computes the same trace as any cover subordinate to
the original gradient opens. The integral overlap and the coordinate
of the generic projection give a preimage in the actual time stalk.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open HodgeComputer.CechDeRham.IntegralTrace
open HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
open CycleQ2IncidenceTraceExtension CycleQ2CurveGenericSections
open CycleQ2IncidenceBoundaryColumn CycleQ2DoublePoleCech CycleQ2IncidenceBoundaryResidue
open scoped LaurentPolynomial KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] {C D : Scheme.{0}} [IsIntegral C] [Nonempty D]
  (c : C ⟶ Spec (CommRingCat.of k))
  (j : D ⟶ C) [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
  (x : C) (hx : x ∉ j.opensRange)

local notation "A" => Stalk c x
local notation "L" => GenericField c

variable {X Y Z : Scheme.{0}} [X.IsSeparated] [Z.IsSeparated]
  {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
  {u : Z ⟶ Spec (CommRingCat.of k)}
  {q : X ⟶ Y} (hq : q ≫ t = s) {g : Z ⟶ X} [IsAffineHom g] (hg : g ≫ s = u)
  {v : Z ⟶ Y} (hv : v ≫ t = u) (he : g ≫ q = v)
  (cover : Nonempty (FinAffineCover X))
  (V : FinAffineCover Y) (R : ResidueSections t V)
  (W : FinAffineCover Z) (σ : Fin W.m → Fin V.m) (hσ : ∀ i, W.open_ i ≤ v ⁻¹ᵁ V.open_ (σ i))
  {U₀ Uinf : X.Opens} (h₀ : IsAffineOpen U₀) (hinf : IsAffineOpen Uinf)
  {Z₀ Zinf : Z.Opens} (z₀ : IsAffineOpen Z₀) (zinf : IsAffineOpen Zinf)
  (hZ₀ : g ⁻¹ᵁ U₀ = Z₀) (hZinf : g ⁻¹ᵁ Uinf = Zinf)

local notation "B" => Sec s (U₀ ⊓ Uinf)
local notation "F" => Sec u (Z₀ ⊓ Zinf)

include hx hstalk hdim he hq cover h₀ hinf in
/-- The generic trace of the pulled-back column is regular at a missing point.
The model of the curve can be singular, and its special fiber can be reducible. -/
theorem regularAt_edge
    (M : Type) [Field M] [Algebra k M] [Algebra (RatFunc L) M] [IsScalarTower k (RatFunc L) M]
    [FiniteDimensional (RatFunc L) M]
    (e : Module.Basis (Fin 1) L Ω[L⁄k])
    [Algebra A[T;T⁻¹] B] [IsScalarTower k A[T;T⁻¹] B] [Algebra.IsIntegral A[T;T⁻¹] B]
    [Algebra L[T;T⁻¹] F] [IsScalarTower k L[T;T⁻¹] F] [Algebra.IsIntegral L[T;T⁻¹] F]
    [Algebra F M] [IsScalarTower k F M]
    (hM : ∀ z : L[T;T⁻¹], algebraMap F M (algebraMap L[T;T⁻¹] F z) =
      algebraMap (RatFunc L) M (laurentMap L L z))
    (hf : ∀ z : A[T;T⁻¹], secPullback hg (U := U₀ ⊓ Uinf) (V := Z₀ ⊓ Zinf)
        (by rw [Scheme.Hom.preimage_inf, hZ₀, hZinf]) (algebraMap A[T;T⁻¹] B z) =
      algebraMap L[T;T⁻¹] F (laurentBaseChangeAlgHom k A L z))
    (T : TwoOpenResidue u Z₀ Zinf 2 (deRhamModule k L 1))
    (hT : ∀ θ, T.residue θ = residue L M e F hM θ) :
    RegularAt c x (T.mapH z₀ zinf W (edgeClass hv W V σ hσ R)) := by
  subst v Z₀ Zinf
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage cover q V
  let hU := fun i => (U.isAffine i).preimage g
  obtain ⟨a, ha⟩ := exists_model_form hq U V ρ hρ R h₀ hinf hg hU z₀ zinf T
  rw [edgeTrace_independent hv W V σ hσ R z₀ zinf T (U.pullbackOfAffine g hU) ρ
    (fun i _ h => hρ i h), ha, hT]
  exact regularAt_residue c j hstalk hdim x hx M e hM _ hf a.θ₀inf

end CycleQ2IncidenceBoundaryTrace

#print axioms CycleQ2IncidenceBoundaryTrace.regularAt_edge
end

/-!
## One pencil on the generic curve and its models at the omitted points

Trace the column on the generic fiber using a finite projection and one
field component of the Laurent overlap. This calculation only involves
the generic fiber. If the projection extends to a finite morphism over
a time stalk, the value is regular there. The same holds for sums of
the component traces with multiplicities.
-/

noncomputable section
namespace CycleQ2IncidenceBoundaryTrace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open HodgeComputer.CechDeRham.IntegralTrace.LaurentRational
open CycleQ2IncidenceTraceExtension CycleQ2CurveGenericSections
open CycleQ2IncidenceBoundaryColumn CycleQ2DoublePoleCech
open CycleQ2IncidenceBoundaryProjection CycleQ2IncidenceBoundaryGenericFiber
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2LaurentProjectiveLine (openZero openInfinity)
open scoped LaurentPolynomial KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] {C N Y : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (p : N ⟶ C) [IsSeparated p]
  {t : Y ⟶ Spec (CommRingCat.of k)} (q : N ⟶ Y) (hq : q ≫ t = p ≫ c)
  (V : FinAffineCover Y) (R : ResidueSections t V)

local notation "L" => GenericField c
local notation "sL" => fromGeneric c ≫ c
local notation "sZ" => pullback.snd p (fromGeneric c) ≫ fromGeneric c ≫ c
local notation "P" => structureMap k

include hq in
omit [CharZero k] [IsIntegral C] [IsSeparated p] in
theorem spatial_over {S : Scheme.{0}} (u : S ⟶ C) :
    (pullback.fst p u ≫ q) ≫ t = pullback.snd p u ≫ u ≫ c := by
  rw [Category.assoc, hq, ← Category.assoc, pullback.condition, Category.assoc]

variable (f : pullback p (fromGeneric c) ⟶ pullback (fromGeneric c ≫ c) (structureMap k))
  [IsFinite f] (hf : f ≫ pullback.fst (fromGeneric c ≫ c) (structureMap k) =
    pullback.snd p (fromGeneric c))

local notation "Z₀" => U₀ (sL) f
local notation "Zinf" => Uinf (sL) f
local notation "F" => Sec (sZ) (Z₀ ⊓ Zinf)

omit [CharZero k] [IsSeparated p] [IsFinite f] in
include hf in
/-- The structure morphism of the generic curve factors through the pencil. -/
theorem generic_over :
    f ≫ pullback.fst (sL) (P) ≫ fromGeneric c ≫ c = (sZ) := by
  exact (Category.assoc f (pullback.fst (sL) (P)) (sL)).symm.trans
    (congrArg (fun m => m ≫ (sL)) hf)

/-- Values of the traces on the field components of the generic projection.
Both the field and the two-open calculation refer only to the generic curve. -/
def componentValues : Set (deRhamModule k L 1) :=
  letI := genericSeparated c p
  letI := overlapAlgebra (sL) (fromGeneric_base c) f (generic_over c p f hf)
  letI := overlap_tower (sL) (fromGeneric_base c) f (generic_over c p f hf)
  letI := overlap_integral (sL) (fromGeneric_base c) f (generic_over c p f hf)
  {ξ | ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra (RatFunc L) M)
      (_ : IsScalarTower k (RatFunc L) M) (_ : FiniteDimensional (RatFunc L) M)
      (_ : Algebra F M) (_ : IsScalarTower k F M)
      (hM : ∀ z : L[T;T⁻¹], algebraMap F M (algebraMap L[T;T⁻¹] F z) =
        algebraMap (RatFunc L) M (laurentMap L L z))
      (e : Module.Basis (Fin 1) L Ω[L⁄k])
      (T : TwoOpenResidue (sZ) Z₀ Zinf 2 (deRhamModule k L 1)),
      (∀ θ, T.residue θ = residue L M e F hM θ) ∧
      ∃ (W : FinAffineCover (pullback p (fromGeneric c))) (σ : Fin W.m → Fin V.m)
        (hσ : ∀ i, W.open_ i ≤ (pullback.fst p (fromGeneric c) ≫ q) ⁻¹ᵁ V.open_ (σ i)),
        ξ = T.mapH (affine_zero (sL) f) (affine_infty (sL) f) W
          (edgeClass (spatial_over c p q hq (fromGeneric c)) W V σ hσ R)}

/-- A positive-dimensional generic source gives an actual field component
and a two-open trace computation, including for a disconnected curve. -/
theorem componentValues_nonempty
    (e : Module.Basis (Fin 1) L Ω[L⁄k])
    (h : 1 ≤ topologicalKrullDim (XL c p)) :
    (componentValues c p q hq V R f hf).Nonempty := by
  let : (pullback p (fromGeneric c)).IsSeparated := genericSeparated c p
  have hf' := generic_over c p f hf
  obtain ⟨M, _, _, _, _, _, _, _, hM, T, hT⟩ :=
    exists_pencilResidue (sL) (fromGeneric_base c) f hf' e
      (overlap_injective (sL) (fromGeneric_base c) f hf' h)
  obtain ⟨W, σ, hσ⟩ := FinAffineCover.exists_refining_preimage ⟨affineCover (sL) f⟩
    (pullback.fst p (fromGeneric c) ≫ q) V
  exact ⟨_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hM, e, T, hT, W, σ, hσ, rfl⟩

variable {D : Scheme.{0}} [Nonempty D] (j : D ⟶ C) [IsOpenImmersion j]
  [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
  (x : C) (hx : x ∉ j.opensRange)

def localMap (x : C) : Spec (CommRingCat.of (Stalk c x)) ⟶ C := C.fromSpecStalk x

local notation "sA" => localMap c x ≫ c

include hstalk hdim hx in
/-- Regularity of all component traces, and hence of their sum, at an omitted point. -/
theorem regularAt_pencil
    (a : pullback p (C.fromSpecStalk x) ⟶ pullback (sA) (P)) [IsFinite a]
    (ha : a ≫ pullback.fst (sA) (P) = pullback.snd p (C.fromSpecStalk x))
    (hsnd : g c p x ≫ a ≫ pullback.snd (sA) (P) = f ≫ pullback.snd (sL) (P))
    (ξ : deRhamModule k L 1) (hξ : ξ ∈ Submodule.span k (componentValues c p q hq V R f hf)) :
    RegularAt c x ξ := by
  let : (pullback p (fromGeneric c)).IsSeparated := genericSeparated c p
  let : (pullback p (C.fromSpecStalk x)).IsSeparated := stalkSeparated c p x
  have hb : a ≫ pullback.fst (sA) (P) ≫ C.fromSpecStalk x ≫ c =
      pullback.snd p (C.fromSpecStalk x) ≫ C.fromSpecStalk x ≫ c := by
    rw [← Category.assoc, ha]
    rfl
  have hfst : g c p x ≫ a ≫ pullback.fst (sA) (P) = f ≫ pullback.fst (sL) (P) ≫ fractionMap c x := by
    rw [ha, ← Category.assoc f, hf]
    exact g_snd c p x
  have hq' : g c p x ≫ pullback.fst p (C.fromSpecStalk x) ≫ q =
      pullback.fst p (fromGeneric c) ≫ q := by rw [← Category.assoc, g_fst]
  let := overlapAlgebra (sA) (fromSpecStalk_base c x) a hb
  let := overlap_tower (sA) (fromSpecStalk_base c x) a hb
  let := overlap_integral (sA) (fromSpecStalk_base c x) a hb
  let := overlapAlgebra (sL) (fromGeneric_base c) f (generic_over c p f hf)
  let := overlap_tower (sL) (fromGeneric_base c) f (generic_over c p f hf)
  let := overlap_integral (sL) (fromGeneric_base c) f (generic_over c p f hf)
  have hspan : Submodule.span k (componentValues c p q hq V R f hf) ≤
      LinearMap.range (deRhamMap (stalkToField c x) 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, _, _, _, _, _, _, _, hM, e, T, hT, W, σ, hσ, rfl⟩
    exact regularAt_edge c j hstalk hdim x hx (spatial_over c p q hq (C.fromSpecStalk x))
      (g_over c p x) (spatial_over c p q hq (fromGeneric c)) hq' ⟨affineCover (sA) a⟩
      V R W σ hσ (affine_zero (sA) a) (affine_infty (sA) a)
      (affine_zero (sL) f) (affine_infty (sL) f)
      (preimage_chart (sA) a (sL) f (g c p x) hsnd (openZero k))
      (preimage_chart (sA) a (sL) f (g c p x) hsnd (openInfinity k))
      M e hM (overlap_natural (sA) (fromSpecStalk_base c x) a hb (sL) (fromGeneric_base c)
        f (generic_over c p f hf) (g c p x) (g_over c p x) hfst hsnd
        (preimage_chart (sA) a (sL) f (g c p x) hsnd (openZero k ⊓ openInfinity k)).ge) T hT
  exact hspan hξ

end CycleQ2IncidenceBoundaryTrace

#print axioms CycleQ2IncidenceBoundaryTrace.componentValues_nonempty
#print axioms CycleQ2IncidenceBoundaryTrace.regularAt_pencil
end
