import Proposal.IncidenceProjectionFiber
import Proposal.IncidencePencilCut

/-!
# The coefficient of a transverse hyperplane cut

A split cut in the monic chart gives a sum of point residues. The
comparison is first proved on a cover separating the projection fibers.
Injectivity of refinement brings the resulting class identity back to
the given cover of the threefold.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidencePointSupport

namespace CycleQ2IncidencePointSupport.PairRefinement

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {B D : Charts X} {p : ℕ}

theorem descend_degree (r : PairRefinement D B) (z : Cocycle sX D p)
    {T : FinAffineCover X} (ρ : Refinement T D.U) (m : ℕ) (w : H_cech sX T p 3)
    (h : (3 : ℕ) • (-(r.transport z).ambientClass) =
      m • (r.ambient.comp ρ).mapH p 3 w) :
    (3 : ℕ) • (-z.ambientClass) = m • ρ.mapH p 3 w := by
  apply (r.ambient.formComplexMap_isQuasiIso sX p 3).injective
  change r.ambient.mapH (sX := sX) p 3 _ = r.ambient.mapH p 3 _
  rw [map_nsmul, map_neg, map_nsmul]
  rw [Refinement.mapH_comp, LinearMap.comp_apply] at h
  exact h

/-- The absolute class identity with its multiplicity and the sign
of the coordinate connecting cocycle. -/
def degreeComparison {T : FinAffineCover X}
    (z : Cocycle sX D p) (ρ : Refinement T D.U) (m : ℕ) (w : H_cech sX T p 3) : Prop :=
  (3 : ℕ) • (-z.ambientClass) = m • ρ.mapH p 3 w

/-- Descend a calculation available only on a separating refinement.
The test on that cover can use independent choices of point labels. -/
theorem degree_by_refinement {T : FinAffineCover X}
    (z : Cocycle sX D p) (ρ : Refinement T D.U) (m : ℕ) (w : H_cech sX T p 3)
    {ι : Type} (Y : ι → Charts X)
    (P : ∀ A : Charts X, (∀ i, PairRefinement (Y i) A) → Cocycle sX A p → Prop)
    (h : ∃ (A : Charts X) (f : PairRefinement D A) (σ : ∀ i, PairRefinement (Y i) A),
      A.Separating ∧ P A σ (f.transport z))
    (hdeg : ∀ (A : Charts X) (σ : ∀ i, PairRefinement (Y i) A), A.Separating →
      ∀ y : Cocycle sX A p, P A σ y → ∀ ν : Refinement T A.U,
      (3 : ℕ) • (-y.ambientClass) = m • ν.mapH p 3 w) :
    degreeComparison z ρ m w := by
  obtain ⟨A, f, σ, hs, he⟩ := h
  exact f.descend_degree z ρ m w (hdeg A σ hs _ he _)

end CycleQ2IncidencePointSupport.PairRefinement

namespace CycleQ2IncidencePointTrace

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidenceSupported (Atlas)
open CycleQ2IncidenceSupported.Hyperplane (ofLinear charts cupCocycle cutIdeal exists_residue_cover)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow)
open scoped KaehlerDifferential

variable {k E : Type} [Field k] [CharZero k] [Field E] [CharZero E] [Algebra k E]
  (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  {ψ : CoeffRing →+* k} (q : threefold φ ⟶ threefold ψ)
  (τ : E) (hτ : ∀ ω : Ω[E⁄k], ∃ z : E, z • KaehlerDifferential.D k E τ = ω)
  {U : FinAffineCover (threefold φ)}
  (F : Atlas (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (ν : Refinement F.V U) (A : Fin U.m → Fin 4 → k)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen ψ (A i)) (b : Fin 4 → k)

local notation "R" => Hyp (polynomial φ 0)
local notation "s" => toBase φ
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "dτ" => timeForm k (s) τ ⊤
local notation "H" => ofLinear q (dτ) U A hA b
local notation "T" => V φ hm
local notation "C" => charts (H) F ν
local notation "z" => cupCocycle (H) F ν

/-- A chart ideal for the three equations, transverse at the given
evaluation. The equations need agree only on a neighborhood. -/
def TransverseAt (v : Hyp (polynomial φ 0) →ₐ[E] E) : Prop :=
  ∃ a, chartPoint φ v ∈ U.open_ a ∧ ∃ J : Ideal (R),
    J ⊔ (RingHom.ker v.toRingHom) ^ 2 = RingHom.ker v.toRingHom ∧
    ∃ N : (threefold φ).Opens, chartPoint φ v ∈ N ∧
      ∀ P : (threefold φ).Opens, P ≤ N → ∀ (h : P ≤ U.open_ a) (h₀ : P ≤ coordinateOpen φ 0),
        cutIdeal F ν q A hA b a P h = J.map (onChart φ P h₀)

omit [SmoothOfRelativeDimension 3 (toBase φ)] in
include hτ in
theorem select_of_transverse (v : Hyp (polynomial φ 0) →ₐ[E] E)
    (hr : derivativeAt φ hm v ≠ 0) (ht : TransverseAt φ q F ν A hA b v) :
    ∃ a, chartPoint φ v ∈ U.open_ a ∧ ∃ N : (threefold φ).Opens, chartPoint φ v ∈ N ∧
      ∀ P : (threefold φ).Opens, P ≤ N → ∀ h : P ≤ U.open_ a,
        (pointSheet φ hm v τ hτ).selects P (cutIdeal F ν q A hA b a P h) := by
  obtain ⟨a, ha, J, hJ, N, hn, he⟩ := ht
  obtain ⟨M, hm', e⟩ := point_selects φ hm v τ hτ hr J hJ
  refine ⟨a, ha, N ⊓ M, ⟨hn, hm'⟩, fun P hP h ↦ ?_⟩
  obtain ⟨h₀, hsel⟩ := e P (hP.trans inf_le_right)
  rw [he P (hP.trans inf_le_left) h h₀]
  exact hsel

variable {ι : Type} [Fintype ι] (points : ι ↪ (Hyp (polynomial φ 0) →ₐ[E] E))

omit [CharZero E] [SmoothOfRelativeDimension 3 (toBase φ)] in
/-- For a reduced split fiber the cotangent condition follows from
the ideal of the evaluation map to the product of fields. -/
theorem transverse_of_split
    (i : ι) (a : Fin U.m) (ha : chartPoint φ (points i) ∈ U.open_ a)
    (N : (threefold φ).Opens) (hn : chartPoint φ (points i) ∈ N)
    (he : ∀ P : (threefold φ).Opens, P ≤ N → ∀ (h : P ≤ U.open_ a)
      (h₀ : P ≤ coordinateOpen φ 0),
      cutIdeal F ν q A hA b a P h = (RingHom.ker (AlgHom.pi points)).map (onChart φ P h₀)) :
    TransverseAt φ q F ν A hA b (points i) :=
  ⟨a, ha, _, CycleQ2IncidencePencilSplit.finite_points_sup_sq (AlgHom.pi points) i, N, hn, he⟩

variable [(threefold φ).IsSeparated] [IsLocallyNoetherian (threefold φ)] [Nonempty ι]

omit [SmoothOfRelativeDimension 3 (toBase φ)] in
include hτ in
/-- The residue criterion for the degree computation follows from
the geometry of the cut, including the points on other sheets. -/
theorem transverse_residues
    (hsupp : ∀ x : threefold φ, x ∉ ⨆ j, (C).V j → ∃ i, chartPoint φ (points i) = x)
    (hr : ∀ i, derivativeAt φ hm (points i) ≠ 0)
    (hcut : ∀ i, TransverseAt φ q F ν A hA b (points i)) :
    ∃ (B : Charts (threefold φ)) (f : PairRefinement (C) B)
      (σ : ∀ i, PairRefinement (pointCharts φ hm (points i)) B),
      B.Separating ∧ PointResidues φ hm τ hτ Finset.univ points B σ (f.transport (z)) := by
  obtain ⟨W, hfin, hcl, hd, hp⟩ := projection_complement φ hm points
  have ht : W ≤ ⨆ j, (C).V j := by
    intro x hx
    by_contra hn
    obtain ⟨i, rfl⟩ := hsupp x hn
    exact hp i hx
  exact exists_residue_cover F ν q (dτ) A hA b (fun i ↦ pointSheet φ hm (points i) τ hτ)
    (points.trans ⟨chartPoint φ, chartPoint_injective φ⟩) W hfin hcl ht hd hsupp
    (fun i _ hx ↦ point_misses φ hm (points i) τ hτ hx)
    (fun i ↦ select_of_transverse φ hm q τ hτ F ν A hA b (points i) (hr i) (hcut i))

include hτ in
/-- A transverse split cut has the predicted absolute class on the
original cover, with no choices of neighborhoods in the conclusion. -/
theorem transverse_cut_degree
    (hsupp : ∀ x : threefold φ, x ∉ ⨆ j, (C).V j → ∃ i, chartPoint φ (points i) = x)
    (hr : ∀ i, derivativeAt φ hm (points i) ≠ 0)
    (hcut : ∀ i, TransverseAt φ q F ν A hA b (points i))
    (ρ : Refinement (T) (C).U) (w : cechObj (r) (T).open_ 3 3)
    (hw : cechDiff (s) (T).open_ 3 3 (changeRow k (s) (T).open_ 3 3 w) = 0)
    (htr : orderedSectionTrace φ hg hm (changeRow k (s) (T).open_ 3 3 w (I φ hm)) = 3)
    (hw' : cechDiff (r) (T).open_ 4 3 (prefixForm (dτ) (fun _ ↦ le_top) w) = 0) :
    PairRefinement.degreeComparison (z) ρ (Finset.univ : Finset ι).card
      ((cechFormComplex (r) (T) 4).mkH 3 (prefixForm (dτ) (fun _ ↦ le_top) w) hw') :=
  PairRefinement.degree_by_refinement (z) ρ (Finset.univ : Finset ι).card
    ((cechFormComplex (r) (T) 4).mkH 3 (prefixForm (dτ) (fun _ ↦ le_top) w) hw')
    (fun i ↦ pointCharts φ hm (points i)) (PointResidues φ hm τ hτ Finset.univ points)
    (transverse_residues φ hm q τ hτ F ν A hA b points hsupp hr hcut)
    (fun B σ hs y he η ↦ split_time_wedge φ hm hg τ hτ Finset.univ points B σ hs
      (fun i _ ↦ hr i) y he η w hw htr hw')

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.select_of_transverse
#print axioms CycleQ2IncidencePointTrace.transverse_of_split
#print axioms CycleQ2IncidencePointTrace.transverse_residues
#print axioms CycleQ2IncidencePointTrace.transverse_cut_degree
