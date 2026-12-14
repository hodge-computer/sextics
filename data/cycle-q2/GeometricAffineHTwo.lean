import Proposal.GeometricAffineCohomology
import Proposal.GeometricCartierDerivedClass
import Proposal.GeometricCechRefinement

/-!
# Vanishing of second cohomology of the affine structure sheaf

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Lifting sections on intersections of principal opens

The two-open intersections in the principal cover of an affine scheme are
principal. Their affine charts and the structure sheaf frame give vanishing
of ambient first cohomology, hence sectionwise surjectivity in the first
injective presentation.
-/

noncomputable section
namespace CycleQ2AffinePairLifts

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
open CycleQ2GeometricAffineCohomology CycleQ2GeometricProjectiveHOne
open CycleQ2CechTwoToDerived

local instance affineHasExt (A : Type) [CommRing A] : HasExt.{1} (AbSheaf A) :=
  HasExt.standard _

theorem pair_hOne (A : Type) [CommRing A] (f g : A) :
    Subsingleton ((additiveStructureSheaf A).H' 1
      (PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g)) := by
  rw [← PrimeSpectrum.basicOpen_mul]
  exact affineFrameHOne_subsingleton
    (basicOpenIsoSpecAway (R := CommRingCat.of A) (f * g))
    (structureAdditiveSheaf (Spec (CommRingCat.of A))) (Iso.refl _)

theorem pair_lift (A : Type) [CommRing A] (f g : A) :
    Function.Surjective (app (presentation (additiveStructureSheaf A)).g
      (PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g)) :=
  sections_surjective_of_H_one_subsingleton
    (presentation_shortExact (additiveStructureSheaf A)) _ (pair_hOne A f g)

end CycleQ2AffinePairLifts
end

/-!
## Principal-cover degree-two exactness for the additive affine structure sheaf

Clear each triple-overlap section to a common power. A second common power
removes the localization torsion from the quadruple relations. A partition
of one then contracts the resulting polynomial cocycle.
-/

noncomputable section

namespace CycleQ2GeometricAffineTwoCocycle

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricAffineCohomology
open scoped BigOperators

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι]

private theorem triple₀ (x y z : A) :
    PrimeSpectrum.basicOpen (x*y*z) ≤ PrimeSpectrum.basicOpen (y*z) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  exact inf_le_inf_right _ inf_le_right

private theorem triple₁ (x y z : A) :
    PrimeSpectrum.basicOpen (x*y*z) ≤ PrimeSpectrum.basicOpen (x*z) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  exact inf_le_inf_right _ inf_le_left

private theorem triple₂ (x y z : A) :
    PrimeSpectrum.basicOpen (x*y*z) ≤ PrimeSpectrum.basicOpen (x*y) :=
  PrimeSpectrum.basicOpen_mul_le_left _ _

private theorem quad₀ (x y z t : A) :
    PrimeSpectrum.basicOpen (x*y*z*t) ≤ PrimeSpectrum.basicOpen (y*z*t) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  exact inf_le_inf_right _ (inf_le_inf_right _ inf_le_right)

private theorem quad₁ (x y z t : A) :
    PrimeSpectrum.basicOpen (x*y*z*t) ≤ PrimeSpectrum.basicOpen (x*z*t) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  exact inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)

private theorem quad₂ (x y z t : A) :
    PrimeSpectrum.basicOpen (x*y*z*t) ≤ PrimeSpectrum.basicOpen (x*y*t) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  exact inf_le_inf_right _ inf_le_left

private theorem quad₃ (x y z t : A) :
    PrimeSpectrum.basicOpen (x*y*z*t) ≤ PrimeSpectrum.basicOpen (x*y*z) :=
  PrimeSpectrum.basicOpen_mul_le_left _ _

def IsProductTwoCocycle (f : ι → A) (c : ∀ i j k, Sections (f i * f j * f k)) : Prop :=
  ∀ i j k l, restrict (quad₀ (f i) (f j) (f k) (f l)) (c j k l) -
    restrict (quad₁ (f i) (f j) (f k) (f l)) (c i k l) +
    restrict (quad₂ (f i) (f j) (f k) (f l)) (c i j l) =
    restrict (quad₃ (f i) (f j) (f k) (f l)) (c i j k)

private theorem cleared_two_cocycle (f : ι → A)
    (c : ∀ i j k, Sections (f i * f j * f k)) (hc : IsProductTwoCocycle f c) :
    ∃ (N : ℕ) (a : ι → ι → ι → A),
      (∀ i j k, c i j k * algebraMap A _ ((f i * f j * f k) ^ N) = algebraMap A _ (a i j k)) ∧
      (∀ i j k l, a j k l * f i ^ N - a i k l * f j ^ N + a i j l * f k ^ N =
        a i j k * f l ^ N) := by
  classical
  obtain ⟨N, num, hnum⟩ := uniform_denominators
    (fun p : ι × ι × ι => f p.1 * f p.2.1 * f p.2.2) (fun p => c p.1 p.2.1 p.2.2)
  let a (i j k : ι) := num (i, j, k)
  have ha (i j k : ι) : c i j k * algebraMap A _ ((f i * f j * f k) ^ N) =
      algebraMap A _ (a i j k) := hnum (i,j,k)
  have hloc (i j k l : ι) :
      algebraMap A (Sections (f i * f j * f k * f l))
        (a j k l * f i ^ N - a i k l * f j ^ N + a i j l * f k ^ N) =
      algebraMap A _ (a i j k * f l ^ N) := by
    have h₀ := congrArg (restrict (quad₀ (f i) (f j) (f k) (f l))) (ha j k l)
    have h₁ := congrArg (restrict (quad₁ (f i) (f j) (f k) (f l))) (ha i k l)
    have h₂ := congrArg (restrict (quad₂ (f i) (f j) (f k) (f l))) (ha i j l)
    have h₃ := congrArg (restrict (quad₃ (f i) (f j) (f k) (f l))) (ha i j k)
    simp only [map_mul, restrict_algebraMap] at h₀ h₁ h₂ h₃
    simp only [map_add, map_sub, map_mul, ← h₀, ← h₁, ← h₂, ← h₃, map_pow, mul_pow]
    have H := congrArg (fun z : Sections (f i * f j * f k * f l) =>
      z * algebraMap A _ ((f i * f j * f k * f l)^N)) (hc i j k l)
    simp only [map_mul, mul_pow, map_pow] at H
    linear_combination H
  choose m hm using fun i j k l =>
    IsLocalization.Away.exists_of_eq (f i * f j * f k * f l) (hloc i j k l)
  let M := Finset.univ.sup (fun p : ι × ι × ι × ι => m p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hM (i j k l : ι) : m i j k l ≤ M :=
    Finset.le_sup (f := fun p : ι × ι × ι × ι => m p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Finset.mem_univ (i, j, k, l))
  refine ⟨M+N, fun i j k => (f i * f j * f k)^M * a i j k, ?_, ?_⟩
  · intro i j k
    rw [map_mul, ← ha i j k, pow_add, map_mul]
    ring
  · intro i j k l
    have H := congrArg (fun z : A => (f i * f j * f k * f l) ^ (M - m i j k l) * z)
      (hm i j k l)
    simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hM i j k l)] at H
    simp only [pow_add, mul_pow] at H ⊢
    linear_combination H

private theorem power_two_cocycle_exact (f : ι → A) (hf : Ideal.span (Set.range f) = ⊤)
    (N : ℕ) (a : ι → ι → ι → A)
    (hc : ∀ i j k l, a j k l * f i ^ N - a i k l * f j ^ N + a i j l * f k ^ N =
      a i j k * f l ^ N) :
    ∃ b : ι → ι → A, ∀ i j k,
      b j k * f i ^ N - b i k * f j ^ N + b i j * f k ^ N = a i j k := by
  classical
  obtain ⟨w, hw⟩ := finite_power_partition f hf N
  refine ⟨fun i j => ∑ l, w l * a i j l, fun i j k => ?_⟩
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ l, w l * (a i j k * f l ^ N) := by
      apply Finset.sum_congr rfl
      intro l _
      linear_combination w l * hc i j k l
    _ = a i j k * (∑ l, w l * f l ^ N) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [hw, mul_one]

theorem finite_two_cocycle_exact (f : ι → A) (hf : Ideal.span (Set.range f) = ⊤)
    (c : ∀ i j k, Sections (f i * f j * f k)) (hc : IsProductTwoCocycle f c) :
    ∃ b : ∀ i j, Sections (f i * f j), ∀ i j k,
      restrict (triple₀ (f i) (f j) (f k)) (b j k) -
      restrict (triple₁ (f i) (f j) (f k)) (b i k) +
      restrict (triple₂ (f i) (f j) (f k)) (b i j) = c i j k := by
  obtain ⟨N, a, ha, hc'⟩ := cleared_two_cocycle f c hc
  obtain ⟨b, hb⟩ := power_two_cocycle_exact f hf N a hc'
  let s (i j : ι) : Sections (f i * f j) :=
    IsLocalization.mk' (Sections (f i * f j)) (b i j) (Submonoid.pow (f i * f j) N)
  have hs (i j : ι) : s i j * algebraMap A _ ((f i * f j) ^ N) = algebraMap A _ (b i j) :=
    IsLocalization.mk'_spec (Sections (f i * f j)) (b i j) (Submonoid.pow (f i * f j) N)
  refine ⟨s, fun i j k => ?_⟩
  have hjk := congrArg (restrict (triple₀ (f i) (f j) (f k))) (hs j k)
  have hik := congrArg (restrict (triple₁ (f i) (f j) (f k))) (hs i k)
  have hij := congrArg (restrict (triple₂ (f i) (f j) (f k))) (hs i j)
  simp only [map_mul, restrict_algebraMap] at hjk hik hij
  have hu : IsUnit (algebraMap A (Sections (f i * f j * f k)) ((f i * f j * f k) ^ N)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (f i * f j * f k)).pow N
  apply hu.mul_left_inj.mp
  rw [ha i j k, ← hb i j k, map_add, map_sub, map_mul, map_mul, map_mul,
    ← hjk, ← hik, ← hij]
  simp only [mul_pow, map_mul, map_pow]
  ring

open CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso

/-- Every two-cocycle of the additive structure sheaf on a finite principal
cover is the boundary of sections on the original pair intersections. -/
theorem primitive (f : ι → A) (hf : Ideal.span (Set.range f) = ⊤)
    (c : Two (X := PrimeSpectrum.Top A) (additiveStructureSheaf A) (fun i => PrimeSpectrum.basicOpen (f i)))
    (hc : IsTwoCocycle (additiveStructureSheaf A) (fun i => PrimeSpectrum.basicOpen (f i)) c) :
    ∃ b : One (X := PrimeSpectrum.Top A) (additiveStructureSheaf A) (fun i => PrimeSpectrum.basicOpen (f i)),
      ∀ i j k W hi hj hk,
        boundaryValue (additiveStructureSheaf A) _ b i j k W hi hj hk =
          faceValue (additiveStructureSheaf A) _ c i j k W hi hj hk := by
  let F := additiveStructureSheaf A
  let U := fun i => PrimeSpectrum.basicOpen (f i)
  let d (i j k : ι) : Sections (f i * f j * f k) :=
    res F (show PrimeSpectrum.basicOpen (f i * f j * f k) ≤ (U i ⊓ U j) ⊓ U k by
      simp [U, PrimeSpectrum.basicOpen_mul]) (c i j k)
  have hr (i j k : ι) (g : A) (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen (f i * f j * f k))
      (hi : PrimeSpectrum.basicOpen g ≤ U i) (hj : PrimeSpectrum.basicOpen g ≤ U j)
      (hk : PrimeSpectrum.basicOpen g ≤ U k) :
      restrict h (d i j k) = faceValue F U c i j k (PrimeSpectrum.basicOpen g) hi hj hk :=
    res_comp F _ h (c i j k)
  obtain ⟨b, hb⟩ := finite_two_cocycle_exact f hf d (by
    intro i j k l
    let g := f i * f j * f k * f l
    have h : PrimeSpectrum.basicOpen g ≤ ((U i ⊓ U j) ⊓ U k) ⊓ U l := by
      simp [g, U, PrimeSpectrum.basicOpen_mul]
    have hi := h.trans ((inf_le_left.trans inf_le_left).trans inf_le_left)
    have hj := h.trans ((inf_le_left.trans inf_le_left).trans inf_le_right)
    have hk := h.trans (inf_le_left.trans inf_le_right)
    have hl := h.trans inf_le_right
    rw [hr j k l g _ hj hk hl, hr i k l g _ hi hk hl, hr i j l g _ hi hj hl,
      hr i j k g _ hi hj hk]
    exact sub_eq_zero.mp (hc i j k l (PrimeSpectrum.basicOpen g) hi hj hk hl))
  let a : One F U := fun i j =>
    res F (show U i ⊓ U j ≤ PrimeSpectrum.basicOpen (f i * f j) by
      simp [U, PrimeSpectrum.basicOpen_mul]) (b i j)
  refine ⟨a, fun i j k W hi hj hk => ?_⟩
  have hW : W ≤ PrimeSpectrum.basicOpen (f i * f j * f k) := by
    simpa only [PrimeSpectrum.basicOpen_mul, U] using le_inf (le_inf hi hj) hk
  have hedge (u v : ι) (hu : W ≤ U u) (hv : W ≤ U v)
      (h : PrimeSpectrum.basicOpen (f i * f j * f k) ≤ PrimeSpectrum.basicOpen (f u * f v)) :
      res F hW (restrict h (b u v)) = edgeValue F U a u v W hu hv := by
    change res F hW (res F h (b u v)) = res F (le_inf hu hv) (res F _ (b u v))
    rw [res_comp, res_comp]
  have he := congrArg (res F hW) (hb i j k)
  simp only [map_sub, map_add] at he
  rw [hedge j k hj hk, hedge i k hi hk, hedge i j hi hj] at he
  exact he.trans (res_comp F _ hW (c i j k))

end CycleQ2GeometricAffineTwoCocycle
end

/-!
## Second cohomology of the affine structure sheaf

Differences of local representatives lift on principal pair intersections.
The defects on triples form an actual structure-sheaf cocycle. A primitive
for that cocycle corrects the pair lifts, which then glue through the two
injective presentations.
-/

noncomputable section

namespace CycleQ2GeometricAffineHTwo

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
open CycleQ2FiniteCechDescent (Zero globalZero globalZero_exists globalZero_injective)
open CycleQ2CechTwoToDerived (app app_res app_comp app_zero)

variable {X : TopCat.{0}} {ι : Type} [Fintype ι] {I E Q : AbSheaf X} [Injective I]

/-- A closed edge cochain in an injective sheaf corrects local lifts to a
single global lift when its image gives the differences on overlaps. -/
theorem global_lift_of_closed_edges (U : ι → Opens X) (hcover : (⨆ i, U i) = ⊤)
    (φ : I ⟶ E) (ψ : E ⟶ Q) (hzero : φ ≫ ψ = 0)
    (z : Sections Q ⊤) (u : Zero E U)
    (hu : ∀ i, app ψ (U i) (u i) = res Q le_top z)
    (b : One I U) (hb : IsOneCocycle I U b)
    (hedge : ∀ i j (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j),
      res E hj (u j) - res E hi (u i) = app φ W (edgeValue I U b i j W hi hj)) :
    ∃ y : Sections E ⊤, app ψ ⊤ y = z := by
  obtain ⟨p, hp⟩ := oneCocycle_has_primitive b hb
  let v : Zero E U := fun i => u i - app φ (U i) (p i)
  have hglue : ∀ i j (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j),
      res E hi (v i) = res E hj (v j) := by
    intro i j W hi hj
    have hp' := congrArg (app φ W) (hp i j W hi hj)
    rw [map_sub] at hp'
    change _ = app φ W (edgeValue I U b i j W hi hj) at hp'
    dsimp only [v]
    rw [map_sub, map_sub, ← app_res, ← app_res]
    linear_combination (norm := abel) hp' - hedge i j W hi hj
  obtain ⟨y, hy⟩ := globalZero_exists U hcover v hglue
  refine ⟨y, globalZero_injective U hcover ?_⟩
  funext i
  change res Q le_top (app ψ ⊤ y) = res Q le_top z
  rw [← app_res]
  change app ψ (U i) (globalZero U y i) = res Q le_top z
  rw [hy]
  dsimp only [v]
  rw [map_sub, app_comp, hzero, app_zero, sub_zero, hu]

open CategoryTheory.Abelian
open CycleQ2CechTwoToDerived (presentation presentation_shortExact app_injective)
open CycleQ2FiniteCechDescent (mapOne edgeValue_mapOne edgeValue_sub
  boundaryValue_mapOne boundaryValue_sub)

private theorem section_preimage (S : ShortComplex (AbSheaf X))
    (hS : S.ShortExact) (W : Opens X) (x : Sections S.X₂ W)
    (hx : app S.g W x = 0) : ∃ y : Sections S.X₁ W, app S.f W y = x := by
  let E := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat ⋙
    (evaluation _ AddCommGrpCat).obj (op W)
  have he := hS.exact.map_of_mono_of_preservesKernel E hS.mono_f (by infer_instance)
  exact (ShortComplex.ab_exact_iff (S.map E)).mp he x hx

/-- Two successive injective presentations reduce a global lifting problem
to the degree-two Čech equation on the chosen finite cover. -/
theorem lift_of_two_cocycle_primitives (F : AbSheaf X) (U : ι → Opens X)
    (hcover : (⨆ i, U i) = ⊤)
    (hpair : ∀ i j, Function.Surjective (app (presentation F).g (U i ⊓ U j)))
    (hprimitive : ∀ c : Two F U, IsTwoCocycle F U c → ∃ b : One F U,
      ∀ i j k W hi hj hk, boundaryValue F U b i j k W hi hj hk =
        faceValue F U c i j k W hi hj hk)
    (z : Sections (presentation (presentation F).X₃).X₃ ⊤)
    (u : Zero (presentation (presentation F).X₃).X₂ U)
    (hu : ∀ i, app (presentation (presentation F).X₃).g (U i) (u i) =
      res _ le_top z) :
    ∃ y, app (presentation (presentation F).X₃).g ⊤ y = z := by
  classical
  let S := presentation F
  let T := presentation S.X₃
  change ∀ i, app T.g (U i) (u i) = res T.X₃ le_top z at hu
  have hg (i j : ι) : ∃ a : Sections S.X₂ (U i ⊓ U j),
      app T.f _ (app S.g _ a) =
        res T.X₂ inf_le_right (u j) - res T.X₂ inf_le_left (u i) := by
    have hz : app T.g (U i ⊓ U j)
        (res T.X₂ inf_le_right (u j) - res T.X₂ inf_le_left (u i)) = 0 := by
      simp only [map_sub, app_res, hu, res_comp, sub_self]
    obtain ⟨v, hv⟩ := section_preimage T (presentation_shortExact S.X₃) _ _ hz
    obtain ⟨a, ha⟩ := hpair i j v
    exact ⟨a, by rw [show app S.g _ a = v from ha, hv]⟩
  choose a ha using hg
  have hedge (i j : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) :
      app T.f W (app S.g W (edgeValue S.X₂ U a i j W hi hj)) =
        res T.X₂ hj (u j) - res T.X₂ hi (u i) := by
    rw [edgeValue, app_res S.g, app_res T.f]
    simpa only [map_sub, res_comp] using
      congrArg (res T.X₂ (le_inf hi hj)) (ha i j)
  have hcycle (i j k : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
      app S.g W (boundaryValue S.X₂ U a i j k W hi hj hk) = 0 := by
    apply app_injective T.f W
    simp only [boundaryValue, map_add, map_sub, hedge, map_zero]
    abel
  choose c hc using fun i j k => section_preimage S (presentation_shortExact F)
    ((U i ⊓ U j) ⊓ U k) _ (hcycle i j k _ (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right)
  have hface (i j k : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
      app S.f W (faceValue F U c i j k W hi hj hk) =
        boundaryValue S.X₂ U a i j k W hi hj hk := by
    rw [faceValue, app_res S.f]
    simpa only [boundaryValue, edgeValue, map_add, map_sub, res_comp] using
      congrArg (res S.X₂ (le_inf (le_inf hi hj) hk)) (hc i j k)
  have hcoc : IsTwoCocycle F U c := by
    intro i j k l W hi hj hk hl
    apply app_injective S.f W
    simp only [map_add, map_sub, map_zero, hface, boundaryValue]
    abel
  obtain ⟨b, hb⟩ := hprimitive c hcoc
  let d : One S.X₂ U := a - mapOne U S.f b
  have hd : IsOneCocycle S.X₂ U d := by
    intro i j k W hi hj hk
    have heq : boundaryValue S.X₂ U d i j k W hi hj hk = 0 := by
      rw [show d = a - mapOne U S.f b from rfl, boundaryValue_sub, boundaryValue_mapOne,
        hb i j k W hi hj hk, hface, sub_self]
    dsimp only [boundaryValue, edgeValue] at heq
    linear_combination (norm := abel) -heq
  apply global_lift_of_closed_edges U hcover (S.g ≫ T.f) T.g (by simp [Category.assoc, T.zero])
    z u hu d hd
  intro i j W hi hj
  dsimp only [d]
  rw [edgeValue_sub, edgeValue_mapOne, ← app_comp, map_sub, app_comp, S.zero,
    app_zero, sub_zero, hedge]

local instance sheafHasExt : HasExt.{1} (AbSheaf X) := HasExt.standard _

/-- Two successive injective presentations express degree-two cohomology
as a quotient of global sections of the second cokernel. -/
theorem hTwo_subsingleton_of_global_lift (F : AbSheaf X)
    (hlift : Function.Surjective (app (presentation (presentation F).X₃).g ⊤)) :
    Subsingleton (F.H 2) := by
  apply subsingleton_of_forall_eq 0
  intro x
  let P := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
    (AddCommGrpCat.of (ULift ℤ))
  let S := presentation F
  let T := presentation S.X₃
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ P (presentation_shortExact F)
    x (Ext.eq_zero_of_injective _) (n₀ := 1) rfl
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₁ P (presentation_shortExact S.X₃)
    y (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
  let eI := Sheaf.H.equiv₀ T.X₂ (T := ⊤) isTerminalTop
  let eQ := Sheaf.H.equiv₀ T.X₃ (T := ⊤) isTerminalTop
  obtain ⟨s, hs⟩ := hlift (eQ v)
  let w : T.X₂.H 0 := eI.symm s
  have hw : Sheaf.H.map T.g 0 w = v := by
    apply eQ.injective
    rw [← Sheaf.H.equiv₀_naturality]
    change T.g.hom.app _ (eI (eI.symm s)) = eQ v
    rw [eI.apply_symm_apply]
    exact hs
  rw [← hy, ← hv, ← hw]
  simp only [Sheaf.H.map_apply, Ext.comp_assoc_of_second_deg_zero,
    ShortComplex.ShortExact.comp_extClass, Ext.comp_zero, Ext.zero_comp]

open CycleQ2GeometricAffineCohomology (additiveStructureSheaf finite_local_lifts)

/-- Every derived degree-two class of the additive structure sheaf on an
affine spectrum vanishes. -/
theorem affine_H_two_subsingleton (A : Type) [CommRing A] :
    Subsingleton ((additiveStructureSheaf A).H 2) := by
  classical
  let F := additiveStructureSheaf A
  let T := presentation (presentation F).X₃
  have : Sheaf.IsLocallySurjective T.g :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat T.g).mpr
      (presentation_shortExact (presentation F).X₃).epi_g
  apply hTwo_subsingleton_of_global_lift F
  intro z
  obtain ⟨s, u, hs, hu⟩ := finite_local_lifts T.g z
  let f (i : s) : A := i
  have hf : Ideal.span (Set.range f) = ⊤ := by
    have h : Set.range f = (s : Set A) := Subtype.range_coe
    rwa [h]
  exact lift_of_two_cocycle_primitives F (fun i => PrimeSpectrum.basicOpen (f i))
    (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hf)
    (fun i j => CycleQ2AffinePairLifts.pair_lift A (f i) (f j))
    (CycleQ2GeometricAffineTwoCocycle.primitive f hf) z u hu

end CycleQ2GeometricAffineHTwo
end
