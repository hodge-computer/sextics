import Proposal.GeometricDoublePoleCech
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Coherent edge detection for invariant double-pole classes -/

noncomputable section
namespace CycleQ2DoublePoleCech

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

universe u
variable {K : Type u} [Field K] {T : Scheme.{u}}
  (s : T ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover T)

private abbrev BC := cechDeRhamBicomplex s V
local notation "C" => cechObj s V.open_
local notation "d" => cechDeRhamDH s V
local notation "δ" => cechDiff s V.open_

/-- Exterior differentiation followed by Čech coboundary of a vertex two-form
gives exactly the total boundary with these two prescribed components. -/
theorem cochain_of_vertex_primitive (a : C 2 0) :
    (BC s V).totD 2 ((BC s V).totSingle (rfl : 2 + 0 = 2) a) =
      cochain s V (d 2 0 a) (δ 2 0 a) := by
  funext p k h
  have hh : p + k = 3 := h.down
  have slots : (p = 0 ∧ k = 3) ∨ (p = 1 ∧ k = 2) ∨
      (p = 2 ∧ k = 1) ∨ (p = 3 ∧ k = 0) := by omega
  rcases slots with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]
    change δ 0 2 0 = 0 + 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change d 0 2 0 + (-1 : ℤ)^1 • δ 1 1 0 = 0 + 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change d 1 1 0 + (-1 : ℤ)^2 • δ 2 0 a = 0 + δ 2 0 a
    simp
  · rw [KBicomplex.totD_succ_zero]
    change d 2 0 a = d 2 0 a + 0
    simp

/-- These are the three components of the averaging operator needed to test
degree three on a stable cover. The last condition is the vanishing of the
averaged closed global three-forms, in degree-zero Čech coordinates. -/
structure VertexAveraging where
  two : C 2 0 →ₗ[K] C 2 0
  edge : C 2 1 →ₗ[K] C 2 1
  three : C 3 0 →ₗ[K] C 3 0
  exterior : ∀ a, d 2 0 (two a) = three (d 2 0 a)
  cech : ∀ a, δ 2 0 (two a) = edge (δ 2 0 a)
  closed_three : ∀ b, δ 3 0 b = 0 → d 3 0 b = 0 → three b = 0

section StableAction
variable {f : T ⟶ T} (hs : f ≫ s = s) (hV : ∀ i, V.open_ i ≤ f ⁻¹ᵁ V.open_ i)

include hV in
private theorem stable_inter {k : ℕ} (α : Fin (k + 1) → Fin V.m) :
    V.inter α ≤ f ⁻¹ᵁ V.inter α := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  exact fun j => hV (α j) (hx j)

/-- The action of an endomorphism preserving each member of the finite cover. -/
def stablePull (p k : ℕ) : C p k →ₗ[K] C p k where
  toFun c α := deRhamMap (secPullback hs (stable_inter V hV α)) p (c α)
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' a c := by
    funext α
    exact map_smul (deRhamMap (secPullback hs (stable_inter V hV α)) p) a (c α)

theorem stablePull_exterior (p k : ℕ) (c : C p k) :
    d p k (stablePull s V hs hV p k c) = stablePull s V hs hV (p+1) k (d p k c) := by
  funext α
  exact (deRhamMap_diff (secPullback hs (stable_inter V hV α)) p (c α)).symm

theorem stablePull_cech (p k : ℕ) (c : C p k) :
    δ p k (stablePull s V hs hV p k c) = stablePull s V hs hV p (k+1) (δ p k c) := by
  funext α
  change ∑ j : Fin (k+2), (-1 : ℤ)^j.val •
      deRhamSecRes s (opensInter_le_face V.open_ α j) p
        (deRhamMap (secPullback hs (stable_inter V hV (α ∘ j.succAbove))) p (c (α ∘ j.succAbove))) =
    deRhamMap (secPullback hs (stable_inter V hV α)) p
      (∑ j : Fin (k+2), (-1 : ℤ)^j.val • deRhamSecRes s (opensInter_le_face V.open_ α j) p (c (α ∘ j.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  congr 1
  have hc : (secRes s (opensInter_le_face V.open_ α j)).comp
      (secPullback hs (stable_inter V hV (α ∘ j.succAbove))) =
      (secPullback hs (stable_inter V hV α)).comp (secRes s (opensInter_le_face V.open_ α j)) := by
    ext a
    change (f.appLE _ _ _ ≫ T.presheaf.map _).hom a = (T.presheaf.map _ ≫ f.appLE _ _ _).hom a
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  change (deRhamMap _ p |>.comp (deRhamMap _ p)) _ = (deRhamMap _ p |>.comp (deRhamMap _ p)) _
  rw [← deRhamMap_comp, ← deRhamMap_comp, hc]

/-- Normalized sum over the three cyclic translates. -/
def cyclicMean {M : Type*} [AddCommGroup M] [Module K M] (g : M →ₗ[K] M) : M →ₗ[K] M :=
  (3 : K)⁻¹ • (LinearMap.id + g + g.comp g)

theorem cyclicMean_fixed [CharZero K] {M : Type*} [AddCommGroup M] [Module K M]
    (g : M →ₗ[K] M) (a : M) (ha : g a = a) : cyclicMean g a = a := by
  change (3 : K)⁻¹ • ((a + g a) + g (g a)) = a
  rw [ha, ha]
  suffices h : a + a + a = (3 : K) • a by rw [h, inv_smul_smul₀ (by norm_num : (3 : K) ≠ 0)]
  module

private theorem cyclicMean_comm {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (g : M →ₗ[K] M) (h : N →ₗ[K] N)
    (l : M →ₗ[K] N) (hl : ∀ a, l (g a) = h (l a)) (a : M) :
    l (cyclicMean g a) = cyclicMean h (l a) := by
  change l ((3 : K)⁻¹ • ((a + g a) + g (g a))) = (3 : K)⁻¹ • ((l a + h (l a)) + h (h (l a)))
  rw [map_smul, map_add, map_add, hl, hl, hl]

/-- A nontrivial scalar character on compatible closed vertex three-forms
annihilates their cyclic mean. This constructs the three averaging maps
directly from the scheme action on ordinary Čech differential forms. -/
def vertexAveragingOfCharacter (ζ : K) (hζ : 1 + ζ + ζ*ζ = 0)
    (hvol : ∀ b : C 3 0, δ 3 0 b = 0 → d 3 0 b = 0 → stablePull s V hs hV 3 0 b = ζ • b) :
    VertexAveraging s V where
  two := cyclicMean (stablePull s V hs hV 2 0)
  edge := cyclicMean (stablePull s V hs hV 2 1)
  three := cyclicMean (stablePull s V hs hV 3 0)
  exterior := cyclicMean_comm _ _ _ (stablePull_exterior s V hs hV 2 0)
  cech := cyclicMean_comm _ _ _ (stablePull_cech s V hs hV 2 0)
  closed_three b hδ hd := by
    let g := stablePull s V hs hV 3 0
    have hg : g b = ζ • b := hvol b hδ hd
    change (3 : K)⁻¹ • ((b + g b) + g (g b)) = 0
    rw [hg, map_smul, hg, smul_smul]
    have he : b + ζ • b + (ζ*ζ) • b = (1 + ζ + ζ*ζ) • b := by rw [add_smul, add_smul, one_smul]
    rw [he, hζ, zero_smul, smul_zero]

/-- When only vanishing of invariant global three-forms is known, the
cyclic order identity suffices. The mean of a closed compatible family
remains closed and compatible and is fixed by the generator. -/
def vertexAveragingOfNoFixed
    (horder : ∀ b, let g := stablePull s V hs hV 3 0; g (g (g b)) = b)
    (hzero : ∀ b : C 3 0, δ 3 0 b = 0 → d 3 0 b = 0 →
      stablePull s V hs hV 3 0 b = b → b = 0) : VertexAveraging s V where
  two := cyclicMean (stablePull s V hs hV 2 0)
  edge := cyclicMean (stablePull s V hs hV 2 1)
  three := cyclicMean (stablePull s V hs hV 3 0)
  exterior := cyclicMean_comm _ _ _ (stablePull_exterior s V hs hV 2 0)
  cech := cyclicMean_comm _ _ _ (stablePull_cech s V hs hV 2 0)
  closed_three b hδ hd := by
    let g := stablePull s V hs hV 3 0
    apply hzero
    · rw [cyclicMean_comm _ _ _ (stablePull_cech s V hs hV 3 0), hδ, map_zero]
    · rw [cyclicMean_comm _ _ _ (stablePull_exterior s V hs hV 3 0), hd, map_zero]
    · change g ((3 : K)⁻¹ • ((b + g b) + g (g b))) = (3 : K)⁻¹ • ((b + g b) + g (g b))
      rw [map_smul, map_add, map_add, show g (g (g b)) = b from horder b]
      congr 1
      ac_rfl

end StableAction

variable [T.IsSeparated] (hT : Nonempty (FinAffineCover T))

/-- Exactness of the coherent edge of an invariant double-pole cocycle forces
the entire de Rham class to vanish. The specified primitive can be averaged
even if the original Čech primitive is not invariant. -/
theorem globalClass_zero_of_edge_zero (P : VertexAveraging s V)
    (r : C 3 0) (q : C 2 1)
    (hdr : d 3 0 r = 0) (hrq : d 2 1 q = δ 3 0 r) (hf : δ 2 1 q = 0)
    (hr : P.three r = r) (hq : P.edge q = q)
    (hz : (cechCohomComplex s V.open_ 2).mkH 1 q hf = 0) :
    globalClass s V hT r q hdr hrq hf = 0 := by
  obtain ⟨a, ha⟩ := (KComplex.mkH_eq_zero_iff _ _ _ _).mp hz
  change C 2 0 at a
  change δ 2 0 a = q at ha
  have hcomm := (BC s V).comm_apply 2 0 a
  change δ 3 0 (d 2 0 a) = d 2 1 (δ 2 0 a) at hcomm
  have hdd := (BC s V).dH_dH_apply 2 0 a
  change d 3 0 (d 2 0 a) = 0 at hdd
  have hp := P.closed_three (r - d 2 0 a)
    (by rw [map_sub, hcomm, ha, hrq, sub_self])
    (by rw [map_sub, hdr, hdd, sub_zero])
  rw [map_sub, hr, sub_eq_zero] at hp
  have hv : d 2 0 (P.two a) = r := (P.exterior a).trans hp.symm
  have he : δ 2 0 (P.two a) = q := by rw [P.cech, ha, hq]
  unfold globalClass
  apply (H_dR_equiv s hT V 3).map_eq_zero_iff.mpr
  apply (KComplex.mkH_eq_zero_iff (cechDeRhamComplex s V) 3 _ _).mpr
  refine ⟨(BC s V).totSingle (rfl : 2 + 0 = 2) (P.two a), ?_⟩
  change (BC s V).totD 2 _ = _
  rw [cochain_of_vertex_primitive, hv, he]

variable {E : Type*} [AddCommGroup E] [Module K E]

private def slotLinear {n p₀ k₀ : ℕ} (e : p₀ + k₀ = n) :
    C p₀ k₀ →ₗ[K] (BC s V).totObj n where
  toFun := (BC s V).totSingle e
  map_add' a b := by
    funext p k h
    by_cases hp : p = p₀ <;> by_cases hk : k = k₀ <;>
      subst_vars <;> simp [KBicomplex.totSingle, Pi.add_apply, *]; rfl
  map_smul' c a := by
    funext p k h
    by_cases hp : p = p₀ <;> by_cases hk : k = k₀ <;>
      subst_vars <;> simp [KBicomplex.totSingle, Pi.smul_apply, *]; rfl

/-- The coherent degree-one Čech class of a linear family of edge two-forms. -/
def edgeClassMap (q : E →ₗ[K] C 2 1) (hf : ∀ e, δ 2 1 (q e) = 0) :
    E →ₗ[K] (cechCohomComplex s V.open_ 2).H 1 :=
  let R := cechCohomComplex s V.open_ 2
  (R.boundariesInCycles 1).mkQ.comp (q.codRestrict (R.cycles 1) hf)

/-- The global degree-three de Rham class of a linear family of double poles. -/
def doublePoleClassMap (r : E →ₗ[K] C 3 0) (q : E →ₗ[K] C 2 1)
    (hdr : ∀ e, d 3 0 (r e) = 0) (hrq : ∀ e, d 2 1 (q e) = δ 3 0 (r e))
    (hf : ∀ e, δ 2 1 (q e) = 0) : E →ₗ[K] H_dR s hT 3 :=
  let R := cechDeRhamComplex s V
  let z := (slotLinear s V (rfl : 3 + 0 = 3)).comp r + (slotLinear s V (rfl : 2 + 1 = 3)).comp q
  let Z := z.codRestrict (R.cycles 3) (fun e => closed s V (r e) (q e) (hdr e) (hrq e) (hf e))
  (H_dR_equiv s hT V 3).toLinearMap.comp ((R.boundariesInCycles 3).mkQ.comp Z)

variable (P : VertexAveraging s V)
    (r : E →ₗ[K] cechObj s V.open_ 3 0) (q : E →ₗ[K] cechObj s V.open_ 2 1)
    (hdr : ∀ e, cechDeRhamDH s V 3 0 (r e) = 0)
    (hrq : ∀ e, cechDeRhamDH s V 2 1 (q e) = cechDiff s V.open_ 3 0 (r e))
    (hf : ∀ e, cechDiff s V.open_ 2 1 (q e) = 0)
    (hr : ∀ e, P.three (r e) = r e) (hq : ∀ e, P.edge (q e) = q e)

include P hr hq in
/-- The span of the invariant double-pole classes is a quotient of the span
of their coherent edges. The parameter space of representatives may be infinite. -/
theorem exists_edgeClass_surjection :
    ∃ l : LinearMap.range (edgeClassMap s V q hf) →ₗ[K]
        LinearMap.range (doublePoleClassMap s V hT r q hdr hrq hf), Function.Surjective l := by
  let f := doublePoleClassMap s V hT r q hdr hrq hf
  let g := edgeClassMap s V q hf
  have hker : LinearMap.ker g ≤ LinearMap.ker f.rangeRestrict := by
    rw [LinearMap.ker_rangeRestrict]
    intro e he
    exact globalClass_zero_of_edge_zero s V hT P (r e) (q e) (hdr e) (hrq e)
      (hf e) (hr e) (hq e) he
  let l := (LinearMap.ker g).liftQ f.rangeRestrict hker
  refine ⟨l.comp g.quotKerEquivRange.symm.toLinearMap, ?_⟩
  intro y
  obtain ⟨e, he⟩ := y.property
  refine ⟨g.rangeRestrict e, ?_⟩
  change l (g.quotKerEquivRange.symm ⟨g e, _⟩) = y
  rw [g.quotKerEquivRange_symm_apply_image]
  exact Subtype.ext he

include P hr hq in
/-- A dimension bound on the coherent edge classes supplies both finiteness
and the same bound for the subspace of full degree-three de Rham classes. -/
theorem finrank_doublePoleClassMap_le_edgeClassMap
    [Module.Finite K (LinearMap.range (edgeClassMap s V q hf))] :
    Module.Finite K (LinearMap.range (doublePoleClassMap s V hT r q hdr hrq hf)) ∧
      Module.finrank K (LinearMap.range (doublePoleClassMap s V hT r q hdr hrq hf)) ≤
        Module.finrank K (LinearMap.range (edgeClassMap s V q hf)) := by
  obtain ⟨l, hl⟩ := exists_edgeClass_surjection s V hT P r q hdr hrq hf hr hq
  exact ⟨Module.Finite.of_surjective l hl, LinearMap.finrank_le_finrank_of_surjective hl⟩

end CycleQ2DoublePoleCech

#print axioms CycleQ2DoublePoleCech.globalClass_zero_of_edge_zero
#print axioms CycleQ2DoublePoleCech.finrank_doublePoleClassMap_le_edgeClassMap
#print axioms CycleQ2DoublePoleCech.vertexAveragingOfCharacter
#print axioms CycleQ2DoublePoleCech.vertexAveragingOfNoFixed
