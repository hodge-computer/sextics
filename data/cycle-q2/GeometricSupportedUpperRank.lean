import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Proposal.SupportedFrame

/-! # Double-pole columns of a restricted residue frame -/

namespace CycleQ2SupportedFrame

variable {K V R : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup R] [Module K R]

/-- Extend the coefficients of a double-pole relation by zero on all other labels. -/
def upperCoefficients {m n : ℕ} : (Fin m → K) →ₗ[K] ((Fin m ⊕ Fin n) → K) where
  toFun u := Sum.elim u 0
  map_add' _ _ := by ext (i | j) <;> simp
  map_smul' _ _ := by ext (i | j) <;> simp

/-- A nonzero kernel of restriction bounds how many independent columns
can be represented by classes in its source. -/
theorem ker_ne_bot_of_supported_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : (ι → K) →ₗ[K] R) (restrict : V →ₗ[K] R)
    (hdim : Module.finrank K V ≤ Fintype.card ι)
    (hsupport : ∃ c : V, c ≠ 0 ∧ restrict c = 0)
    (hlift : ∀ i, frame (Pi.single i 1) ∈ LinearMap.range restrict) :
    LinearMap.ker frame ≠ ⊥ := by
  intro hinj
  have hli := (Pi.linearIndependent_single_one ι K).map' frame hinj
  let columns (i : ι) : LinearMap.range restrict := ⟨frame (Pi.single i 1), hlift i⟩
  have hind : LinearIndependent K columns :=
    LinearIndependent.of_comp (LinearMap.range restrict).subtype (by
      simpa [columns, Function.comp_def] using hli)
  have hle := hind.fintype_card_le_finrank
  obtain ⟨c, hc, hrc⟩ := hsupport
  have hpos := Submodule.one_le_finrank_iff.mpr
    ((Submodule.ne_bot_iff (LinearMap.ker restrict)).mpr ⟨c, hrc, hc⟩)
  have hsum := restrict.finrank_range_add_finrank_ker
  omega

/-- If the upper columns lift to a filtered piece of dimension at most their
number, a nonzero class killed by restriction gives an upper-column relation.
The lifts are required separately for each column and need not be independent. -/
theorem exists_upper_relation {m n : ℕ}
    (frame : ((Fin m ⊕ Fin n) → K) →ₗ[K] R)
    (restrict : V →ₗ[K] R) (hdim : Module.finrank K V ≤ m)
    (hsupport : ∃ c : V, c ≠ 0 ∧ restrict c = 0)
    (hlift : ∀ i : Fin m, frame (Pi.single (Sum.inl i) 1) ∈ LinearMap.range restrict) :
    ∃ u : Fin m → K, u ≠ 0 ∧ frame (upperCoefficients u) = 0 := by
  classical
  let upper := frame.comp (upperCoefficients (m := m) (n := n))
  suffices hker : LinearMap.ker upper ≠ ⊥ by
    obtain ⟨u, hu, hnu⟩ := (Submodule.ne_bot_iff _).mp hker
    exact ⟨u, hnu, hu⟩
  have hsingle (i : Fin m) :
      upperCoefficients (n := n) (Pi.single i (1 : K)) = Pi.single (.inl i) 1 := by
    ext (j | j) <;> simp [upperCoefficients, Pi.single_apply]
  apply ker_ne_bot_of_supported_columns upper restrict (by simpa using hdim) hsupport
  intro i
  simpa only [upper, LinearMap.comp_apply, hsingle] using hlift i

/-- The relation on the upper columns gives a nonzero vector of the full kernel. -/
theorem ker_ne_bot_of_upper_relation {m n : ℕ}
    (frame : ((Fin m ⊕ Fin n) → K) →ₗ[K] R)
    (relation : ∃ u : Fin m → K, u ≠ 0 ∧ frame (upperCoefficients u) = 0) :
    LinearMap.ker frame ≠ ⊥ := by
  obtain ⟨u, hu, hz⟩ := relation
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨upperCoefficients u, hz, ?_⟩
  intro h
  exact hu (funext fun i => congrFun h (.inl i))

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham

/-- Per-column comparison on an affine open suffices to turn a supported class
in the finite-dimensional invariant filtered piece into a relation on the
native double-pole columns. -/
theorem upper_relation_of_supported_filtered_class
    {K R : Type} [Field K] [AddCommGroup R] [Module K R]
    {T : Scheme} [T.IsSeparated] (s : T ⟶ Spec (CommRingCat.of K))
    (hT : Nonempty (FinAffineCover T)) (U : T.Opens) (hU : IsAffineOpen U)
    (V : Submodule K (H_dR s hT 3)) [Module.Finite K V]
    (hdim : Module.finrank K V ≤ 33)
    (native : ((Fin 33 ⊕ Fin 33) → K) →ₗ[K] R)
    (compare : H_dR (U.ι ≫ s) ⟨FinAffineCover.ofIsAffineOpen hU⟩ 3 →ₗ[K] R)
    (hsupported : ∃ v : V, v ≠ 0 ∧
      H_dR_pullback (show U.ι ≫ s = U.ι ≫ s from rfl)
        ⟨FinAffineCover.ofIsAffineOpen hU⟩ hT 3 v.val = 0)
    (hlift : ∀ i : Fin 33, ∃ v : V,
      compare (H_dR_pullback (show U.ι ≫ s = U.ι ≫ s from rfl)
        ⟨FinAffineCover.ofIsAffineOpen hU⟩ hT 3 v.val) =
        native (Pi.single (Sum.inl i) 1)) :
    ∃ u : Fin 33 → K, u ≠ 0 ∧ native (upperCoefficients u) = 0 := by
  let res := H_dR_pullback (show U.ι ≫ s = U.ι ≫ s from rfl)
    ⟨FinAffineCover.ofIsAffineOpen hU⟩ hT 3
  let r := compare.comp (res.comp V.subtype)
  apply exists_upper_relation native r hdim
  · obtain ⟨v, hv, hz⟩ := hsupported
    exact ⟨v, hv, (congrArg compare hz).trans (map_zero _)⟩
  · intro i
    obtain ⟨v, hv⟩ := hlift i
    exact ⟨v, hv⟩

section Projected

variable {K : Type} [Field K] {C T : Scheme} [C.IsSeparated] [T.IsSeparated]
    (c : C ⟶ Spec (CommRingCat.of K)) (s : T ⟶ Spec (CommRingCat.of K))
    (U : T.Opens) (hC : Nonempty (FinAffineCover C)) (hT : Nonempty (FinAffineCover T))
    (hU : IsAffineOpen U)

local notation "D" => KProdData.ofPullback c s
local notation "j" => KProdHom.ofRestrictRight D U
local notation "sP" => pullback.fst c s ≫ c
local notation "covU" => Nonempty.intro (FinAffineCover.ofIsAffineOpen hU)
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice hC) (Classical.choice hT))
local notation "covPU" => Nonempty.intro (KProdData.cover (KProdData.restrictRight D U)
  (Classical.choice hC) (FinAffineCover.ofIsAffineOpen hU))
local notation "res" => H_dR_pullback (KProdHom.hY j) covU hT 3

/-- For all 66 columns, the curve-valued cup trace suffices when its pairing
factors through the invariant part. Projection must preserve rational
vanishing, so the chosen affine open itself need not be invariant. -/
theorem frame_ker_ne_bot_of_projected_pairing
    {V R : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup R] [Module K R]
    (z : H_dR sP covP 4) (hz : H_dR_pullback (j).hP covPU covP 4 z = 0)
    (test : H_dR s hT 3) (trace : H_dR s hT 6 →ₗ[K] K)
    (hdet : kunnethPushforward D hC hT covP 1 6 trace
      (H_dR_cup sP covP 4 3 z (H_dR_pullback (D).h₂ covP hT 3 test)) ≠ 0)
    (project : H_dR s hT 3 →ₗ[K] V) (pair : V →ₗ[K] K)
    (hpair : ∀ x, pair (project x) = trace (H_dR_cup s hT 3 3 x test))
    (restrict : V →ₗ[K] R) (hres : LinearMap.ker res ≤ LinearMap.ker (restrict.comp project))
    (frame : ((Fin 33 ⊕ Fin 33) → K) →ₗ[K] R) (hdim : Module.finrank K V ≤ 66)
    (hlift : ∀ i, frame (Pi.single i 1) ∈ LinearMap.range restrict) :
    LinearMap.ker frame ≠ ⊥ := by
  obtain ⟨x, hx, hp⟩ := exists_supported_pairing (hC := hC) (hT := hT) (hU := hU)
    z hz test trace hdet
  apply ker_ne_bot_of_supported_columns frame restrict (by simpa using hdim) _ hlift
  refine ⟨project x, ?_, hres hx⟩
  intro h
  exact hp ((hpair x).symm.trans (h ▸ map_zero _))

/-- A projection to the part spanned by the global residue columns.
A class vanishing on the chosen open need only vanish at the function field
after projection. Thus the chosen open need not be stable under the symmetry. -/
structure RationalFrameComparison {V L E R : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup L] [Module K L]
    [AddCommGroup E] [Module K E] [AddCommGroup R] [Module K R]
    (onOpen : V →ₗ[K] L) (toField : L →ₗ[K] R) (native : E →ₗ[K] R) where
  project : V →ₗ[K] V
  frame : E →ₗ[K] V
  projected_mem : LinearMap.range project ≤ LinearMap.range frame
  vanishes_at_field : LinearMap.ker onOpen ≤ LinearMap.ker (toField.comp (onOpen.comp project))
  frame_at_field : (toField.comp onOpen).comp frame = native

section Orbit

variable {V L E R : Type*} [AddCommGroup V] [Module K V] [AddCommGroup L] [Module K L]
  [AddCommGroup E] [Module K E] [AddCommGroup R] [Module K R]

/-- The normalized sum of the three spatial translates. -/
def orderThreeAverage (g : V →ₗ[K] V) : V →ₗ[K] V :=
  (3 : K)⁻¹ • (LinearMap.id + g + g.comp g)

theorem orderThreeAverage_pair [CharZero K] (g : V →ₗ[K] V) (pair : V →ₗ[K] K)
    (hf : pair.comp g = pair) (x : V) : pair (orderThreeAverage g x) = pair x := by
  have hi (v : V) : pair (g v) = pair v := LinearMap.congr_fun hf v
  change pair ((3 : K)⁻¹ • (x + g x + g (g x))) = pair x
  rw [map_smul, map_add, map_add, hi, hi, hi, smul_eq_mul,
    show pair x + pair x + pair x = 3 * pair x by ring, ← mul_assoc,
    inv_mul_cancel₀ (by norm_num : (3 : K) ≠ 0), one_mul]

/-- Equivariance at the function field and spanning of the invariant spatial
classes give the required comparison on any chosen normal patch. -/
def RationalFrameComparison.ofOrderThree
    (onOpen : V →ₗ[K] L) (toField : L →ₗ[K] R) (native : E →ₗ[K] R)
    (g : V →ₗ[K] V) (fieldAction : R →ₗ[K] R) (hcube : ∀ x, g (g (g x)) = x)
    (hnat : (toField.comp onOpen).comp g = fieldAction.comp (toField.comp onOpen))
    (frame : E →ₗ[K] V) (hspan : ∀ x, g x = x → x ∈ LinearMap.range frame)
    (hframe : (toField.comp onOpen).comp frame = native) :
    RationalFrameComparison onOpen toField native where
  project := orderThreeAverage g
  frame := frame
  projected_mem := by
    rintro _ ⟨x, rfl⟩
    apply hspan
    change g ((3 : K)⁻¹ • (x + g x + g (g x))) = (3 : K)⁻¹ • (x + g x + g (g x))
    rw [map_smul, map_add, map_add, hcube]
    congr 1
    abel
  vanishes_at_field := by
    intro x hx
    let r := toField.comp onOpen
    have hzero : r x = 0 := (congrArg toField (show onOpen x = 0 from hx)).trans (map_zero _)
    have hact (v : V) : r (g v) = fieldAction (r v) := LinearMap.congr_fun hnat v
    change r ((3 : K)⁻¹ • (x + g x + g (g x))) = 0
    simp only [map_smul, map_add, hact, hzero, map_zero, add_zero, smul_zero]
  frame_at_field := hframe

end Orbit

/-- A nonzero pairing of the actual graph class detects one supported spatial
class. If the test pairing survives projection, lifting this single projected
class supplies a nonzero vector of the native function-field kernel. -/
theorem RationalFrameComparison.ker_ne_bot
    {E R : Type*} [AddCommGroup E] [Module K E] [AddCommGroup R] [Module K R]
    {toField : H_dR (U.ι ≫ s) covU 3 →ₗ[K] R} {native : E →ₗ[K] R}
    (B : RationalFrameComparison res toField native)
    (z : H_dR sP covP 4) (hz : H_dR_pullback (j).hP covPU covP 4 z = 0)
    (test : H_dR s hT 3) (tr : H_dR s hT 6 →ₗ[K] K)
    (hdet : kunnethPushforward D hC hT covP 1 6 tr
      (H_dR_cup sP covP 4 3 z (H_dR_pullback (D).h₂ covP hT 3 test)) ≠ 0)
    (hpair : ∀ x, tr (H_dR_cup s hT 3 3 (B.project x) test) =
      tr (H_dR_cup s hT 3 3 x test)) : LinearMap.ker native ≠ ⊥ := by
  obtain ⟨x, hx, hp⟩ := exists_supported_pairing (hC := hC) (hT := hT) (hU := hU)
    z hz test tr hdet
  obtain ⟨v, hv⟩ := B.projected_mem (LinearMap.mem_range_self B.project x)
  refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, ?_⟩
  · change native v = 0
    rw [← B.frame_at_field, LinearMap.comp_apply, hv]
    exact B.vanishes_at_field hx
  · intro h
    apply hp
    rw [← hpair x, ← hv, h, map_zero, map_zero, LinearMap.zero_apply, map_zero]

end Projected

end CycleQ2SupportedFrame

#print axioms CycleQ2SupportedFrame.upper_relation_of_supported_filtered_class
#print axioms CycleQ2SupportedFrame.frame_ker_ne_bot_of_projected_pairing

#print axioms CycleQ2SupportedFrame.RationalFrameComparison.ker_ne_bot

#print axioms CycleQ2SupportedFrame.orderThreeAverage_pair
#print axioms CycleQ2SupportedFrame.RationalFrameComparison.ofOrderThree
