import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Module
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
The open detecting support and the map to the function field are specified
independently, so a smaller native patch can evaluate the projected class. -/
structure RationalFrameComparison {V L E R : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup L] [Module K L]
    [AddCommGroup E] [Module K E] [AddCommGroup R] [Module K R]
    (onOpen : V →ₗ[K] L) (atField : V →ₗ[K] R) (native : E →ₗ[K] R) where
  project : V →ₗ[K] V
  frame : E →ₗ[K] V
  projected_mem : LinearMap.range project ≤ LinearMap.range frame
  vanishes_at_field : LinearMap.ker onOpen ≤ LinearMap.ker (atField.comp project)
  frame_at_field : atField.comp frame = native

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
    RationalFrameComparison onOpen (toField.comp onOpen) native where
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

/-- Pullback along a cubically trivial spatial map acts cubically trivially in cohomology. -/
theorem cohomologyPullback_cube (g : T ⟶ T) (hover : g ≫ s = s)
    (hcube : (g ≫ g) ≫ g = 𝟙 T) (n : ℤ) (x : H_dR s hT n) :
    let f := H_dR_pullback hover hT hT n
    f (f (f x)) = x := by
  have h₂ : (g ≫ g) ≫ s = s := by rw [Category.assoc, hover, hover]
  have h := H_dR_pullback_comp h₂ hover hT hT hT n
  rw [H_dR_pullback_comp hover hover hT hT hT n] at h
  have hid : H_dR_pullback (f := (g ≫ g) ≫ g) (by rw [Category.assoc, hover, h₂]) hT hT n =
      LinearMap.id := by simpa only [hcube] using H_dR_pullback_id s hT n
  rw [hid] at h
  exact (LinearMap.congr_fun h x).symm

/-- A fixed test and an invariant top-degree trace preserve their cup pairing
under the normalized sum of the three spatial pullbacks. -/
theorem averagedPullback_pair [CharZero K] (g : T ⟶ T) (hover : g ≫ s = s)
    (test : H_dR s hT 3) (tr : H_dR s hT 6 →ₗ[K] K)
    (htest : H_dR_pullback hover hT hT 3 test = test)
    (htr : tr.comp (H_dR_pullback hover hT hT 6) = tr) (x : H_dR s hT 3) :
    tr (H_dR_cup s hT 3 3 (orderThreeAverage (H_dR_pullback hover hT hT 3) x) test) =
      tr (H_dR_cup s hT 3 3 x test) := by
  let pair := tr.comp ((H_dR_cup s hT 3 3).flip test)
  apply orderThreeAverage_pair (H_dR_pullback hover hT hT 3) pair _ x
  ext y
  have h : H_dR_pullback hover hT hT 6 (H_dR_cup s hT 3 3 y test) =
      H_dR_cup s hT 3 3 (H_dR_pullback hover hT hT 3 y) (H_dR_pullback hover hT hT 3 test) :=
    H_dR_pullback_cup s hover hT hT 3 3 y test
  rw [htest] at h
  exact (congrArg tr h.symm).trans (LinearMap.congr_fun htr (H_dR_cup s hT 3 3 y test))

/-- A translate of a class vanishing on U vanishes on every W mapping into U. -/
theorem pullback_zero_on_subopen (g : T ⟶ T) (hover : g ≫ s = s)
    (U W : T.Opens) (hin : W ≤ g ⁻¹ᵁ U)
    (coverU : Nonempty (FinAffineCover U.toScheme)) (covW : Nonempty (FinAffineCover W.toScheme))
    (n : ℤ) (x : H_dR s hT n)
    (hx : H_dR_pullback (f := U.ι) (sY := s) rfl coverU hT n x = 0) :
    H_dR_pullback (f := W.ι) (sY := s) rfl covW hT n (H_dR_pullback hover hT hT n x) = 0 := by
  let k := T.homOfLE hin ≫ g ∣_ U
  have hι : k ≫ U.ι = W.ι ≫ g := by
    simp only [k, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
  have hb : k ≫ U.ι ≫ s = W.ι ≫ s := by rw [← Category.assoc, hι, Category.assoc, hover]
  have heq : (H_dR_pullback (f := W.ι) (sY := s) rfl covW hT n).comp
      (H_dR_pullback hover hT hT n) =
      (H_dR_pullback (f := k) hb covW coverU n).comp
        (H_dR_pullback (f := U.ι) (sY := s) rfl coverU hT n) := by
    rw [← H_dR_pullback_comp (f := W.ι) rfl hover covW hT hT n,
      ← H_dR_pullback_comp (g := U.ι) hb rfl covW coverU hT n]
    simp only [hι]
  have h := LinearMap.congr_fun heq x
  simpa only [LinearMap.comp_apply, hx, map_zero] using h

/-- An averaged class vanishes on a smaller affine patch contained in all
three inverse translates of an open on which the original class vanishes. -/
theorem averagedPullback_zero_on_subopen (g : T ⟶ T) (hover : g ≫ s = s)
    (U W : T.Opens) (h₀ : W ≤ U) (h₁ : W ≤ g ⁻¹ᵁ U) (h₂ : W ≤ (g ≫ g) ⁻¹ᵁ U)
    (coverU : Nonempty (FinAffineCover U.toScheme)) (covW : Nonempty (FinAffineCover W.toScheme))
    (n : ℤ) (x : H_dR s hT n)
    (hx : H_dR_pullback (f := U.ι) (sY := s) rfl coverU hT n x = 0) :
    H_dR_pullback (f := W.ι) (sY := s) rfl covW hT n
      (orderThreeAverage (H_dR_pullback hover hT hT n) x) = 0 := by
  let r := H_dR_pullback (f := W.ι) (sY := s) rfl covW hT n
  let a := H_dR_pullback hover hT hT n
  have hid : W ≤ (𝟙 T) ⁻¹ᵁ U := by simpa using h₀
  have hzero : r x = 0 := by
    simpa only [H_dR_pullback_id, LinearMap.id_coe, id_eq] using
      pullback_zero_on_subopen s hT (𝟙 T) (Category.id_comp s) U W hid coverU covW n x hx
  have hone : r (a x) = 0 := pullback_zero_on_subopen s hT g hover U W h₁ coverU covW n x hx
  have hdouble : (g ≫ g) ≫ s = s := by rw [Category.assoc, hover, hover]
  have htwo := pullback_zero_on_subopen s hT (g ≫ g) hdouble U W h₂ coverU covW n x hx
  rw [H_dR_pullback_comp hover hover hT hT hT n, LinearMap.comp_apply] at htwo
  change r ((3 : K)⁻¹ • (x + a x + a (a x))) = 0
  rw [map_smul, map_add, map_add, hzero, hone, htwo, add_zero, add_zero, smul_zero]

/-- Build the rational comparison by evaluating on a common subopen of the
three inverse translates. The two open restrictions can have different targets. -/
noncomputable def RationalFrameComparison.ofOpenOrbit {E R : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup R] [Module K R] (g : T ⟶ T) (hover : g ≫ s = s)
    (hcube : (g ≫ g) ≫ g = 𝟙 T) (W : T.Opens)
    (h₀ : W ≤ U) (h₁ : W ≤ g ⁻¹ᵁ U) (h₂ : W ≤ (g ≫ g) ⁻¹ᵁ U)
    (covW : Nonempty (FinAffineCover W.toScheme))
    (toField : H_dR (W.ι ≫ s) covW 3 →ₗ[K] R) (native : E →ₗ[K] R)
    (frame : E →ₗ[K] H_dR s hT 3)
    (hspan : ∀ x, H_dR_pullback hover hT hT 3 x = x → x ∈ LinearMap.range frame)
    (hframe : (toField.comp (H_dR_pullback (f := W.ι) (sY := s) rfl covW hT 3)).comp frame = native) :
    RationalFrameComparison res (toField.comp (H_dR_pullback (f := W.ι) (sY := s) rfl covW hT 3)) native where
  project := orderThreeAverage (H_dR_pullback hover hT hT 3)
  frame := frame
  projected_mem := by
    rintro _ ⟨x, rfl⟩
    apply hspan
    let a := H_dR_pullback hover hT hT 3
    change a ((3 : K)⁻¹ • (x + a x + a (a x))) = (3 : K)⁻¹ • (x + a x + a (a x))
    rw [map_smul, map_add, map_add, cohomologyPullback_cube s hT g hover hcube 3 x]
    congr 1
    abel
  vanishes_at_field := by
    intro x hx
    change toField (H_dR_pullback (f := W.ι) (sY := s) rfl covW hT 3
      (orderThreeAverage (H_dR_pullback hover hT hT 3) x)) = 0
    rw [averagedPullback_zero_on_subopen s hT g hover U W h₀ h₁ h₂ covU covW 3 x hx, map_zero]
  frame_at_field := hframe

/-- A nonzero pairing of the actual graph class detects one supported spatial
class. If the test pairing survives projection, lifting this single projected
class supplies a nonzero vector of the native function-field kernel. -/
theorem RationalFrameComparison.ker_ne_bot
    {E R : Type*} [AddCommGroup E] [Module K E] [AddCommGroup R] [Module K R]
    {atField : H_dR s hT 3 →ₗ[K] R} {native : E →ₗ[K] R}
    (B : RationalFrameComparison res atField native)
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

#print axioms CycleQ2SupportedFrame.RationalFrameComparison.ofOpenOrbit

namespace CycleQ2SupportedFrame

open scoped TensorProduct

section

variable {k V W S R : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup S] [Module k S]
    [AddCommGroup R] [Module k R]

/-- The transpose of restriction, identified with extension from compact supports
by the pairing, vanishes on a disjoint surface. A single class detected there
therefore forces a kernel on ordinary restriction. -/
theorem restriction_kernel_of_disjoint_pullback (res : V →ₗ[k] W)
    (pair : V ≃ₗ[k] Module.Dual k V) (pull : V →ₗ[k] S)
    (hdisjoint : ∀ l : Module.Dual k W, pull (pair.symm (res.dualMap l)) = 0)
    (test : V) (hdet : pull test ≠ 0) :
    LinearMap.ker res ≠ ⊥ := by
  intro hinj
  obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective
    (LinearMap.ker_eq_bot.mp hinj) (pair test)
  exact hdet (by simpa only [hl, LinearEquiv.symm_apply_apply] using hdisjoint l)

/-- Every column has a lift to the invariant space. A nonzero boundary
pullback then suffices even when no frame coordinates of a supported class
are known. The final evaluation may pass from the open to the function field. -/
theorem frame_kernel_of_disjoint_pullback [Module.Finite k V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : (ι → k) →ₗ[k] R) (res : V →ₗ[k] W) (toField : W →ₗ[k] R)
    (pair : V ≃ₗ[k] Module.Dual k V) (pull : V →ₗ[k] S)
    (hdisjoint : ∀ l : Module.Dual k W, pull (pair.symm (res.dualMap l)) = 0)
    (test : V) (hdet : pull test ≠ 0)
    (hdim : Module.finrank k V ≤ Fintype.card ι)
    (hlifts : ∀ i, frame (Pi.single i 1) ∈ LinearMap.range (toField.comp res)) :
    LinearMap.ker frame ≠ ⊥ := by
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp
    (restriction_kernel_of_disjoint_pullback res pair pull hdisjoint test hdet)
  apply ker_ne_bot_of_supported_columns frame (toField.comp res) hdim _ hlifts
  exact ⟨v, hne, by rw [LinearMap.comp_apply, show res v = 0 from hv, map_zero]⟩

end

/-- On a relative curve chart take Z to be the cocycles and B their coboundaries.
A nonzero marked evaluation survives coefficient extension if their quotient
is flat. The evaluation only has to annihilate the boundaries. -/
theorem generic_class_ne_zero_of_marked_evaluation
    {R K Z A : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
    [AddCommGroup Z] [Module R Z] [AddCommGroup A]
    (B : Submodule R Z) [Module.Flat R (Z ⧸ B)] (ev : Z →+ A)
    (hB : ∀ z ∈ B, ev z = 0) (z : Z) (hz : ev z ≠ 0) :
    (1 : K) ⊗ₜ[R] (B.mkQ z) ≠ 0 := by
  intro h
  have hq : B.mkQ z = 0 := Module.Flat.tensorProduct_mk_injective R (Z ⧸ B) K
    (by simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using h :
      TensorProduct.mk R K (Z ⧸ B) 1 (B.mkQ z) = TensorProduct.mk R K (Z ⧸ B) 1 0)
  exact hz (hB z ((Submodule.Quotient.mk_eq_zero B).mp hq))

/-- The boundary pullback specializes through a flat relative cohomology module.
Together with duality for a disjoint open this detects a relation using only
the evaluation of the relative cocycle at the marked fiber. -/
theorem frame_kernel_of_marked_surface
    {R k K Z A V W S L : Type*} [CommRing R] [Field k] [Field K] [Algebra R K] [FaithfulSMul R K]
    [AddCommGroup Z] [Module R Z] [AddCommGroup A]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [AddCommGroup S] [Module k S]
    [AddCommGroup L] [Module k L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : (ι → k) →ₗ[k] L) (res : V →ₗ[k] W) (toField : W →ₗ[k] L)
    (pair : V ≃ₗ[k] Module.Dual k V) (pull : V →ₗ[k] S)
    (hdisjoint : ∀ l : Module.Dual k W, pull (pair.symm (res.dualMap l)) = 0)
    (test : V) (B : Submodule R Z) [Module.Flat R (Z ⧸ B)] (z : Z)
    (ev : Z →+ A) (hB : ∀ b ∈ B, ev b = 0) (hz : ev z ≠ 0)
    (F : Submodule k S) (hF : pull test ∈ F)
    (compare : F →+ K ⊗[R] (Z ⧸ B)) (hcompare : compare ⟨pull test, hF⟩ = 1 ⊗ₜ[R] B.mkQ z)
    (hdim : Module.finrank k V ≤ Fintype.card ι)
    (hlifts : ∀ i, frame (Pi.single i 1) ∈ LinearMap.range (toField.comp res)) :
    LinearMap.ker frame ≠ ⊥ := by
  apply frame_kernel_of_disjoint_pullback frame res toField pair pull hdisjoint test _ hdim hlifts
  intro h
  have hzero : (⟨pull test, hF⟩ : F) = 0 := Subtype.ext h
  exact generic_class_ne_zero_of_marked_evaluation B ev hB z hz (by
    simpa only [hzero, map_zero] using hcompare.symm)

/-- The two nonidentity Lefschetz traces determine the whole invariant
dimension without constructing a Jacobian basis. -/
theorem orderThree_fixed_finrank {k : Type} {V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (g : V →ₗ[k] V)
    (h3 : ∀ x, g (g (g x)) = x) :
    (Module.finrank k (LinearMap.ker (g - LinearMap.id)) : k) =
      (3 : k)⁻¹ * ((Module.finrank k V : k) + LinearMap.trace k V g + LinearMap.trace k V (g.comp g)) := by
  have hp : LinearMap.IsProj (LinearMap.ker (g - LinearMap.id)) (orderThreeAverage g) := by
    constructor
    · intro x
      change g ((3 : k)⁻¹ • (x + g x + g (g x))) - (3 : k)⁻¹ • (x + g x + g (g x)) = 0
      rw [map_smul, map_add, map_add, h3]
      abel_nf
    · intro x hx
      have hf : g x = x := sub_eq_zero.mp (show g x - x = 0 from hx)
      change (3 : k)⁻¹ • (x + g x + g (g x)) = x
      simp only [hf]
      have hsum : x + x + x = (3 : k) • x := by module
      rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [← hp.trace]
  simp only [orderThreeAverage, map_smul, map_add, LinearMap.trace_id, smul_eq_mul]

theorem weighted_sextic_fixed_finrank {k : Type} {V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (g : V →ₗ[k] V)
    (h3 : ∀ x, g (g (g x)) = x) (hV : Module.finrank k V = 208)
    (hg : LinearMap.trace k V g = -5) (hgg : LinearMap.trace k V (g.comp g) = -5) :
    Module.finrank k (LinearMap.ker (g - LinearMap.id)) = 66 := by
  have h := orderThree_fixed_finrank g h3
  rw [hV, hg, hgg] at h
  norm_num at h
  exact_mod_cast h

end CycleQ2SupportedFrame

#print axioms CycleQ2SupportedFrame.frame_kernel_of_marked_surface
#print axioms CycleQ2SupportedFrame.weighted_sextic_fixed_finrank
