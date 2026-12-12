import Proposal.NativeModuleCech
import Proposal.NativeTwistCoordinatesLinear
import Proposal.NativeStructureTraceLinear
import Proposal.LaurentOrderedTopPrimitive

/-!
# The actual full ordered top twist row maps injectively to the native quotient

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The common Laurent chart reads every original ordered tuple section.
The explicit Laurent degree-three primitive is lifted through the original
face-coordinate equivalences. All repeated tuple indices are retained.
The evaluation on (0,1,2,3) then descends to an injective K-linear map from
actual ordered H³ to the original four-face top quotient. This is a direct
cochain comparison; no additive Ext identification is an assumption.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeOrderedTopComparison

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient)
open CycleQ2HodgeTwistTorusChart (chart nativeLaurentSections)
open CycleQ2HodgeTwistCoordinates (read read_res faceCoordinates faceCoordinates_val)
open CycleQ2HodgeTwistCech (Vertex NormalForm sections C2 C3 Top negativePart d2)
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_comp moduleRes_refl)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (k : ℤ)

private theorem tupleOpen_eq_face {q : ℕ} (α : Fin (q + 1) → Vertex) :
    opensInter (coordinateOpen φ) α = (Finset.univ.image α).inf (coordinateOpen φ) := by
  classical
  apply le_antisymm
  · apply Finset.le_inf
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact opensInter_le (coordinateOpen φ) α j
  · apply le_iInf
    intro j
    exact Finset.inf_le (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

private theorem torus_le_tuple {q : ℕ} (α : Fin (q + 1) → Vertex) :
    torus φ ≤ opensInter (coordinateOpen φ) α := le_iInf fun j => torus_le φ (α j)

private def sectionCongr {V W : (threefold φ).Opens} (e : V = W) :
    Γ(twist φ k,V) ≃+ Γ(twist φ k,W) := by
  subst W
  exact AddEquiv.refl _

private theorem sectionCongr_restrict {V W : (threefold φ).Opens} (e : V = W)
    (s : Γ(twist φ k,V)) : sectionCongr φ k e s = moduleRes (twist φ k) e.ge s := by
  subst W
  rw [moduleRes_refl]
  rfl

/-- The original native Laurent-coordinate equivalence on an actual ordered overlap. -/
def tupleCoordinates {q : ℕ} (α : Fin (q + 1) → Vertex) :
    Γ(twist φ k,opensInter (coordinateOpen φ) α) ≃+
      sections K k (Finset.univ.image α) :=
  (sectionCongr φ k (tupleOpen_eq_face φ α)).trans
    (faceCoordinates (nativeLaurentSections φ h k) (Finset.univ.image α)
      ⟨α 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0,rfl⟩⟩)

def tupleRead {q : ℕ} (α : Fin (q + 1) → Vertex) :
    Γ(twist φ k,opensInter (coordinateOpen φ) α) →+ NormalForm K :=
  read (chart φ h k) (torus_le_tuple φ α)

theorem tupleCoordinates_val {q : ℕ} (α : Fin (q + 1) → Vertex)
    (s : Γ(twist φ k,opensInter (coordinateOpen φ) α)) :
    (tupleCoordinates φ h k α s).val = tupleRead φ h k α s := by
  change read (chart φ h k) _ (sectionCongr φ k (tupleOpen_eq_face φ α) s) = _
  rw [sectionCongr_restrict]
  exact read_res (chart φ h k) _ _ s

theorem tupleRead_restrict {q r : ℕ} (α : Fin (q + 1) → Vertex) (β : Fin (r + 1) → Vertex)
    (e : opensInter (coordinateOpen φ) β ≤ opensInter (coordinateOpen φ) α)
    (s : Γ(twist φ k,opensInter (coordinateOpen φ) α)) :
    tupleRead φ h k β (moduleRes (twist φ k) e s) = tupleRead φ h k α s :=
  read_res (chart φ h k) _ e s

private theorem read_cochain_congr {q : ℕ} (c : moduleCochains φ (twist φ k) q)
    {α β : Fin (q + 1) → Vertex} (e : α = β) :
    tupleRead φ h k α (c α) = tupleRead φ h k β (c β) := by
  subst β
  rfl

/-- The published ordered Čech differential reads as its exact alternating
sum of unchanged Laurent normal forms. -/
theorem tupleRead_differential (q : ℕ) (c : moduleCochains φ (twist φ k) q)
    (α : Fin (q + 2) → Vertex) :
    tupleRead φ h k α (moduleDiff φ (twist φ k) q c α) =
      ∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        tupleRead φ h k (α ∘ j.succAbove) (c (α ∘ j.succAbove)) := by
  change (α : Fin (q + 1) → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  change tupleRead φ h k α
      (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
        moduleRes (twist φ k) (opensInter_le_face (coordinateOpen φ) α j)
          (c (α ∘ j.succAbove))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, tupleRead_restrict]

/-- The original degree-zero ordered cochain in the individual chart
Laurent coordinates, for an arbitrary integral twist. -/
def coordinates0 (c : moduleCochains φ (twist φ k) 0) :
    CycleQ2HodgeTwistCech.C0 K k := fun i =>
  ⟨tupleRead φ h k (fun _ : Fin 1 => i) (c (fun _ => i)), by
    change (α : Fin 1 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
    have hp := (tupleCoordinates φ h k (fun _ : Fin 1 => i) (c (fun _ => i))).property
    rw [tupleCoordinates_val] at hp
    simpa using hp⟩

theorem coordinates0_equal (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) (i j : Vertex) :
    (coordinates0 φ h k c i).val = (coordinates0 φ h k c j).val := by
  change (α : Fin 1 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  let α : Fin 2 → Vertex := ![i,j]
  have hz := congrArg (fun v : moduleCochains φ (twist φ k) 1 =>
    tupleRead φ h k α (v α)) hc
  change tupleRead φ h k α (moduleDiff φ (twist φ k) 0 c α) = tupleRead φ h k α 0 at hz
  have hz := (tupleRead_differential φ h k 0 c α).symm.trans
    (hz.trans (tupleRead φ h k α).map_zero)
  rw [Fin.sum_univ_two] at hz
  have face (a : Fin 2) (b : Vertex) (he : α ∘ a.succAbove = fun _ : Fin 1 => b) :
      tupleRead φ h k (α ∘ a.succAbove) (c (α ∘ a.succAbove)) =
        tupleRead φ h k (fun _ : Fin 1 => b) (c (fun _ => b)) :=
    read_cochain_congr φ h k c he
  rw [face 0 j (by funext a; fin_cases a; rfl),
    face 1 i (by funext a; fin_cases a; rfl)] at hz
  change (1 : ℤ) • (coordinates0 φ h k c j).val +
    (-1 : ℤ) • (coordinates0 φ h k c i).val = 0 at hz
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at hz
  exact (sub_eq_zero.mp hz).symm

/-- A closed actual zero-cochain has one common normal form with no poles. -/
def zeroCocycleCoordinates (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) : sections K k ∅ :=
  ⟨(coordinates0 φ h k c 0).val, by
    apply (CycleQ2HodgeTwistGlobal.mem_all_singletons _).mp
    intro i
    rw [coordinates0_equal φ h k c hc 0 i]
    exact (coordinates0 φ h k c i).property⟩

/-- The existing global-section equivalence supplies a section of the
original twist, without changing the ordered zero-cochain. -/
def zeroCocycleGlobal (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) : Γ(twist φ k,⊤) :=
  (CycleQ2HodgeTwistTorusChart.globalSections φ h k).symm
    (zeroCocycleCoordinates φ h k c hc)

theorem zeroCocycleGlobal_restrict (c : moduleCochains φ (twist φ k) 0)
    (hc : moduleDiff φ (twist φ k) 0 c = 0) (α : Fin 1 → Vertex) :
    moduleRes (twist φ k) (show opensInter (coordinateOpen φ) α ≤ ⊤ from le_top)
      (zeroCocycleGlobal φ h k c hc) = c α := by
  change (α : Fin 1 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  apply (tupleCoordinates φ h k α).injective
  apply Subtype.ext
  rw [tupleCoordinates_val, tupleCoordinates_val]
  change read (chart φ h k) (torus_le_tuple φ α)
    (moduleRes (twist φ k) le_top (zeroCocycleGlobal φ h k c hc)) = _
  refine (read_res (chart φ h k) (torus_le_tuple φ α) le_top
    (zeroCocycleGlobal φ h k c hc)).trans ?_
  have he := congrArg Subtype.val
    ((CycleQ2HodgeTwistTorusChart.globalSections φ h k).apply_symm_apply
      (zeroCocycleCoordinates φ h k c hc))
  change read (chart φ h k) le_top (zeroCocycleGlobal φ h k c hc) =
    (zeroCocycleCoordinates φ h k c hc).val at he
  rw [he]
  have hα : (fun _ : Fin 1 => α 0) = α := by funext a; fin_cases a; rfl
  have hj := coordinates0_equal φ h k c hc 0 (α 0)
  change (zeroCocycleCoordinates φ h k c hc).val =
    tupleRead φ h k (fun _ : Fin 1 => α 0) (c (fun _ => α 0)) at hj
  rwa [hα] at hj

private theorem image_three (α : Fin 3 → Vertex) :
    Finset.univ.image α = {α 0,α 1,α 2} := by
  ext i
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

private theorem image_four (α : Fin 4 → Vertex) :
    Finset.univ.image α = {α 0,α 1,α 2,α 3} := by
  ext i
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

def coordinates2 (c : moduleCochains φ (twist φ k) 2) : C2 K k := fun a b d =>
  ⟨tupleRead φ h k ![a,b,d] (c ![a,b,d]), by
    change (α : Fin 3 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
    have hp := (tupleCoordinates φ h k ![a,b,d] (c ![a,b,d])).property
    rw [tupleCoordinates_val] at hp
    have hs : Finset.univ.image (![a,b,d] : Fin 3 → Vertex) = {a,b,d} :=
      image_three ![a,b,d]
    exact hs ▸ hp⟩

def coordinates3 (c : moduleCochains φ (twist φ k) 3) : C3 K k := fun a b d f =>
  ⟨tupleRead φ h k ![a,b,d,f] (c ![a,b,d,f]), by
    change (α : Fin 4 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
    have hp := (tupleCoordinates φ h k ![a,b,d,f] (c ![a,b,d,f])).property
    rw [tupleCoordinates_val] at hp
    have hs : Finset.univ.image (![a,b,d,f] : Fin 4 → Vertex) = {a,b,d,f} :=
      image_four ![a,b,d,f]
    exact hs ▸ hp⟩

theorem coordinates3_closed (c : moduleCochains φ (twist φ k) 3)
    (hc : moduleDiff φ (twist φ k) 3 c = 0) :
    CycleQ2LaurentOrderedTopPrimitive.ClosedThree (coordinates3 φ h k c) := by
  change (α : Fin 4 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  intro a b d f g
  let α : Fin 5 → Vertex := ![a,b,d,f,g]
  have hz := congrArg (fun v : moduleCochains φ (twist φ k) 4 =>
    tupleRead φ h k α (v α)) hc
  change tupleRead φ h k α (moduleDiff φ (twist φ k) 3 c α) = tupleRead φ h k α 0 at hz
  have hz := (tupleRead_differential φ h k 3 c α).symm.trans
    (hz.trans (tupleRead φ h k α).map_zero)
  rw [Fin.sum_univ_succ, Fin.sum_univ_four] at hz
  simp only [Fin.reduceSucc] at hz
  have reduce (j : Fin 5) (r s t u : Vertex) (e : α ∘ j.succAbove = ![r,s,t,u]) :
      tupleRead φ h k (α ∘ j.succAbove) (c (α ∘ j.succAbove)) =
        tupleRead φ h k ![r,s,t,u] (c ![r,s,t,u]) :=
    read_cochain_congr φ h k c e
  rw [reduce 0 b d f g (by funext x; fin_cases x <;> rfl),
    reduce 1 a d f g (by funext x; fin_cases x <;> rfl),
    reduce 2 a b f g (by funext x; fin_cases x <;> rfl),
    reduce 3 a b d g (by funext x; fin_cases x <;> rfl),
    reduce 4 a b d f (by funext x; fin_cases x <;> rfl)] at hz
  change (1 : ℤ) • _ + ((-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _) = 0 at hz
  simpa only [coordinates3, one_zsmul, neg_one_zsmul, sub_eq_add_neg, add_assoc] using hz

theorem coordinates3_differential (c : moduleCochains φ (twist φ k) 2) :
    coordinates3 φ h k (moduleDiff φ (twist φ k) 2 c) = d2 (coordinates2 φ h k c) := by
  change (α : Fin 3 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  funext a b d f
  apply Subtype.ext
  change tupleRead φ h k ![a,b,d,f] (moduleDiff φ (twist φ k) 2 c ![a,b,d,f]) =
    tupleRead φ h k ![b,d,f] (c ![b,d,f]) - tupleRead φ h k ![a,d,f] (c ![a,d,f]) +
      tupleRead φ h k ![a,b,f] (c ![a,b,f]) - tupleRead φ h k ![a,b,d] (c ![a,b,d])
  let α : Fin 4 → Vertex := ![a,b,d,f]
  have hz := tupleRead_differential φ h k 2 c α
  rw [Fin.sum_univ_four] at hz
  have reduce (j : Fin 4) (r s t : Vertex) (e : α ∘ j.succAbove = ![r,s,t]) :
      tupleRead φ h k (α ∘ j.succAbove) (c (α ∘ j.succAbove)) =
        tupleRead φ h k ![r,s,t] (c ![r,s,t]) :=
    read_cochain_congr φ h k c e
  rw [reduce 0 b d f (by funext x; fin_cases x <;> rfl),
    reduce 1 a d f (by funext x; fin_cases x <;> rfl),
    reduce 2 a b f (by funext x; fin_cases x <;> rfl),
    reduce 3 a b d (by funext x; fin_cases x <;> rfl)] at hz
  change _ = (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ at hz
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz

theorem coordinates3_injective : Function.Injective (coordinates3 φ h k) := by
  intro c d he
  change (α : Fin 4 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c d
  funext α
  apply (tupleCoordinates φ h k α).injective
  apply Subtype.ext
  rw [tupleCoordinates_val, tupleCoordinates_val]
  have hα : ![α 0,α 1,α 2,α 3] = α := by funext j; fin_cases j <;> rfl
  have hz := congrArg (fun v : C3 K k => (v (α 0) (α 1) (α 2) (α 3)).val) he
  change tupleRead φ h k ![α 0,α 1,α 2,α 3] (c ![α 0,α 1,α 2,α 3]) =
    tupleRead φ h k ![α 0,α 1,α 2,α 3] (d ![α 0,α 1,α 2,α 3]) at hz
  rwa [hα] at hz

/-- Lift the actual finite Laurent primitive to the original triple sections. -/
def liftTwo (b : C2 K k) : moduleCochains φ (twist φ k) 2 := fun α =>
  (tupleCoordinates φ h k α).symm ⟨(b (α 0) (α 1) (α 2)).val, by
    rw [image_three]
    exact (b (α 0) (α 1) (α 2)).property⟩

theorem coordinates2_liftTwo (b : C2 K k) : coordinates2 φ h k (liftTwo φ h k b) = b := by
  funext a d f
  apply Subtype.ext
  change tupleRead φ h k ![a,d,f] ((tupleCoordinates φ h k ![a,d,f]).symm _) = _
  rw [← tupleCoordinates_val, AddEquiv.apply_symm_apply]
  rfl

def topEvaluation (c : moduleCochains φ (twist φ k) 3) : Γ(twist φ k,torus φ) :=
  moduleRes (twist φ k) (torus_le_tuple φ ![0,1,2,3]) (c ![0,1,2,3])

/-- Evaluation on the original full overlap commutes with every actual
morphism of twists, including each component of the gradient map. -/
theorem topEvaluation_moduleHom {l : ℤ} (f : twist φ k ⟶ twist φ l)
    (c : moduleCochains φ (twist φ k) 3) :
    topEvaluation φ l (moduleHomCochain φ f 3 c) =
      f.app (torus φ) (topEvaluation φ k c) :=
  CycleQ2SeedSectionSheafLocal.moduleRes_app f
    (torus_le_tuple φ ![0,1,2,3]) (c ![0,1,2,3])

/-- The exact top native coefficient used by the existing four-face quotient. -/
theorem topValue_coordinates3 (c : moduleCochains φ (twist φ k) 3) :
    CycleQ2LaurentOrderedTopPrimitive.topValue (coordinates3 φ h k c) =
      nativeTopCoordinatesLinearEquiv φ h k (topEvaluation φ k c) := by
  apply Subtype.ext
  change _ = (CycleQ2HodgeTwistCoordinates.nativeTopCoordinates
    (nativeLaurentSections φ h k) (topEvaluation φ k c)).val
  rw [← torusCoordinates_eq_nativeTopCoordinates]
  rfl

/-- A vanishing native quotient coefficient has a primitive on all actual
ordered triples, even before any comparison with sheaf cohomology. -/
theorem three_primitive (c : moduleCochains φ (twist φ k) 3)
    (hc : moduleDiff φ (twist φ k) 3 c = 0)
    (hz : nativeNegativeMap φ h k (topEvaluation φ k c) = 0) :
    ∃ b : moduleCochains φ (twist φ k) 2, moduleDiff φ (twist φ k) 2 b = c := by
  have hz' : negativePart
      (CycleQ2LaurentOrderedTopPrimitive.topValue (coordinates3 φ h k c)) = 0 := by
    rw [topValue_coordinates3]
    exact hz
  have he := CycleQ2LaurentOrderedTopPrimitive.three_primitive_of_negative_top_zero
    (coordinates3 φ h k c) (coordinates3_closed φ h k c hc) hz'
  refine ⟨liftTwo φ h k (CycleQ2LaurentOrderedTopPrimitive.contractThree (coordinates3 φ h k c)),
    coordinates3_injective φ h k ?_⟩
  rw [coordinates3_differential, coordinates2_liftTwo]
  exact he

theorem topEvaluation_boundary (b : moduleCochains φ (twist φ k) 2) :
    nativeNegativeMap φ h k (topEvaluation φ k (moduleDiff φ (twist φ k) 2 b)) = 0 := by
  have he := CycleQ2LaurentOrderedTopPrimitive.negative_top_d2 (coordinates2 φ h k b)
  rw [← coordinates3_differential, topValue_coordinates3] at he
  exact he

theorem topEvaluation_add (c d : moduleCochains φ (twist φ k) 3) :
    topEvaluation φ k (c + d) = topEvaluation φ k c + topEvaluation φ k d :=
  (moduleRes (twist φ k) (torus_le_tuple φ ![0,1,2,3])).map_add _ _

theorem topEvaluation_smul (a : K) (c : moduleCochains φ (twist φ k) 3) :
    topEvaluation φ k (a • c) = commonCoefficient φ a • topEvaluation φ k c := by
  let : Module K Γ(twist φ k,torus φ) :=
    CycleQ2SharedNativeConormalFaces.structuralModule φ (twist φ k) (torus φ)
  have hc : commonCoefficient φ a =
      CycleQ2SmoothRelativeFrames.sectionCoefficients (toBase φ) (torus φ) a := by
    exact congrArg (fun f : K →+* Γ(threefold φ,torus φ) => f a)
      (CycleQ2NativeStructureTraceLinear.commonCoefficient_eq_structural φ)
  have hs := (moduleRestriction φ (twist φ k) (torus_le_tuple φ ![0,1,2,3])).map_smul
    a (c ![0,1,2,3])
  change topEvaluation φ k (a • c) =
    CycleQ2SmoothRelativeFrames.sectionCoefficients (toBase φ) (torus φ) a • topEvaluation φ k c at hs
  rw [hc]
  exact hs

/-- Evaluation into the original native quotient, with the actual
structural K-action preserved rather than transported arbitrarily. -/
def cocyclesToNative :
    (moduleComplex φ (twist φ k)).cycles 3 →ₗ[K] NativeTopLinearQuotient φ h k where
  toFun c := (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c.val)
  map_add' c d := by
    exact (congrArg (nativeBoundarySubmodule φ h k).mkQ
      (topEvaluation_add φ k c.val d.val)).trans ((nativeBoundarySubmodule φ h k).mkQ.map_add _ _)
  map_smul' a c := by
    exact (congrArg (nativeBoundarySubmodule φ h k).mkQ
      (topEvaluation_smul φ k a c.val)).trans ((nativeBoundarySubmodule φ h k).mkQ.map_smul a _)

theorem cocyclesToNative_boundary
    (c : (moduleComplex φ (twist φ k)).cycles 3)
    (hc : c ∈ (moduleComplex φ (twist φ k)).boundariesInCycles 3) :
    cocyclesToNative φ h k c = 0 := by
  have hcb : c.val ∈ (moduleComplex φ (twist φ k)).boundaries 3 := hc
  obtain ⟨b,hb⟩ := ((moduleComplex φ (twist φ k)).mem_boundaries_succ_iff 2 c.val).mp hcb
  change (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c.val) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change nativeNegativeMap φ h k (topEvaluation φ k c.val) = 0
  rw [← hb]
  exact topEvaluation_boundary φ h k b

/-- The actual full ordered H³ maps to the original native four-face
quotient by the value of an original cocycle on (0,1,2,3). -/
def topCohomology :
    (moduleComplex φ (twist φ k)).H 3 →ₗ[K] NativeTopLinearQuotient φ h k :=
  ((moduleComplex φ (twist φ k)).boundariesInCycles 3).liftQ
    (cocyclesToNative φ h k) (fun c hc => cocyclesToNative_boundary φ h k c hc)

@[simp] theorem topCohomology_mkH (c : moduleCochains φ (twist φ k) 3)
    (hc : moduleDiff φ (twist φ k) 3 c = 0) :
    topCohomology φ h k ((moduleComplex φ (twist φ k)).mkH 3 c hc) =
      (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c) := rfl

theorem topCohomology_eq_zero (x : (moduleComplex φ (twist φ k)).H 3)
    (hx : topCohomology φ h k x = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : moduleDiff φ (twist φ k) 3 c.val = 0 := c.property
    change (nativeBoundarySubmodule φ h k).mkQ (topEvaluation φ k c.val) = 0 at hx
    have hn : nativeNegativeMap φ h k (topEvaluation φ k c.val) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨b,hb⟩ := three_primitive φ h k c.val hc hn
    change (moduleComplex φ (twist φ k)).mkH 3 c.val hc = 0
    exact ((moduleComplex φ (twist φ k)).mkH_eq_zero_iff 3 c.val hc).mpr
      (((moduleComplex φ (twist φ k)).mem_boundaries_succ_iff 2 c.val).mpr ⟨b,hb⟩)

/-- Injectivity is proved by the actual finite Laurent primitive on all
ordered triples, including repeated indices. -/
theorem topCohomology_injective : Function.Injective (topCohomology φ h k) := by
  intro x y he
  apply sub_eq_zero.mp
  apply topCohomology_eq_zero φ h k (x - y)
  rw [map_sub, he, sub_self]

include h in
/-- A finite all-negative coordinate space now bounds the actual ordered
negative-twist H³. This is not yet the character-one Jacobian bound. -/
theorem negative_hThree_finite (n : ℕ) :
    Module.Finite K ((moduleComplex φ (twist φ (-(n : ℤ)))).H 3) := by
  let _ := nativeTopLinearQuotient_finite φ h n
  exact Module.Finite.of_injective (topCohomology φ h (-(n : ℤ)))
    (topCohomology_injective φ h (-(n : ℤ)))

end CycleQ2NativeOrderedTopComparison

#print axioms CycleQ2NativeOrderedTopComparison.three_primitive
#print axioms CycleQ2NativeOrderedTopComparison.topEvaluation_boundary

#print axioms CycleQ2NativeOrderedTopComparison.topCohomology
#print axioms CycleQ2NativeOrderedTopComparison.topCohomology_injective
#print axioms CycleQ2NativeOrderedTopComparison.negative_hThree_finite
