import HodgeComputer.Constructions.CechDeRham.RegularImmersionCharts
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import HodgeComputer.Constructions.CechDeRham.CechRefinement

/-!
# Changing the two equations of a regular immersion

For two pairs cutting out the same subscheme we construct the correction
terms comparing their conormal wedges. No global invertibility of the
transition determinant is needed. On the complement these correction
terms will be the vertex terms of a Čech coboundary.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open Module HodgeComputer.CechDeRham KaehlerDifferential

universe u
variable {A : Type u} [CommRing A]

section Alternating

variable {M : Type u} [AddCommGroup M] [Module A M]

private def wedge (A : Type u) [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]
    (x y : M) : ⋀[A]^2 M :=
  exteriorPower.ιMulti A 2 ![x, y]

private theorem wedge_swap (x y : M) : wedge A x y = -wedge A y x := by
  have h := (exteriorPower.ιMulti A 2).map_swap ![y, x] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

private theorem wedge_self (x : M) : wedge A x x = 0 :=
  (exteriorPower.ιMulti A 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private theorem wedge_add (x y z : M) :
    wedge A (x + y) z = wedge A x z + wedge A y z := by
  have h := map_add (exteriorPower.ιMulti (M := M) A 2).curryLeft x y
  exact congrArg (fun g : M [⋀^Fin 1]→ₗ[A] (⋀[A]^2 M) => g ![z]) h

private theorem wedge_smul (x y : M) (a : A) :
    wedge A (a • x) y = a • wedge A x y := by
  have h := map_smul (exteriorPower.ιMulti (M := M) A 2).curryLeft a x
  exact congrArg (fun g : M [⋀^Fin 1]→ₗ[A] (⋀[A]^2 M) => g ![y]) h

private theorem wedge_add_right (x y z : M) :
    wedge A x (y + z) = wedge A x y + wedge A x z := by
  rw [wedge_swap, wedge_add, neg_add, ← wedge_swap, ← wedge_swap]

private theorem wedge_smul_right (x y : M) (a : A) :
    wedge A x (a • y) = a • wedge A x y := by
  rw [wedge_swap, wedge_smul, wedge_swap y x]
  module

private theorem wedge_det (x y : M) (a b c d : A) :
    wedge A (a • x + b • y) (c • x + d • y) = (a * d - b * c) • wedge A x y := by
  simp only [wedge_add, wedge_add_right, wedge_smul, wedge_smul_right, wedge_self,
    wedge_swap y x, smul_zero, zero_add, add_zero]
  module

end Alternating

variable (K : Type u) [CommRing K] [Algebra K A]

/-- The conormal numerator of the ordered pair. -/
def numerator (t : Fin 2 → A) : deRhamModule K A 2 :=
  wedge A (D K A (t 0)) (D K A (t 1))

theorem numerator_map {B : Type u} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (t : Fin 2 → A) :
    deRhamMap f 2 (numerator K t) = numerator K (f ∘ t) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A 2 ![D K A (t 0), D K A (t 1)]) =
    ExteriorAlgebra.ιMulti B 2 ![D K B (f (t 0)), D K B (f (t 1))]
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    map_mul, map_one, deRhamAlgMap_ι]
  change ExteriorAlgebra.ι B (kaehlerMap f (D K A (t 0))) *
      (ExteriorAlgebra.ι B (kaehlerMap f (D K A (t 1))) * 1) = _
  rw [kaehlerMap_D, kaehlerMap_D]
  rfl

private theorem numerator_expand (t u : Fin 2 → A) (M : Matrix (Fin 2) (Fin 2) A)
    (hM : M.mulVec t = u) :
    ∃ P Q : deRhamModule K A 2,
      numerator K u = M.det • numerator K t + t 0 • P + t 1 • Q := by
  let v := M 0 0 • D K A (t 0) + M 0 1 • D K A (t 1)
  let w := M 1 0 • D K A (t 0) + M 1 1 • D K A (t 1)
  have hd (i : Fin 2) : D K A (u i) =
      (M i 0 • D K A (t 0) + M i 1 • D K A (t 1)) +
        t 0 • D K A (M i 0) + t 1 • D K A (M i 1) := by
    rw [← hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add,
      Derivation.leibniz, Derivation.leibniz]
    abel
  refine ⟨wedge A (D K A (M 0 0)) (D K A (u 1)) + wedge A v (D K A (M 1 0)),
    wedge A (D K A (M 0 1)) (D K A (u 1)) + wedge A v (D K A (M 1 1)), ?_⟩
  have h : wedge A v (D K A (u 1)) =
      M.det • numerator K t + t 0 • wedge A v (D K A (M 1 0)) +
        t 1 • wedge A v (D K A (M 1 1)) := by
    rw [hd 1, wedge_add_right, wedge_add_right, wedge_smul_right, wedge_smul_right,
      show wedge A v w = M.det • numerator K t by
        rw [Matrix.det_fin_two]; exact wedge_det _ _ _ _ _ _]
  change wedge A (D K A (u 0)) (D K A (u 1)) = _
  rw [hd 0, wedge_add, wedge_add, wedge_smul, wedge_smul,
    show wedge A v (D K A (u 1)) = _ from h, smul_add, smul_add]
  abel

/-- The difference of the numerators after changing generators lies in the
new ideal times the two-forms, with both coefficients exhibited. -/
theorem numerator_transition (t u : Fin 2 → A)
    (hs : Ideal.span (Set.range t) = Ideal.span (Set.range u)) :
    ∃ (M : Matrix (Fin 2) (Fin 2) A) (P Q : deRhamModule K A 2),
      M.mulVec t = u ∧ numerator K u = M.det • numerator K t + u 0 • P + u 1 • Q := by
  obtain ⟨M, hM⟩ := exists_transitionMatrix_of_span_eq u t hs.symm
  obtain ⟨N, hN⟩ := exists_transitionMatrix_of_span_eq t u hs
  obtain ⟨P, Q, h⟩ := numerator_expand K t u M hM
  refine ⟨M, N 0 0 • P + N 1 0 • Q, N 0 1 • P + N 1 1 • Q, hM, ?_⟩
  have ht (i : Fin 2) : t i = N i 0 * u 0 + N i 1 * u 1 := by
    rw [← hN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h, ht 0, ht 1]
  module

section Determinant
variable {K}

def area (x y : Fin 2 → A) : A := x 0 * y 1 - x 1 * y 0

def Splits (t x : Fin 2 → A) : Prop := x 0 * t 0 + x 1 * t 1 = 1

theorem area_add {t x y z : Fin 2 → A}
    (hx : Splits t x) (hy : Splits t y) (hz : Splits t z) :
    area x y + area y z = area x z := by
  unfold Splits at hx hy hz
  calc
    _ = area x y * (z 0 * t 0 + z 1 * t 1) +
        area y z * (x 0 * t 0 + x 1 * t 1) := by rw [hz, hx, mul_one, mul_one]
    _ = area x z * (y 0 * t 0 + y 1 * t 1) := by unfold area; ring
    _ = _ := by rw [hy, mul_one]

def transport (M : Matrix (Fin 2) (Fin 2) A) (x : Fin 2 → A) : Fin 2 → A :=
  fun i => x 0 * M 0 i + x 1 * M 1 i

theorem transport_splits {t u x : Fin 2 → A} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : M.mulVec t = u) (hx : Splits u x) : Splits t (transport M x) := by
  unfold Splits transport
  unfold Splits at hx
  simp only [← hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx
  rw [← hx]
  ring

theorem area_transport (M : Matrix (Fin 2) (Fin 2) A) (x y : Fin 2 → A) :
    area (transport M x) (transport M y) = area x y * M.det := by
  unfold area transport
  rw [Matrix.det_fin_two]
  ring

/-- Coefficients of the trivialization on the `i`th principal open. -/
def principal (i : Fin 2) (x : Aˣ) : Fin 2 → A :=
  fun j => if i = j then (↑x⁻¹ : A) else 0

theorem principal_splits {t : Fin 2 → A} {i : Fin 2} {x : Aˣ}
    (hx : (x : A) = t i) : Splits t (principal i x) := by
  fin_cases i <;> simp [Splits, principal] <;> exact hx

/-- The determinant edge on principal opens is the ordered logarithmic edge
used by the public regular immersion constructor, including repeated indices. -/
theorem principal_log (t : Fin 2 → A) (i : Fin 2 → Fin 2) (v : Fin 2 → Aˣ)
    (hv : ∀ a, (v a : A) = t (i a)) :
    regularImmersionTheta (K := K) v =
      area (principal (i 0) (v 0)) (principal (i 1) (v 1)) • numerator K t := by
  rw [regularImmersionTheta_eq, Fin.prod_univ_two]
  have e : (fun a => D K A (v a : A)) = ![D K A (t (i 0)), D K A (t (i 1))] := by
    funext a; rw [hv]; fin_cases a <;> rfl
  rw [e]
  change _ • wedge A (D K A (t (i 0))) (D K A (t (i 1))) = _
  generalize i 0 = a
  generalize i 1 = b
  fin_cases a <;> fin_cases b <;> simp [area, principal, numerator, wedge_self]
  rw [wedge_swap]
  module

/-- Vertex correction for an error in the ideal of the second pair. -/
def correction (P Q : deRhamModule K A 2) (x : Fin 2 → A) : deRhamModule K A 2 :=
  x 1 • P - x 0 • Q

theorem correction_diff {u x y : Fin 2 → A} (hx : Splits u x) (hy : Splits u y)
    (P Q : deRhamModule K A 2) :
    correction P Q y - correction P Q x =
      area x y • (u 0 • P + u 1 • Q) := by
  unfold Splits at hx hy
  have h₀ : area x y * u 0 = y 1 - x 1 := by
    calc
      _ = y 1 * (x 0 * u 0 + x 1 * u 1) - x 1 * (y 0 * u 0 + y 1 * u 1) := by
        unfold area; ring
      _ = _ := by rw [hx, hy, mul_one, mul_one]
  have h₁ : area x y * u 1 = x 0 - y 0 := by
    calc
      _ = x 0 * (y 0 * u 0 + y 1 * u 1) - y 0 * (x 0 * u 0 + x 1 * u 1) := by
        unfold area; ring
      _ = _ := by rw [hx, hy, mul_one, mul_one]
  rw [smul_add, smul_smul, smul_smul, h₀, h₁]
  unfold correction
  module

/-- The two-form joining a choice of local splitting of each pair. -/
def bridge (M : Matrix (Fin 2) (Fin 2) A) (Ω P Q : deRhamModule K A 2)
    (x y : Fin 2 → A) : deRhamModule K A 2 :=
  area x (transport M y) • Ω + correction P Q y

theorem bridge_diff {t u x x' y y' : Fin 2 → A} {M : Matrix (Fin 2) (Fin 2) A}
    {Ω Ψ P Q : deRhamModule K A 2} (hM : M.mulVec t = u)
    (hΨ : Ψ = M.det • Ω + u 0 • P + u 1 • Q)
    (hx : Splits t x) (hx' : Splits t x') (hy : Splits u y) (hy' : Splits u y') :
    bridge M Ω P Q x' y' - bridge M Ω P Q x y = area y y' • Ψ - area x x' • Ω := by
  have ea : area x' (transport M y') =
      area x (transport M y) + area y y' * M.det - area x x' := by
    rw [← area_transport, area_add hx (transport_splits hM hy) (transport_splits hM hy'),
      ← area_add hx hx' (transport_splits hM hy')]
    abel
  unfold bridge
  rw [ea, add_sub_add_comm, correction_diff hy hy', hΨ]
  module

variable {B : Type u} [CommRing B] [Algebra K B]

theorem map_principal (f : A →ₐ[K] B) (i : Fin 2) (x : Aˣ) :
    f ∘ principal i x = principal i (Units.map f.toMonoidHom x) := by
  funext j
  by_cases h : i = j
  · simp only [Function.comp_apply, principal, ite_eq_left h]
    rfl
  · simp only [Function.comp_apply, principal, ite_eq_right h, map_zero]

theorem bridge_map (f : A →ₐ[K] B) (M : Matrix (Fin 2) (Fin 2) A)
    (Ω P Q : deRhamModule K A 2) (x y : Fin 2 → A) :
    deRhamMap f 2 (bridge M Ω P Q x y) =
      bridge (M.map f) (deRhamMap f 2 Ω) (deRhamMap f 2 P) (deRhamMap f 2 Q)
        (f ∘ x) (f ∘ y) := by
  simp only [bridge, area, transport, correction, map_add, map_sub, deRhamMap_smul,
    map_mul, Matrix.map_apply, Function.comp_apply]

end Determinant

/-- A transition matrix with the two corrections needed before localization. -/
structure Transition (t u : Fin 2 → A) where
  M : Matrix (Fin 2) (Fin 2) A
  P : deRhamModule K A 2
  Q : deRhamModule K A 2
  equations : M.mulVec t = u
  forms : numerator K u = M.det • numerator K t + u 0 • P + u 1 • Q

namespace Transition

variable {K} {t u : Fin 2 → A}

theorem nonempty_of_span_eq (hs : Ideal.span (Set.range t) = Ideal.span (Set.range u)) :
    Nonempty (Transition K t u) := by
  obtain ⟨M, P, Q, he, hf⟩ := numerator_transition K t u hs
  exact ⟨⟨M, P, Q, he, hf⟩⟩

variable (T : Transition K t u) {B : Type u} [CommRing B] [Algebra K B]

def map (f : A →ₐ[K] B) : Transition K (f ∘ t) (f ∘ u) where
  M := T.M.map f
  P := deRhamMap f 2 T.P
  Q := deRhamMap f 2 T.Q
  equations := by
    funext i
    have h := congrArg f (congrFun T.equations i)
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, Matrix.map_apply,
      Function.comp_apply] using h
  forms := by
    have h := congrArg (deRhamMap f 2) T.forms
    simpa only [map_add, deRhamMap_smul, numerator_map, Matrix.det_fin_two, map_sub, map_mul,
      Matrix.map_apply, Function.comp_apply] using h

/-- The mixed edge on a double intersection of the two principal covers. -/
def edge (i j : Fin 2) (x y : Aˣ) : deRhamModule K A 2 :=
  bridge T.M (numerator K t) T.P T.Q (principal i x) (principal j y)

theorem map_edge (f : A →ₐ[K] B) (i j : Fin 2) (x y : Aˣ) :
    deRhamMap f 2 (T.edge i j x y) =
      (T.map f).edge i j (Units.map f.toMonoidHom x) (Units.map f.toMonoidHom y) := by
  unfold edge
  rw [bridge_map, numerator_map, map_principal, map_principal]
  rfl

theorem map_edge_comp {C : Type u} [CommRing C] [Algebra K C]
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) (i j : Fin 2) (x y : Bˣ) :
    deRhamMap g 2 ((T.map f).edge i j x y) =
      (T.map (g.comp f)).edge i j (Units.map g.toMonoidHom x) (Units.map g.toMonoidHom y) := by
  rw [map_edge]
  unfold edge
  simp only [map, deRhamMap_comp_apply]
  rfl

/-- The difference of the mixed edges is precisely the difference of the
two *normalized* logarithmic wedges, with no exact form added. -/
theorem edge_diff (i j : Fin 2 → Fin 2) (x y : Fin 2 → Aˣ)
    (hx : ∀ a, (x a : A) = t (i a)) (hy : ∀ a, (y a : A) = u (j a)) :
    T.edge (i 1) (j 1) (x 1) (y 1) - T.edge (i 0) (j 0) (x 0) (y 0) =
      regularImmersionTheta (K := K) y - regularImmersionTheta (K := K) x := by
  rw [principal_log u j y hy, principal_log t i x hx]
  exact bridge_diff T.equations T.forms (principal_splits (hx 0)) (principal_splits (hx 1))
    (principal_splits (hy 0)) (principal_splits (hy 1))

end Transition
end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.numerator_transition
#print axioms CycleQ2IncidenceSupported.Transition.edge_diff

/-!
## Coherent overlap of the normalized immersion symbols

The determinant comparison gives an explicit two-form on every chart of a
common refinement of two principal covers. Its Čech differential is the
difference of their logarithmic symbols. In particular the equality already
holds in coherent Čech cohomology on the complement.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

universe v
variable {K : Type v} [Field K] {X Y : Scheme.{v}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j] (hj : j ≫ sX = sY)
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (t u : Fin 2 → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (hu : basicOpenSup sX u = j.opensRange) {V : FinAffineCover Y}
    (ρ : Refinement (regularImmersionPairCover hTop t ht) V)
    (σ : Refinement (regularImmersionPairCover hTop u hu) V)

local notation "f" => secPullback hj (le_preimage_top j ⊤)
local notation "R" => regularImmersionPairCover hTop t ht
local notation "S" => regularImmersionPairCover hTop u hu

/-- The ordered two-form edge on the complement used by
`localRegularImmersionClassOn`. -/
def symbol [CharZero K] : ClosedCech sY (R) 2 1 :=
  closedLogarithmicCech sY (R) (regularImmersionPairGenerators hj t)
    (regularImmersionPairGenerators_isUnit hj hTop t ht) 1 le_rfl

def refinedUnit {q : ℕ} (α : Fin (q + 1) → Fin V.m) (a : Fin (q + 1)) :
    (Sec sY (V.inter α))ˣ :=
  Units.map (secRes sY (ρ.inter_le α)).toMonoidHom
    (logarithmicCechUnit sY (R) (regularImmersionPairGenerators hj t)
      (regularImmersionPairGenerators_isUnit hj hTop t ht) (ρ.index ∘ α) a)

theorem refinedUnit_val {q : ℕ} (α : Fin (q + 1) → Fin V.m) (a : Fin (q + 1)) :
    (refinedUnit hj hTop t ht ρ α a : Sec sY (V.inter α)) =
      secRes sY (le_top : V.inter α ≤ ⊤) ((f) (t (ρ.index (α a)))) := by
  change secRes sY (ρ.inter_le α)
    (logarithmicCechUnit sY (R) (regularImmersionPairGenerators hj t)
      (regularImmersionPairGenerators_isUnit hj hTop t ht) (ρ.index ∘ α) a : Sec sY _) = _
  erw [logarithmicCechUnit_val]
  exact AlgHom.congr_fun (secRes_comp sY _ _) _

theorem refinedUnit_res {q r : ℕ} (α : Fin (q + 1) → Fin V.m)
    (β : Fin (r + 1) → Fin V.m) (h : V.inter β ≤ V.inter α)
    (a : Fin (q + 1)) (b : Fin (r + 1)) (e : α a = β b) :
    Units.map (secRes sY h).toMonoidHom (refinedUnit hj hTop t ht ρ α a) =
      refinedUnit hj hTop t ht ρ β b := by
  apply Units.ext
  change secRes sY h (refinedUnit hj hTop t ht ρ α a : Sec sY _) = _
  rw [refinedUnit_val, refinedUnit_val, e]
  exact AlgHom.congr_fun (secRes_comp sY _ _) _

theorem symbol_refine [CharZero K] (α : Fin 2 → Fin V.m) :
    ρ.cochainMap 2 1 (symbol hj hTop t ht).val α =
      regularImmersionTheta (K := K) (refinedUnit hj hTop t ht ρ α) :=
  regularImmersionTheta_map (secRes sY (ρ.inter_le α)) _

variable (T : Transition K t u)

def comparisonVertex {q : ℕ} (α : Fin (q + 1) → Fin V.m) (a : Fin (q + 1)) :
    deRhamSec sY (V.inter α) 2 :=
  ((T.map (f)).map (secRes sY (le_top : V.inter α ≤ ⊤))).edge
    (ρ.index (α a)) (σ.index (α a))
    (refinedUnit hj hTop t ht ρ α a) (refinedUnit hj hTop u hu σ α a)

theorem comparisonVertex_res {q r : ℕ} (α : Fin (q + 1) → Fin V.m)
    (β : Fin (r + 1) → Fin V.m) (h : V.inter β ≤ V.inter α)
    (a : Fin (q + 1)) (b : Fin (r + 1)) (e : α a = β b) :
    deRhamSecRes sY h 2 (comparisonVertex hj hTop t u ht hu ρ σ T α a) =
      comparisonVertex hj hTop t u ht hu ρ σ T β b := by
  unfold comparisonVertex deRhamSecRes
  erw [Transition.map_edge_comp, secRes_comp, refinedUnit_res hj hTop t ht ρ α β h a b e,
    refinedUnit_res hj hTop u hu σ α β h a b e, e]

/-- The comparison can be read on any common subdivision, including one
on which a principal open occurs more than once. -/
def comparison : cechObj sY V.open_ 2 0 :=
  fun α => comparisonVertex hj hTop t u ht hu ρ σ T α 0

theorem comparison_diff [CharZero K] :
    cechDiff sY V.open_ 2 0 (comparison hj hTop t u ht hu ρ σ T) =
      σ.cochainMap 2 1 (symbol hj hTop u hu).val -
      ρ.cochainMap 2 1 (symbol hj hTop t ht).val := by
  funext α
  change (∑ a : Fin 2, (-1 : ℤ)^a.val • deRhamSecRes sY
      (opensInter_le_face V.open_ α a) 2
      (comparisonVertex hj hTop t u ht hu ρ σ T (α ∘ a.succAbove) 0)) =
    σ.cochainMap 2 1 (symbol hj hTop u hu).val α -
    ρ.cochainMap 2 1 (symbol hj hTop t ht).val α
  erw [Fin.sum_univ_two, comparisonVertex_res hj hTop t u ht hu ρ σ T (α ∘ (0 : Fin 2).succAbove) α _ 0 1 rfl,
    comparisonVertex_res hj hTop t u ht hu ρ σ T (α ∘ (1 : Fin 2).succAbove) α _ 0 0 rfl, symbol_refine, symbol_refine]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
  exact ((T.map (f)).map (secRes sY (le_top : V.inter α ≤ ⊤))).edge_diff
    (ρ.index ∘ α) (σ.index ∘ α) _ _
    (refinedUnit_val hj hTop t ht ρ α) (refinedUnit_val hj hTop u hu σ α)

theorem symbol_eq_of_sameIdeal [CharZero K]
    (hI : Ideal.span (Set.range t) = Ideal.span (Set.range u)) :
    σ.mapH 2 1 (symbol hj hTop u hu).toH_cech =
      ρ.mapH 2 1 (symbol hj hTop t ht).toH_cech := by
  obtain ⟨T⟩ := Transition.nonempty_of_span_eq (K := K) hI
  let C := cechFormComplex sY V 2
  rw [← Refinement.toH_cech_mapClosed, ← Refinement.toH_cech_mapClosed]
  apply (C.mkH_eq_mkH_iff _ _ _ _ _).mpr
  exact (C.mem_boundaries_succ_iff 0 _).mpr
    ⟨comparison hj hTop t u ht hu ρ σ T, comparison_diff hj hTop t u ht hu ρ σ T⟩

variable [CharZero K] [X.IsSeparated] [Y.IsSeparated]
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))

/-- The refined logarithmic symbol gives the same supported class with
the sign convention of the positive connecting map. -/
theorem symbol_support :
    (ρ.mapClosed (symbol hj hTop t ht)).toSupportClass hj hX hY
      (singleOpenCover hTop) V (fun _ ↦ 0) (fun _ ↦ le_preimage_top j _) (n := 4) rfl =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  symm
  exact ClosedCech.toSupportClass_eq_of_coverIso hj hX hY _ _ (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top j _) _ _ (symbol hj hTop t ht) _
    (ClosedCech.toTotalClass_coverIso _ _ ρ.index ρ.le_open (fun _ ↦ rfl)) rfl

/-- On the intersection cover both normalized representatives are pure
two-form cocycles. The difference is the Čech boundary of an actual
two-form cochain, even before passing to de Rham cohomology. -/
theorem exists_common_symbols
    (hI : Ideal.span (Set.range t) = Ideal.span (Set.range u)) :
    ∃ (C : FinAffineCover Y) (a b : ClosedCech sY C 2 1) (e : cechObj sY C.open_ 2 0),
      a.toSupportClass hj hX hY (singleOpenCover hTop) C (fun _ ↦ 0)
        (fun _ ↦ le_preimage_top j _) (n := 4) rfl =
          localRegularImmersionClassOn hj hTop t ht hX hY ∧
      b.toSupportClass hj hX hY (singleOpenCover hTop) C (fun _ ↦ 0)
        (fun _ ↦ le_preimage_top j _) (n := 4) rfl =
          localRegularImmersionClassOn hj hTop u hu hX hY ∧
      cechDiff sY C.open_ 2 0 e = b.val - a.val := by
  let C := (R).interCover (S)
  let r : Refinement (R) C := ⟨(R).interCoverLeft (S), (R).interCoverLeft_le (S)⟩
  let s : Refinement (S) C := ⟨(R).interCoverRight (S), (R).interCoverRight_le (S)⟩
  obtain ⟨T⟩ := Transition.nonempty_of_span_eq (K := K) hI
  exact ⟨C, r.mapClosed (symbol hj hTop t ht), s.mapClosed (symbol hj hTop u hu),
    comparison hj hTop t u ht hu r s T, symbol_support hj hTop t ht r hX hY,
    symbol_support hj hTop u hu s hX hY, comparison_diff hj hTop t u ht hu r s T⟩

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.symbol_eq_of_sameIdeal
#print axioms CycleQ2IncidenceSupported.exists_common_symbols

/-!
## Normalization of the supported atlas class on intersections

Restrict the chosen equations on every atlas chart to an affine intersection.
On the punctured intersection their symbols are cohomologous in the two-form
Čech complex. The positive connecting map recovers the actual restriction
of the glued degree-four class from each of these representatives.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (I : X.IdealSheafData)
    (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)
    (hchart : ∀ i : Fin V.m, V.open_ i ≤ W ∨ Nonempty (DifferentialChart sX I 0 (V.open_ i)))
    (hW : ∀ x : X, x ∈ W ↔ x ∉ I.support)

include hW in
/-- The same ideal formula works on complement charts, whose tuple is
`(1, 0)`. This allows overlap comparisons there as well. -/
theorem atlas_ideal (i : Fin V.m) :
    I.ideal ⟨V.open_ i, V.isAffine i⟩ =
      Ideal.span (Set.range (atlasGenerators sX I V W hchart i)) := by
  by_cases hi : V.open_ i ≤ W
  · let J := I.ideal ⟨V.open_ i, V.isAffine i⟩
    have htop : J = ⊤ := by
      rw [← Ideal.span_eq J, ← (V.isAffine i).iSup_basicOpen_eq_self_iff]
      refine le_antisymm (iSup_le fun a ↦ X.basicOpen_le a.1) ?_
      intro x hx
      apply Opens.mem_iSup.mpr
      by_contra h
      apply (hW x).mp (hi hx)
      apply (Scheme.IdealSheafData.mem_support_iff_of_mem
        (I := I) (U := ⟨V.open_ i, V.isAffine i⟩) hx).mpr
      exact (X.mem_zeroLocus_iff (J : Set Γ(X, V.open_ i)) x).mpr
        fun a ha hxa ↦ h ⟨⟨a, ha⟩, hxa⟩
    refine htop.trans ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ?_)).symm
    refine ⟨0, ?_⟩
    rw [atlasGenerators, dite_eq_left hi]
    rfl
  · exact atlasGenerators_ideal sX I V W hchart i hi

variable [X.IsSeparated]
local notation "D" => affineIntersectionCoverSystem V
local notation "J" => finiteAffineSupportInclusion V W CW
local notation "E" => AffineOpenCoverSystem.complementSystem (D) W CW

variable {U : LowerSet (AffineIntersectionIndex.{0} V.m)}
    {i k : Fin V.m} (hi : U ≤ affineChartLabel V i) (hk : U ≤ affineChartLabel V k)

local notation "sU" => Scheme.Opens.ι (AffineOpenCoverSystem.open_ (D) U) ≫ sX
local notation "sE" => Scheme.Opens.ι (AffineOpenCoverSystem.open_ (E) U) ≫ sX
local notation "ιUV" => X.homOfLE (AffineOpenCoverSystem.Inclusion.open_le (J) U)

def equations : Fin 2 → Sec (sU) ⊤ :=
  (D).generatorsRestrict sX hi (atlasModelGenerators sX I V W hchart i)

include hW in
theorem equations_sameIdeal (hU : IsAffineOpen ((D).open_ U)) :
    Ideal.span (Set.range (equations sX I V W hchart hi)) =
      Ideal.span (Set.range (equations sX I V W hchart hk)) := by
  unfold equations
  rw [atlasModelGenerators_restrict, atlasModelGenerators_restrict]
  exact (openTopSectionMap_ideal sX I hU (V.isAffine i) _
    (atlasGenerators sX I V W hchart i) (atlas_ideal sX I V W hchart hW i)).symm.trans
      (openTopSectionMap_ideal sX I hU (V.isAffine k) _
        (atlasGenerators sX I V W hchart k) (atlas_ideal sX I V W hchart hW k))

include hW in
theorem equations_range : basicOpenSup (sU) (equations sX I V W hchart hi) = (ιUV).opensRange := by
  refine (J).generatorsRestrict_complement sX hi ?_ _
    (atlasModelGenerators_complement sX I V W CW hchart hW i)
  change W ⊓ (D).open_ U = (W ⊓ (D).open_ (affineChartLabel V i)) ⊓ (D).open_ U
  rw [inf_assoc, inf_eq_right.mpr (OrderHomClass.mono (D).open_ hi)]

theorem inclusion_over : (ιUV) ≫ (sU) = (sE) := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

variable (hU : IsAffineOpen ((affineIntersectionCoverSystem V).open_ U))

def principalCover : FinAffineCover ((E).open_ U).toScheme :=
  regularImmersionPairCover (sX := (sU)) (j := (ιUV)) (regularImmersion_isAffineOpen_top hU)
    (equations sX I V W hchart hi) (equations_range sX I V W CW hchart hW hi)

variable [CharZero K]
    {C : FinAffineCover (((affineIntersectionCoverSystem V).complementSystem W CW).open_ U).toScheme}
    (ρ : Refinement (principalCover sX I V W CW hchart hW hi hU) C)
    (σ : Refinement (principalCover sX I V W CW hchart hW hk hU) C)

/-- A specific normalized logarithmic two-form cocycle on the punctured open. -/
def normalized : ClosedCech (sE) C 2 1 :=
  ρ.mapClosed (symbol (sX := (sU)) (sY := (sE)) (j := (ιUV)) (inclusion_over sX V W CW (U := U)) (regularImmersion_isAffineOpen_top hU)
    (equations sX I V W hchart hi) (equations_range sX I V W CW hchart hW hi))

/-- Every pair of chart symbols agrees already in the coherent row,
including on intersections with a complement chart. -/
theorem normalized_diff :
    ∃ e : cechObj (sE) C.open_ 2 0, cechDiff (sE) C.open_ 2 0 e =
      (normalized sX I V W CW hchart hW hk hU σ).val -
      (normalized sX I V W CW hchart hW hi hU ρ).val := by
  obtain ⟨T⟩ := Transition.nonempty_of_span_eq (K := K)
    (equations_sameIdeal sX I V W hchart hW hi hk hU)
  exact ⟨_, comparison_diff (inclusion_over sX V W CW (U := U))
    (regularImmersion_isAffineOpen_top hU) _ _
    (equations_range sX I V W CW hchart hW hi) (equations_range sX I V W CW hchart hW hk)
    ρ σ T⟩

variable [IsLocallyNoetherian X]
    (hX : Nonempty (FinAffineCover X)) (hWc : Nonempty (FinAffineCover W.toScheme))

attribute [local irreducible] H_dR H_dR_equiv H_dR_support H_dR_support_equiv

/-- The cocycle `(0, normalized)` represents the actual supported fundamental
class restricted through chart `i` to an arbitrary affine intersection. -/
theorem normalized_support :
    (normalized sX I V W CW hchart hW hi hU ρ).toSupportClass
        (inclusion_over sX V W CW (U := U)) ⟨(D).cover U⟩ ⟨(E).cover U⟩
        (singleOpenCover (regularImmersion_isAffineOpen_top hU)) C
        (fun _ ↦ 0) (fun _ ↦ le_preimage_top (ιUV) _) (n := 4) rfl =
      (J).supportRestrict sX hi 4
        (finiteAffineSupportRestrict V W CW sX hX hWc 4 i
          (atlasFundamentalClass sX I V W CW hchart hW hX hWc)) := by
  refine (symbol_support (inclusion_over sX V W CW (U := U)) (regularImmersion_isAffineOpen_top hU)
    _ (equations_range sX I V W CW hchart hW hi) ρ _ _).trans ?_
  have H := atlasFundamentalClass_restrict sX I V W CW hchart hW hX hWc i
  refine Eq.trans ?_ (congrArg ((J).supportRestrict sX hi 4) H.symm)
  exact ((J).generatorClass_restrict sX hi (affineChartLabel_isAffine_top V i)
    (regularImmersion_isAffineOpen_top hU) (atlasModelGenerators sX I V W hchart i)
    (atlasModelGenerators_complement sX I V W CW hchart hW i)
    (equations_range sX I V W CW hchart hW hi)).symm

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.equations_sameIdeal
#print axioms CycleQ2IncidenceSupported.normalized_diff
#print axioms CycleQ2IncidenceSupported.normalized_support
