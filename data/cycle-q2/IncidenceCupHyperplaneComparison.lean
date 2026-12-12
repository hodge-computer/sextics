import Proposal.IncidenceAtlasTransition
import Proposal.GenericTopExteriorCoordinates

section

/-!
# Changing three local equations in coherent degree three

For three generators of an ideal, the row on a principal open with the
inverse of the corresponding generator in its slot pairs to one with
the column of equations. On a triple overlap the determinant of three
such rows is the coefficient of the ordered logarithmic symbol. The
determinant also makes sense for rows coming from two different triples
of generators, and gives a direct Čech homotopy between them.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Triple

open HodgeComputer.CechDeRham Matrix

variable {A : Type} [CommRing A]
  {N : Type} [AddCommGroup N] [Module A N]

def vol (x y z : Fin 3 → A) : A := (Matrix.of ![x,y,z]).det

def splits (t x : Fin 3 → A) : Prop := x ⬝ᵥ t = 1

def minor (x y : Fin 3 → A) (P : Fin 3 → N) : N :=
  (x 1 * y 2 - x 2 * y 1) • P 0 + (x 2 * y 0 - x 0 * y 2) • P 1 +
    (x 0 * y 1 - x 1 * y 0) • P 2

/-- Expanding along the column of equations gives a primitive for every
numerator in the ideal times the module of forms. -/
theorem minor_diff {t x y z : Fin 3 → A} (hx : splits t x) (hy : splits t y) (hz : splits t z)
    (P : Fin 3 → N) :
    minor y z P - minor x z P + minor x y P = vol x y z • (∑ i, t i • P i) := by
  calc
    _ = (x ⬝ᵥ t) • minor y z P - (y ⬝ᵥ t) • minor x z P + (z ⬝ᵥ t) • minor x y P := by
      rw [show x ⬝ᵥ t = 1 from hx, show y ⬝ᵥ t = 1 from hy, show z ⬝ᵥ t = 1 from hz,
        one_smul, one_smul, one_smul]
    _ = _ := by
      simp [minor, dotProduct, Fin.sum_univ_three, vol, det_fin_three]
      module

theorem minor_eq_vol (x y z : Fin 3 → A) : minor x y z = vol x y z := by
  simp [minor, vol, det_fin_three]
  ring

theorem vol_closed {t x y z w : Fin 3 → A}
    (hx : splits t x) (hy : splits t y) (hz : splits t z) (hw : splits t w) :
    vol y z w - vol x z w + vol x y w = vol x y z := by
  have e := minor_diff hx hy hz w
  simp only [minor_eq_vol, smul_eq_mul] at e
  have hw' : ∑ i, t i * w i = 1 := (dotProduct_comm t w).trans hw
  rwa [hw', mul_one] at e

def prism (x y a b : Fin 3 → A) := vol x a b - vol x y b

theorem prism_diff {t x y z a b c : Fin 3 → A}
    (hx : splits t x) (hy : splits t y) (hz : splits t z)
    (ha : splits t a) (hb : splits t b) (hc : splits t c) :
    prism y z b c - prism x z a c + prism x y a b = vol a b c - vol x y z := by
  unfold prism
  calc
    _ = (vol y b c - vol x b c + vol x y c - vol x y b) -
          (vol a b c - vol x b c + vol x a c - vol x a b) -
          (vol y z c - vol x z c + vol x y c - vol x y z) +
          (vol a b c - vol x y z) := by abel
    _ = _ := by
      rw [vol_closed hx ha hb hc, vol_closed hx hy hb hc, vol_closed hx hy hz hc]
      ring

theorem transport_splits {t u x : Fin 3 → A} {M : Matrix (Fin 3) (Fin 3) A}
    (hM : M.mulVec t = u) (hx : splits u x) : splits t (x ᵥ* M) := by
  unfold splits
  rw [← Matrix.dotProduct_mulVec, hM]
  exact hx

theorem transport_vol (M : Matrix (Fin 3) (Fin 3) A) (x y z : Fin 3 → A) :
    vol (x ᵥ* M) (y ᵥ* M) (z ᵥ* M) = vol x y z * M.det := by
  unfold vol
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> rfl

def row (i : Fin 3) (x : Aˣ) : Fin 3 → A := fun k ↦ if i = k then (↑x⁻¹ : A) else 0

theorem row_splits {t : Fin 3 → A} {i : Fin 3} {x : Aˣ} (h : (x : A) = t i) :
    splits t (row i x) := by
  simp [splits, dotProduct, row, ← h]

def bridge (M : Matrix (Fin 3) (Fin 3) A) (Ω : N) (P : Fin 3 → N)
    (x y a b : Fin 3 → A) : N :=
  prism x y (a ᵥ* M) (b ᵥ* M) • Ω + minor a b P

theorem bridge_diff {t u x y z a b c : Fin 3 → A} {M : Matrix (Fin 3) (Fin 3) A}
    (Ω Ψ : N) (P : Fin 3 → N) (hM : M.mulVec t = u)
    (hP : Ψ = M.det • Ω + ∑ i, u i • P i)
    (hx : splits t x) (hy : splits t y) (hz : splits t z)
    (ha : splits u a) (hb : splits u b) (hc : splits u c) :
    bridge M Ω P y z b c - bridge M Ω P x z a c + bridge M Ω P x y a b =
      vol a b c • Ψ - vol x y z • Ω := by
  unfold bridge
  rw [add_sub_add_comm, add_add_add_comm, ← sub_smul, ← add_smul,
    prism_diff hx hy hz (transport_splits hM ha) (transport_splits hM hb)
      (transport_splits hM hc), transport_vol, minor_diff ha hb hc, hP, smul_add, sub_smul,
    mul_smul]
  abel

variable {K : Type} [Field K] [Algebra K A] {B : Type} [CommRing B] [Algebra K B]

theorem map_row (f : A →ₐ[K] B) (i : Fin 3) (x : Aˣ) :
    f ∘ row i x = row i (Units.map f.toMonoidHom x) := by
  funext j
  by_cases h : i = j
  · simp only [Function.comp_apply, row, ite_eq_left h]
    rfl
  · simp only [Function.comp_apply, row, ite_eq_right h, map_zero]

private theorem map_vol (f : A →ₐ[K] B) (x y z : Fin 3 → A) :
    f (vol x y z) = vol (f ∘ x) (f ∘ y) (f ∘ z) := by
  simp [vol, det_fin_three]

private theorem map_transport (f : A →ₐ[K] B) (M : Matrix (Fin 3) (Fin 3) A)
    (x : Fin 3 → A) : f ∘ (x ᵥ* M) = (f ∘ x) ᵥ* (M.map f) := by
  funext i
  simp only [Function.comp_apply, vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]

theorem bridge_map (f : A →ₐ[K] B) (M : Matrix (Fin 3) (Fin 3) A)
    (Ω : deRhamModule K A 3) (P : Fin 3 → deRhamModule K A 3) (x y a b : Fin 3 → A) :
    deRhamMap f 3 (bridge M Ω P x y a b) =
      bridge (M.map f) (deRhamMap f 3 Ω) (deRhamMap f 3 ∘ P)
        (f ∘ x) (f ∘ y) (f ∘ a) (f ∘ b) := by
  simp only [bridge, prism, minor, map_add, map_sub, deRhamMap_smul, map_mul,
    map_vol, map_transport, Function.comp_apply]

end CycleQ2IncidenceSupported.Triple
end

#print axioms CycleQ2IncidenceSupported.Triple.bridge_diff
#print axioms CycleQ2IncidenceSupported.Triple.bridge_map

end

section

/-!
## Three conormal differentials under a change of equations

The determinant compares the two ordered numerators up to terms
in the ideal of the intersection. We retain the three coefficients
of the error to obtain an explicit Čech comparison.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Triple

open KaehlerDifferential HodgeComputer.CechDeRham Module

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]

/-- The ordered conormal numerator of three local equations. -/
def numerator (t : Fin 3 → A) : deRhamModule K A 3 :=
  exteriorPower.ιMulti A 3 (fun i ↦ D K A (t i))

theorem numerator_map {B : Type} [CommRing B] [Algebra K B] (f : A →ₐ[K] B)
    (t : Fin 3 → A) :
    deRhamMap f 3 (numerator K t) = numerator K (f ∘ t) := by
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A 3 (fun i ↦ D K A (t i))) =
    ExteriorAlgebra.ιMulti B 3 (fun i ↦ D K B (f (t i)))
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    map_mul, map_one, deRhamAlgMap_ι]
  change ExteriorAlgebra.ι B (kaehlerMap f (D K A (t 0))) *
      (ExteriorAlgebra.ι B (kaehlerMap f (D K A (t 1))) *
        (ExteriorAlgebra.ι B (kaehlerMap f (D K A (t 2))) * 1)) = _
  rw [kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
  rfl

section Exterior

variable {N : Type} [AddCommGroup N] [Module A N]

private theorem wedge_det (v : Fin 3 → N) (M : Matrix (Fin 3) (Fin 3) A) :
    exteriorPower.ιMulti A 3 (fun i ↦ ∑ j, M i j • v j) =
      M.det • exteriorPower.ιMulti A 3 v := by
  let b := Pi.basisFun A (Fin 3)
  let l := b.constr A v
  have e := congrArg (exteriorPower.map 3 l)
    (CycleQ2ResidueWedgeLinear.topWedge_eq_det_smul b M)
  have he : b.toMatrix M = M.transpose := by
    ext i j
    rfl
  have hb : l ∘ b = v := funext (b.constr_basis A v)
  have hl : l ∘ M = (fun i ↦ ∑ j, M i j • v j) := by
    funext i
    exact b.constr_apply_fintype A v (M i)
  erw [exteriorPower.map_apply_ιMulti l M, he, Matrix.det_transpose, hl, map_smul,
    exteriorPower.map_apply_ιMulti, hb] at e
  exact e

private theorem wedge_update (u : Fin 3 → A) (v : Fin 3 → N) (i : Fin 3)
    (p : Fin 3 → N) :
    exteriorPower.ιMulti A 3 (Function.update v i (v i + ∑ j, u j • p j)) =
      exteriorPower.ιMulti A 3 v +
        ∑ j, u j • exteriorPower.ιMulti A 3 (Function.update v i (p j)) := by
  rw [AlternatingMap.map_update_add, Function.update_eq_self, AlternatingMap.map_update_sum]
  simp only [AlternatingMap.map_update_smul]

private theorem wedge_change (u : Fin 3 → A) (v w : Fin 3 → N) (p : Fin 3 → Fin 3 → N)
    (hp : ∀ i, w i = v i + ∑ j, u j • p i j) :
    ∃ P : Fin 3 → ⋀[A]^3 N, exteriorPower.ιMulti A 3 w =
      exteriorPower.ιMulti A 3 v + ∑ j, u j • P j := by
  let x := Function.update v 0 (w 0)
  let y := Function.update x 1 (w 1)
  have h0 : exteriorPower.ιMulti A 3 x = exteriorPower.ιMulti A 3 v +
      ∑ j, u j • exteriorPower.ιMulti A 3 (Function.update v 0 (p 0 j)) := by
    unfold x
    rw [hp 0]
    exact wedge_update u v 0 (p 0)
  have h1 : exteriorPower.ιMulti A 3 y = exteriorPower.ιMulti A 3 x +
      ∑ j, u j • exteriorPower.ιMulti A 3 (Function.update x 1 (p 1 j)) := by
    unfold y
    rw [hp 1]
    exact wedge_update u x 1 (p 1)
  have h2 : exteriorPower.ιMulti A 3 w = exteriorPower.ιMulti A 3 y +
      ∑ j, u j • exteriorPower.ιMulti A 3 (Function.update y 2 (p 2 j)) := by
    have he : Function.update y 2 (y 2 + ∑ j, u j • p 2 j) = w := by
      change Function.update y 2 (v 2 + ∑ j, u j • p 2 j) = w
      rw [← hp 2]
      funext i
      fin_cases i <;> rfl
    exact he ▸ wedge_update u y 2 (p 2)
  refine ⟨fun j ↦ exteriorPower.ιMulti A 3 (Function.update v 0 (p 0 j)) +
    exteriorPower.ιMulti A 3 (Function.update x 1 (p 1 j)) +
    exteriorPower.ιMulti A 3 (Function.update y 2 (p 2 j)), ?_⟩
  rw [h2, h1, h0]
  simp only [smul_add, Finset.sum_add_distrib, add_assoc]

end Exterior

/-- Evaluate the numerator on the three principal rows, allowing repetitions. -/
theorem principal_log (t : Fin 3 → A) (i : Fin 3 → Fin 3) (v : Fin 3 → Aˣ)
    (hv : ∀ j, (v j : A) = t (i j)) :
    (Matrix.of (fun j k ↦ if i j = k then ((v j)⁻¹ : Aˣ).val else (0 : A))).det •
      numerator K t = regularImmersionTheta (K := K) v := by
  unfold numerator regularImmersionTheta
  rw [← wedge_det]
  refine congrArg (exteriorPower.ιMulti A 3) ?_
  funext j
  simp [regularImmersionDLog, hv, ite_smul]

/-- Compare numerators over the original ring. The three correction
coefficients use the new equations as denominators in the subsequent
Čech homotopy. -/
theorem numerator_transition (t u : Fin 3 → A)
    (hs : Ideal.span (Set.range t) = Ideal.span (Set.range u)) :
    ∃ (M : Matrix (Fin 3) (Fin 3) A) (P : Fin 3 → deRhamModule K A 3),
      M.mulVec t = u ∧ numerator K u = M.det • numerator K t + ∑ i, u i • P i := by
  obtain ⟨M, hM⟩ := exists_transitionMatrix_of_span_eq u t hs.symm
  obtain ⟨N, hN⟩ := exists_transitionMatrix_of_span_eq t u hs
  let p := fun i j ↦ ∑ k, N k j • D K A (M i k)
  let v := fun i ↦ ∑ j, M i j • D K A (t j)
  have hp (i : Fin 3) : D K A (u i) = v i + ∑ j, u j • p i j := by
    have h : u i = ∑ j, M i j * t j := congrFun hM.symm i
    rw [h, map_sum]
    simp only [Derivation.leibniz, Finset.sum_add_distrib]
    refine congrArg (v i + ·) ?_
    unfold p
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm (f := fun j k ↦ u j • N k j • D K A (M i k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ht : t k = ∑ j, N k j * u j := congrFun hN.symm k
    rw [ht, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, mul_smul]
  obtain ⟨P, hP⟩ := wedge_change u v (fun i ↦ D K A (u i)) p hp
  refine ⟨M, P, hM, hP.trans ?_⟩
  exact congrArg (· + ∑ i, u i • P i) (wedge_det (fun j ↦ D K A (t j)) M)

end CycleQ2IncidenceSupported.Triple
end

#print axioms CycleQ2IncidenceSupported.Triple.numerator_map
#print axioms CycleQ2IncidenceSupported.Triple.principal_log
#print axioms CycleQ2IncidenceSupported.Triple.numerator_transition

end

section

/-!
## Comparison on a common refinement of two punctured affine charts

The two triples may be related by an arbitrary matrix over the chart.
We use the determinant on pairs of local splittings to identify the
coherent classes. A weight on either symbol matters only through its
image on the common zero scheme, which permits the removal of unwanted
points by a polynomial taking values zero and one.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Triple

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]

/-- Transition data including the discrepancy in the ideal of the new equations. -/
structure Change (t u : Fin 3 → A) (l r : A) where
  M : Matrix (Fin 3) (Fin 3) A
  P : Fin 3 → deRhamModule K A 3
  equations : M.mulVec t = u
  forms : r • numerator K u = M.det • (l • numerator K t) + ∑ i, u i • P i

namespace Change

variable {t u : Fin 3 → A} {l r : A}

theorem exists_of_span (hs : Ideal.span (Set.range t) = Ideal.span (Set.range u))
    (hw : r - l ∈ Ideal.span (Set.range u)) :
    Nonempty (Change K t u l r) := by
  obtain ⟨M, P, he, hd⟩ := numerator_transition K t u hs
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  refine ⟨⟨M, fun i ↦ l • P i + v i • numerator K u, he, ?_⟩⟩
  have h : r = l + ∑ i, v i * u i := by rw [hv]; abel
  rw [h, add_smul, Finset.sum_smul, show l • numerator K u = _ from
    congrArg (fun x ↦ l • x) hd, smul_add, Finset.smul_sum, smul_comm l M.det, add_assoc,
    ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_smul, smul_comm l (u i), smul_comm (v i) (u i), smul_add]

variable {K} (T : Change K t u l r) {B : Type} [CommRing B] [Algebra K B]

def edge (i j : Fin 2 → Fin 3) (x y : Fin 2 → Aˣ) : deRhamModule K A 3 :=
  bridge T.M (l • numerator K t) T.P (row (i 0) (x 0)) (row (i 1) (x 1))
    (row (j 0) (y 0)) (row (j 1) (y 1))

def map (f : A →ₐ[K] B) : Change K (f ∘ t) (f ∘ u) (f l) (f r) where
  M := T.M.map f
  P := deRhamMap f 3 ∘ T.P
  equations := by
    funext i
    have e := congrArg f (congrFun T.equations i)
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
      Function.comp_apply] using e
  forms := by
    have e := congrArg (deRhamMap f 3) T.forms
    simpa only [map_add, map_sum, deRhamMap_smul, numerator_map, Matrix.det_fin_three,
      map_sub, map_mul, Matrix.map_apply, Function.comp_apply] using e

theorem edge_map (f : A →ₐ[K] B) (i j : Fin 2 → Fin 3) (x y : Fin 2 → Aˣ) :
    deRhamMap f 3 (T.edge i j x y) = (T.map f).edge i j
      (Units.map f.toMonoidHom ∘ x) (Units.map f.toMonoidHom ∘ y) := by
  unfold edge
  rw [bridge_map, deRhamMap_smul, numerator_map, map_row, map_row, map_row, map_row]
  rfl

theorem edge_diff (i j : Fin 3 → Fin 3) (x y : Fin 3 → Aˣ)
    (hx : ∀ k, (x k : A) = t (i k)) (hy : ∀ k, (y k : A) = u (j k)) :
    let e (k : Fin 3) := T.edge (i ∘ k.succAbove) (j ∘ k.succAbove) (x ∘ k.succAbove)
      (y ∘ k.succAbove)
    e 0 - e 1 + e 2 = r • regularImmersionTheta (K := K) y -
      l • regularImmersionTheta (K := K) x := by
  have he := bridge_diff (l • numerator K t) (r • numerator K u) T.P T.equations T.forms
    (row_splits (hx 0)) (row_splits (hx 1)) (row_splits (hx 2))
    (row_splits (hy 0)) (row_splits (hy 1)) (row_splits (hy 2))
  have hv (a : Fin 3 → A) (b : Fin 3 → Fin 3) (v : Fin 3 → Aˣ)
      (hw : ∀ k, (v k : A) = a (b k)) (d : A) :
      vol (row (b 0) (v 0)) (row (b 1) (v 1)) (row (b 2) (v 2)) • (d • numerator K a) =
        d • regularImmersionTheta (K := K) v := by
    rw [smul_comm, ← principal_log K a b v hw]
    have hm : ![row (b 0) (v 0), row (b 1) (v 1), row (b 2) (v 2)] =
        fun j k ↦ if b j = k then (↑(v j)⁻¹ : A) else 0 := by
      funext j k
      fin_cases j <;> rfl
    rw [vol, hm]
  rw [hv u j y hy r, hv t i x hx l] at he
  exact he

theorem edge_map_comp {C : Type} [CommRing C] [Algebra K C] (f : A →ₐ[K] B) (g : B →ₐ[K] C)
    (i j : Fin 2 → Fin 3) (x y : Fin 2 → Bˣ) :
    deRhamMap g 3 ((T.map f).edge i j x y) = (T.map (g.comp f)).edge i j
      (Units.map g.toMonoidHom ∘ x) (Units.map g.toMonoidHom ∘ y) := by
  rw [edge_map]
  unfold edge
  have he : deRhamMap g 3 ∘ (deRhamMap f 3 ∘ T.P) = deRhamMap (g.comp f) 3 ∘ T.P := by
    funext i
    exact (deRhamMap_comp_apply g f 3 (T.P i)).symm
  simp only [map, he]
  rfl

end Change

variable {K} {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {O : X.Opens} {m : ℕ} {W : Fin m → X.Opens} {hW : ∀ i, W i ≤ O}
  {t u : Fin 3 → Sec sX O} {l r : Sec sX O}

/-- A subdivision of the three principal opens in the chart. -/
structure Labels (hW : ∀ i, W i ≤ O) (t : Fin 3 → Sec sX O) where
  index : Fin m → Fin 3
  unit : ∀ i, (Sec sX (W i))ˣ
  eq : ∀ i, (unit i : Sec sX (W i)) = secRes sX (hW i) (t (index i))

namespace Labels

variable (ρ : Labels hW t) (σ : Labels hW u)

theorem inter_le (hW : ∀ i, W i ≤ O) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter W α ≤ O := (opensInter_le W α 0).trans (hW _)

def units {q : ℕ} (α : Fin (q + 1) → Fin m) (k : Fin (q + 1)) :
    (Sec sX (opensInter W α))ˣ :=
  Units.map (secRes sX (opensInter_le W α k)).toMonoidHom (ρ.unit (α k))

theorem units_val {q : ℕ} (α : Fin (q + 1) → Fin m) (k : Fin (q + 1)) :
    (ρ.units α k : Sec sX (opensInter W α)) =
      secRes sX (inter_le hW α) (t (ρ.index (α k))) := by
  change secRes sX (opensInter_le W α k) (ρ.unit (α k) : Sec sX (W (α k))) = _
  rw [ρ.eq]
  exact AlgHom.congr_fun (secRes_comp sX _ _) _

theorem units_face (α : Fin 3 → Fin m) (n : Fin 3) :
    Units.map (secRes sX (opensInter_le_face W α n)).toMonoidHom ∘
        ρ.units (α ∘ n.succAbove) = ρ.units α ∘ n.succAbove := by
  funext k
  apply Units.ext
  change secRes sX (opensInter_le_face W α n) (ρ.units (α ∘ n.succAbove) k : Sec sX _) =
    (ρ.units α (n.succAbove k) : Sec sX _)
  rw [units_val, units_val]
  exact AlgHom.congr_fun (secRes_comp sX _ _) _

/-- An arbitrary weight times the ordered logarithmic three-form. -/
def symbol (w : Sec sX O) : cechObj sX W 3 2 := fun α ↦
  secRes sX (inter_le hW α) w • regularImmersionTheta (K := K) (ρ.units α)

variable (T : Change K t u l r)

def comparison : cechObj sX W 3 1 := fun α ↦
  (T.map (secRes sX (inter_le hW α))).edge (ρ.index ∘ α) (σ.index ∘ α)
    (ρ.units α) (σ.units α)

theorem comparison_face (α : Fin 3 → Fin m) (n : Fin 3) :
    deRhamSecRes sX (opensInter_le_face W α n) 3 (ρ.comparison σ T (α ∘ n.succAbove)) =
      (T.map (secRes sX (inter_le hW α))).edge ((ρ.index ∘ α) ∘ n.succAbove)
        ((σ.index ∘ α) ∘ n.succAbove) (ρ.units α ∘ n.succAbove) (σ.units α ∘ n.succAbove) := by
  unfold comparison deRhamSecRes
  rw [Change.edge_map_comp, secRes_comp, units_face, units_face]
  rfl

theorem comparison_diff :
    cechDiff sX W 3 1 (ρ.comparison σ T) = σ.symbol r - ρ.symbol l := by
  funext α
  change (∑ n : Fin 3, (-1 : ℤ)^n.val • deRhamSecRes sX (opensInter_le_face W α n) 3
    (ρ.comparison σ T (α ∘ n.succAbove))) = _
  rw [Fin.sum_univ_three, comparison_face, comparison_face, comparison_face]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, ← sub_eq_add_neg]
  exact (T.map (secRes sX (inter_le hW α))).edge_diff (ρ.index ∘ α) (σ.index ∘ α)
    (ρ.units α) (σ.units α) (ρ.units_val α) (σ.units_val α)

/-- The weighted symbols differ by a Čech boundary whenever their weights
agree on the common zero scheme. No change by a de Rham derivative occurs. -/
theorem symbol_compare (hs : Ideal.span (Set.range t) = Ideal.span (Set.range u))
    (hw : r - l ∈ Ideal.span (Set.range u)) :
    ∃ b, cechDiff sX W 3 1 b = σ.symbol r - ρ.symbol l := by
  obtain ⟨T⟩ := Change.exists_of_span K hs hw
  exact ⟨ρ.comparison σ T, ρ.comparison_diff σ T⟩

theorem symbol_zero (hw : r ∈ Ideal.span (Set.range t)) :
    ∃ b, cechDiff sX W 3 1 b = ρ.symbol r := by
  obtain ⟨b, hb⟩ := ρ.symbol_compare ρ (l := 0) (r := r) rfl (by rwa [sub_zero])
  have hz : ρ.symbol 0 = 0 := by
    funext α
    unfold symbol
    rw [map_zero, zero_smul]
    rfl
  exact ⟨b, by rwa [hz, sub_zero] at hb⟩

/-- The labels on an actual refinement of the three principal opens. -/
def ofBasic (hW : ∀ i, W i ≤ O) (t : Fin 3 → Sec sX O) (j : Fin m → Fin 3)
    (hj : ∀ i, W i ≤ X.basicOpen (secToΓ sX O (t (j i)))) : Labels hW t where
  index := j
  unit i := Units.map (secRes sX (hj i)).toMonoidHom
    (show IsUnit (secRes sX (X.basicOpen_le (secToΓ sX O (t (j i)))) (t (j i))) from
      X.toRingedSpace.isUnit_res_basicOpen (secToΓ sX O (t (j i)))).unit
  eq i := by
    change secRes sX (hj i)
      (↑(IsUnit.unit _ : (Sec sX (X.basicOpen (secToΓ sX O (t (j i)))))ˣ) : Sec sX _) = _
    rw [IsUnit.unit_spec]
    exact AlgHom.congr_fun (secRes_comp sX _ _) _

variable (ω : deRhamSec sX O 1)

/-- Prefix the parameter form on each intersection. -/
def prefixForm (hW : ∀ i, W i ≤ O) {q : ℕ} (z : cechObj sX W 3 q) : cechObj sX W 4 q :=
  fun α ↦ deRhamWedge K _ 1 3 (deRhamSecRes sX (inter_le hW α) 1 ω) (z α)

theorem prefixForm_diff (b : cechObj sX W 3 1) :
    cechDiff sX W 4 1 (prefixForm ω hW b) = prefixForm ω hW (cechDiff sX W 3 1 b) := by
  funext α
  change (∑ n : Fin 3, (-1 : ℤ)^n.val • deRhamSecRes sX (opensInter_le_face W α n) 4
    (prefixForm ω hW b (α ∘ n.succAbove))) =
    deRhamWedge K _ 1 3 (deRhamSecRes sX (inter_le hW α) 1 ω)
      (∑ n : Fin 3, (-1 : ℤ)^n.val • deRhamSecRes sX (opensInter_le_face W α n) 3
        (b (α ∘ n.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_zsmul]
  refine congrArg ((-1 : ℤ)^n.val • ·) ?_
  refine (deRhamMap_wedge (secRes sX (opensInter_le_face W α n)) 1 3 _ _).trans ?_
  rw [deRhamSecRes_comp_apply]

/-- Local comparison of the four-form symbols, with the parameter form first
in both representatives. -/
theorem weighted_compare (hs : Ideal.span (Set.range t) = Ideal.span (Set.range u))
    (hw : r - l ∈ Ideal.span (Set.range u)) :
    ∃ b, cechDiff sX W 4 1 b =
      prefixForm ω hW (σ.symbol r) - prefixForm ω hW (ρ.symbol l) := by
  obtain ⟨b, hb⟩ := ρ.symbol_compare σ hs hw
  refine ⟨prefixForm ω hW b, ?_⟩
  rw [prefixForm_diff, hb]
  funext α
  exact (deRhamWedge K _ 1 3 (deRhamSecRes sX (inter_le hW α) 1 ω)).map_sub _ _

end Labels
end CycleQ2IncidenceSupported.Triple
end

#print axioms CycleQ2IncidenceSupported.Triple.Labels.symbol_compare
#print axioms CycleQ2IncidenceSupported.Triple.Labels.symbol_zero
#print axioms CycleQ2IncidenceSupported.Triple.Labels.weighted_compare

end
