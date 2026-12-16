import HodgeComputer.Constructions.DoubleOctic.Labels
import HodgeComputer.Constructions.DoubleOctic.Presentation

/-!
# The 104, 85 and 18 dimension counts

The derivative of the presentation takes 104 parameters to at most 85
coordinates. The possible homogeneous skew boundaries occupy at most 18
directions. All counts are kernel reductions over finite exponent sets.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Rank

open MvPolynomial Module DoubleOctic.Labels DoubleOctic.Grading DoubleOctic.Euler DoubleOctic.Presentation
  DoubleOctic.Homotopy
noncomputable section

abbrev Slots {ι : Type} (g : ι → Grade) := Σ i, Label (g i)
abbrev Axis := Slots column
abbrev Oct := Label octic

def upper (ij : Fin 5 × Fin 5) : Grade :=
  if ij.1 < ij.2 then pair ij.1 ij.2 else (-1, 0)

abbrev Edge := Slots upper

theorem count_axis : Fintype.card Axis = 104 := by
  rw [Fintype.card_sigma]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, DoubleOctic.Labels.card]
  decide +kernel

theorem count_oct : Fintype.card Oct = 85 := count_octic

theorem count_edge : Fintype.card Edge = 18 := by
  rw [Fintype.card_sigma, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, DoubleOctic.Labels.card]
  decide +kernel

variable {ι : Type} {K : Type*} [Field K]

/-- Assemble the monomial slots of a family. -/
def forms (g : ι → Grade) : (Slots g → K) →ₗ[K] (ι → Poly K) where
  toFun v i := assemble (g i) (fun a => v ⟨i, a⟩)
  map_add' v w := by
    ext i : 1
    exact map_add (assemble (g i)) (fun a => v ⟨i, a⟩) (fun a => w ⟨i, a⟩)
  map_smul' c v := by
    ext i : 1
    exact map_smul (assemble (g i)) c (fun a => v ⟨i, a⟩)

def entries (g : ι → Grade) : (ι → Poly K) →ₗ[K] (Slots g → K) where
  toFun Y i := (Y i.1).coeff i.2.val
  map_add' _ _ := rfl
  map_smul' c p := by ext i; exact coeff_smul _ _ _

theorem forms_entries (g : ι → Grade) (Y : ι → Poly K) (h : ∀ i, Pure (g i) (Y i)) :
    forms g (entries g Y) = Y := funext fun i => assemble_coeff (h i)

@[simp] theorem entries_forms (g : ι → Grade) (v : Slots g → K) :
    entries g (forms g v) = v := funext fun i => coeff_assemble (fun a => v ⟨i.1, a⟩) i.2

theorem forms_shape (v : Axis → K) : Shape (forms column v) :=
  fun i => pure_assemble (fun a => v ⟨i, a⟩)

/-- The differential of the octic in any collection of monomial directions. -/
def applyGrad (Y : Fin 5 → Poly K) : (Fin 5 → Poly K) →ₗ[K] Poly K where
  toFun z := linearization Y z
  map_add' := map_add _
  map_smul' c z := by
    rw [RingHom.id_apply]
    exact (linearization Y).map_smul_of_tower c z

theorem pure_applyGrad {Y z : Fin 5 → Poly K} (hy : Shape Y) (hz : Shape z) :
    Pure octic (applyGrad Y z) := by
  change Pure octic (∑ i, grad Y i * z i)
  apply pure_sum
  intro i _
  have h := (hy.grad_weight i).mul (hz i)
  rwa [sub_add_cancel] at h

def coefficients (g : Grade) : Poly K →ₗ[K] (Label g → K) where
  toFun p a := p.coeff a.val
  map_add' _ _ := rfl
  map_smul' c p := by ext a; exact coeff_smul _ _ _

theorem coefficients_injective {g : Grade} {p q : Poly K} (hp : Pure g p) (hq : Pure g q)
    (h : coefficients g p = coefficients g q) : p = q :=
  (assemble_coeff hp).symm.trans ((congrArg (assemble g) h).trans (assemble_coeff hq))

def tangent (Y : Fin 5 → Poly K) : (Axis → K) →ₗ[K] (Oct → K) :=
  (coefficients octic).comp ((applyGrad Y).comp (forms column))

theorem tangent_zero {Y : Fin 5 → Poly K} (hy : Shape Y) {z : Axis → K}
    (hz : z ∈ LinearMap.ker (tangent Y)) : linearization Y (forms column z) = 0 := by
  apply coefficients_injective (pure_applyGrad hy (forms_shape z)) pure_zero
  exact (LinearMap.mem_ker.mp hz).trans (map_zero _).symm

/-- Convert an upper triangle to skew coefficients, then multiply by the gradient. -/
def skew (Y : Fin 5 → Poly K) :
    (Fin 5 × Fin 5 → Poly K) →ₗ[K] (Fin 5 → Poly K) where
  toFun A i := ∑ j, grad Y j * (A (i,j) - A (j,i))
  map_add' A B := by
    funext i
    simp only [Pi.add_apply, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, ← smul_sub, mul_smul_comm,
      Finset.smul_sum]

def boundaries (Y : Fin 5 → Poly K) : (Edge → K) →ₗ[K] (Axis → K) :=
  (entries column).comp ((skew Y).comp (forms upper))

theorem boundary_range (Y : Fin 5 → Poly K) (z : Axis → K)
    (h : Boundary Y (forms column z)) : z ∈ LinearMap.range (boundaries Y) := by
  obtain ⟨C, hd, hs, hw, hz⟩ := h
  let A := fun ij : Fin 5 × Fin 5 => if ij.1 < ij.2 then C ij.1 ij.2 else 0
  have hp (ij) : Pure (upper ij) (A ij) := by
    unfold upper A
    split
    · exact hw _ _
    · exact pure_zero
  have he (i j : Fin 5) : A (i,j) - A (j,i) = C i j := by
    rcases lt_trichotomy i j with h | h | h
    · simp [A, h, h.not_gt]
    · subst j; simp [A, hd]
    · simp only [A, h, h.not_gt, ↓reduceIte, zero_sub]
      exact (hs i j).symm
  have ha : skew Y A = forms column z := by
    funext i
    change (∑ j, grad Y j * (A (i,j) - A (j,i))) = _
    rw [hz]
    simp only [he]
  refine ⟨entries upper A, ?_⟩
  rw [boundaries, LinearMap.comp_apply, LinearMap.comp_apply, forms_entries upper A hp, ha,
    entries_forms]

theorem kernel_dim (Y : Fin 5 → Poly K) : 19 ≤ finrank K (LinearMap.ker (tangent Y)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (tangent Y)
  have e := Submodule.finrank_le (LinearMap.range (tangent Y))
  rw [finrank_pi, count_axis] at h
  rw [finrank_pi, count_oct] at e
  omega

theorem boundary_dim (Y : Fin 5 → Poly K) :
    finrank K (LinearMap.range (boundaries Y)) ≤ 18 := by
  have h := LinearMap.finrank_range_le (boundaries Y)
  rwa [finrank_pi, count_edge] at h

/-- Every presentation has at least one kernel direction outside all
skew boundaries, even when the differential has smaller than full rank. -/
theorem motion (Y : Fin 5 → Poly K) :
    ∃ z ∈ LinearMap.ker (tangent Y), z ∉ LinearMap.range (boundaries Y) := by
  by_contra! h
  have he := Submodule.finrank_mono (show LinearMap.ker (tangent Y) ≤
    LinearMap.range (boundaries Y) from fun z hz => h z hz)
  have := (kernel_dim Y).trans (he.trans (boundary_dim Y))
  omega

end
end DoubleOctic.Rank
