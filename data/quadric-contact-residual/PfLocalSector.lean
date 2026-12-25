import Proposal.PfLocalParity

/-!
# The paired-exchange sector

Keep the terms with odd total exponent in the last three variables and
even exponent sum in each of the three pairs. The first two exchanges
preserve this parity class. Their commuting averages complete the
projector. Both rational exactness and the gradient ideal are stable.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Sector
open MvPolynomial
noncomputable section

abbrev Grade := ℤ × Parity × Parity × Parity × Parity

/-- The grading used by the paired-exchange Jacobian frame. -/
def weight : Fin 6 → Grade
  | 0 => (1, 0, 1, 0, 0)
  | 1 => (1, 0, 0, 1, 0)
  | 2 => (1, 0, 0, 0, 1)
  | 3 => (1, 1, 1, 0, 0)
  | 4 => (1, 1, 0, 1, 0)
  | 5 => (1, 1, 0, 0, 1)

def grade (n : ℤ) (z : Parity) : Grade := (n, z, 0, 0, 0)

def perm0 : Equiv.Perm (Fin 6) := Equiv.swap 0 3

def perm1 : Equiv.Perm (Fin 6) := Equiv.swap 1 4

private def y (i : Fin 6) := (weight i).2.1
private def a (i : Fin 6) := (weight i).2.2.1
private def b (i : Fin 6) := (weight i).2.2.2.1
private def c (i : Fin 6) := (weight i).2.2.2.2

private theorem weight_split (e : Fin 6 →₀ ℕ) :
    Finsupp.weight weight e = ((Finsupp.weight (1 : Fin 6 → ℕ) e : ℤ),
      Finsupp.weight y e, Finsupp.weight a e, Finsupp.weight b e, Finsupp.weight c e) := by
  have h {G : Type} [AddCommMonoid G] (w : Fin 6 → G) :
      Finsupp.weight w e = ∑ i, e i • w i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [h]
  ext <;> simp [Fin.sum_univ_succ, weight, y, a, b, c]

variable {K : Type*} [Field K] {f g : Poly K} {n : ℕ}

theorem degree_of_grade {R : Type*} [CommRing R] {g : Poly R} {z : Parity} (hg : g.IsWeightedHomogeneous weight (grade n z)) :
    g.IsHomogeneous n := by
  intro e he
  have h := hg he
  rw [weight_split] at h
  exact Int.ofNat_inj.mp (congrArg Prod.fst h)

private theorem even (hf : f.IsWeightedHomogeneous weight (grade 6 0)) :
    f.IsWeightedHomogeneous y 0 ∧ f.IsWeightedHomogeneous a 0 ∧
    f.IsWeightedHomogeneous b 0 ∧ f.IsWeightedHomogeneous c 0 := by
  have h {e} (he : f.coeff e ≠ 0) := hf he
  simp only [weight_split, grade, Prod.mk.injEq] at h
  exact ⟨fun _ he => (h he).2.1, fun _ he => (h he).2.2.1,
    fun _ he => (h he).2.2.2.1, fun _ he => (h he).2.2.2.2⟩

def oddPairs : Poly K →ₗ[K] Poly K :=
  (weightedHomogeneousComponent y 1).comp ((weightedHomogeneousComponent a 0).comp
    ((weightedHomogeneousComponent b 0).comp (weightedHomogeneousComponent c 0)))

/-- The selected exponents, without imposing any condition on total degree. -/
abbrev selected (e : Fin 6 →₀ ℕ) : Prop :=
  (Finsupp.weight weight e).2 = (1, 0, 0, 0)

theorem coeff_oddPairs (g : Poly K) (e : Fin 6 →₀ ℕ) :
    (oddPairs g).coeff e = if selected e then g.coeff e else 0 := by
  simp only [oddPairs, LinearMap.comp_apply, coeff_weightedHomogeneousComponent,
    selected, weight_split, Prod.mk.injEq, ite_and]

theorem oddPairs_grade (hg : g.IsHomogeneous n) :
    (oddPairs g).IsWeightedHomogeneous weight (grade n 1) := by
  intro e he
  simp only [oddPairs, LinearMap.comp_apply, coeff_weightedHomogeneousComponent] at he
  rw [weight_split]
  split_ifs at he with hy ha hb hc <;> try contradiction
  rw [hg he, hy, ha, hb, hc]
  rfl

/-- The permutation acts on the last-three parity by adding a pair parity. -/
private theorem grade_rename (hg : g.IsWeightedHomogeneous weight (grade n 1))
    (τ : Equiv.Perm (Fin 6)) (T : Grade →+ Grade)
    (hT : ∀ i, weight (τ i) = T (weight i)) (ht : T (grade n 1) = grade n 1) :
    (rename τ g).IsWeightedHomogeneous weight (grade n 1) := by
  rw [g.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro e he
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  have h : Finsupp.weight weight (Finsupp.mapDomain τ e) = T (Finsupp.weight weight e) := by
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by simp [add_smul]), Finsupp.weight_apply]
    simp only [Finsupp.sum, hT, map_sum, map_nsmul]
  rw [h, hg (mem_support_iff.mp he), ht]

private def shear0 : Grade →+ Grade where
  toFun x := (x.1, x.2.1 + x.2.2.1, x.2.2)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_add_add_comm]

private def shear1 : Grade →+ Grade where
  toFun x := (x.1, x.2.1 + x.2.2.2.1, x.2.2)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_add_add_comm]

def average (τ : Equiv.Perm (Fin 6)) : Poly K →ₗ[K] Poly K :=
  (2 : K)⁻¹ • (LinearMap.id + (rename τ).toLinearMap)

theorem average_apply (τ : Equiv.Perm (Fin 6)) (g : Poly K) :
    average τ g = C (2 : K)⁻¹ * (g + rename τ g) :=
  smul_eq_C_mul _ _

def project : Poly K →ₗ[K] Poly K :=
  (average perm1).comp ((average perm0).comp oddPairs)

theorem project_grade (hg : g.IsHomogeneous n) :
    (project g).IsWeightedHomogeneous weight (grade n 1) := by
  have h := oddPairs_grade hg
  have h0 := grade_rename h perm0 shear0 (by decide) (by simp [grade, shear0])
  have hh : (average perm0 (oddPairs g)).IsWeightedHomogeneous weight (grade n 1) := by
    rw [average_apply]; exact (h.add h0).C_mul _
  have h1 := grade_rename hh perm1 shear1 (by decide) (by simp [grade, shear1])
  unfold project
  rw [LinearMap.comp_apply, LinearMap.comp_apply, average_apply]
  exact (hh.add h1).C_mul _
private theorem average_fixed (τ : Equiv.Perm (Fin 6)) (hτ : τ ∘ τ = id) (g : Poly K) :
    rename τ (average τ g) = average τ g := by
  rw [average_apply, map_mul, rename_C, map_add, rename_rename, hτ, rename_id,
    AlgHom.id_apply, add_comm]

theorem project_perm0 (g : Poly K) : rename perm0 (project g) = project g := by
  let h := average perm0 (oddPairs g)
  have hh : rename perm0 h = h := average_fixed perm0 (by funext i; revert i; decide) _
  have hcomm : perm0 ∘ perm1 = perm1 ∘ perm0 := by funext i; revert i; decide
  change rename perm0 (average perm1 h) = average perm1 h
  rw [average_apply, map_mul, rename_C, map_add, hh, rename_rename, hcomm,
    ← rename_rename, hh]

theorem project_perm1 (g : Poly K) : rename perm1 (project g) = project g :=
  average_fixed perm1 (by funext i; revert i; decide) _

variable [CharZero K]

theorem project_exact (hg : Exact f g) (hf : f.IsWeightedHomogeneous weight (grade 6 0))
    (h0 : rename perm0 f = f) (h1 : rename perm1 f = f) : Exact f (project g) := by
  obtain ⟨hy, ha, hb, hc⟩ := even hf
  have h : Exact f (oddPairs g) :=
    (((hg.parity hc 0).parity hb 0).parity ha 0).parity hy 1
  have hh : Exact f (average perm0 (oddPairs g)) := by
    rw [average_apply]
    exact (h.add (h.rename _ h0)).C_mul _
  rw [project, LinearMap.comp_apply, LinearMap.comp_apply, average_apply]
  exact (hh.add (hh.rename _ h1)).C_mul _

theorem project_jacobian (hg : g ∈ Jacobian f)
    (hf : f.IsWeightedHomogeneous weight (grade 6 0))
    (h0 : rename perm0 f = f) (h1 : rename perm1 f = f) : project g ∈ Jacobian f := by
  obtain ⟨hy, ha, hb, hc⟩ := even hf
  have h : oddPairs g ∈ Jacobian f :=
    parity_mem_jacobian (parity_mem_jacobian (parity_mem_jacobian
      (parity_mem_jacobian hg hc 0) hb 0) ha 0) hy 1
  have hh : average perm0 (oddPairs g) ∈ Jacobian f := by
    rw [average_apply]
    exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ h (rename_mem_jacobian h _ h0))
  rw [project, LinearMap.comp_apply, LinearMap.comp_apply, average_apply]
  exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ hh (rename_mem_jacobian hh _ h1))

end
end PfaffianCurrent.Sector
