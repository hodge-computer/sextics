import Proposal.GenericSignedOmitted
import Proposal.GenericTopExteriorCoordinates
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Bézout covariance of the actual hypersurface residue

Exact declaration extraction from the pinned aa6b96f proposal.
Original public names, source maps, and mathematical statements are retained.
Elaboration status and any subsequent proof repairs are recorded separately.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralThreefoldResidueGluing
open Module
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private theorem scalar_determinant (b : Basis (Fin 4) R M)
    (F : M [⋀^Fin 4]→ₗ[R] N) (v : Fin 4 → M) :
    F v = b.det v • F b := by
  have he : F = b.det.smulRight (F b) := by
    apply b.ext_alternating
    intro i hi
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change F (b ∘ σ) = (b.det.smulRight (F b)) (b ∘ σ)
    simp [AlternatingMap.map_perm, Basis.det_self]
  exact DFunLike.congr_fun he v

private def alternateCoord (b : Basis (Fin 4) R M) (j : Fin 4) (q : M →ₗ[R] N) :
    M [⋀^Fin 4]→ₗ[R] (⋀[R]^3 N) :=
  AlternatingMap.alternatizeUncurryFin
    ((b.coord j).smulRight ((exteriorPower.ιMulti R 3).compLinearMap q))

private theorem alternateCoord_basis (b : Basis (Fin 4) R M) (j : Fin 4) (q : M →ₗ[R] N) :
    alternateCoord b j q b =
      (-1 : R)^j.val • exteriorPower.ιMulti R 3 ((q ∘ b) ∘ j.succAbove) := by
  rw [alternateCoord, AlternatingMap.alternatizeUncurryFin_apply, Finset.sum_eq_single j]
  · simp only [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, one_smul, AlternatingMap.compLinearMap_apply]
    change ((-1 : ℤ)^j.val) • _ = _
    rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  · intro k _ hk
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hk)]
  · simp

private theorem alternateCoord_first (b : Basis (Fin 4) R M) (j : Fin 4) (q : M →ₗ[R] N)
    (n : M) (hn : q n = 0) (u : Fin 3 → M) :
    alternateCoord b j q (Fin.cons n u) =
      b.coord j n • exteriorPower.ιMulti R 3 (q ∘ u) := by
  rw [alternateCoord, AlternatingMap.alternatizeUncurryFin_apply, Finset.sum_eq_single 0]
  · simp [AlternatingMap.compLinearMap_apply, Function.comp_def]
  · intro k _ hk
    let t : Fin 4 → M := Fin.cons n u
    have hz : exteriorPower.ιMulti R 3 (fun i => q (t (k.succAbove i))) = 0 := by
      apply (exteriorPower.ιMulti R 3).map_coord_zero (i := 0)
      fin_cases k <;> simp_all [t, Fin.succAbove]
    change (-1 : ℤ)^k.val • (b.coord j (t k) • exteriorPower.ιMulti R 3 (fun i => q (t (k.succAbove i)))) = 0
    rw [hz, smul_zero, smul_zero]
  · simp

theorem wedge_conormal_det (b : Basis (Fin 4) R M) (j : Fin 4) (q : M →ₗ[R] N)
    (n : M) (hn : q n = 0) (u : Fin 3 → M) :
    b.coord j n • exteriorPower.ιMulti R 3 (q ∘ u) =
      b.det (Fin.cons n u) • ((-1 : R)^j.val •
        exteriorPower.ιMulti R 3 ((q ∘ b) ∘ j.succAbove)) := by
  rw [← alternateCoord_first b j q n hn u, ← alternateCoord_basis b j q]
  exact scalar_determinant b _ _

theorem det_coeff_omitted (b : Basis (Fin 4) R M) (j : Fin 4) (y : Fin 4 → M) (a : Fin 4 → R) :
    b.det (Fin.cons (∑ k, a k • y k) (y ∘ j.succAbove)) = a j * (-1 : R)^j.val * b.det y := by
  let d := b.det.curryLeft
  let D : M →ₗ[R] R :=
    { toFun := fun x => d x (j.removeNth y)
      map_add' := fun x z => congrArg (fun g : M [⋀^Fin 3]→ₗ[R] R => g (j.removeNth y)) (d.map_add x z)
      map_smul' := fun r x => congrArg (fun g : M [⋀^Fin 3]→ₗ[R] R => g (j.removeNth y)) (d.map_smul r x) }
  change D (∑ k, a k • y k) = _
  simp only [map_sum, map_smul]
  rw [Finset.sum_eq_single j]
  · have h := b.det.neg_one_pow_smul_map_insertNth j (y j) (j.removeNth y)
    rw [Fin.insertNth_self_removeNth] at h
    change a j • b.det (Matrix.vecCons (y j) (j.removeNth y)) = _
    rw [← h, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
    simp only [smul_eq_mul, mul_assoc]
  · intro k _ hk
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
    have hz : b.det (Fin.cons (y k) (j.removeNth y)) = 0 := by
      apply b.det.map_eq_zero_of_eq _ (i := 0) (j := l.succ) _ (Ne.symm (Fin.succ_ne_zero _))
      simp [Fin.removeNth, hl]
    change a k • b.det (Fin.cons (y k) (j.removeNth y)) = 0
    rw [hz, smul_zero]
  · simp

section Bezout

open Module CycleQ2LiteralThreefoldResidueMinors

variable {R M N L : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

private theorem eq_of_bezout (a c : Fin 4 → R) (h : ∑ j, c j * a j = 1)
    (u v : L) (H : ∀ j, a j • u = a j • v) : u = v := by
  calc
    u = (∑ j, c j * a j) • u := by rw [h, one_smul]
    _ = (∑ j, c j * a j) • v := by
      simp only [Finset.sum_smul, mul_smul, H]
    _ = _ := by rw [h, one_smul]

/-- Changing all four coordinates preserves an oriented hypersurface three-form
when the changes of conormal and oriented volume have the same invertible
factor. The two gradient rows need only generate the unit ideal. -/
theorem bezout_residue_change (b : Basis (Fin 4) R M) (q : M →ₗ[R] N)
    (a a' c c' : Fin 4 → R) (h : ∑ j, c j * a j = 1) (h' : ∑ j, c' j * a' j = 1)
    (y : Fin 4 → M) (g o o' : R) (hg : IsUnit g)
    (hv : o' * b.det y = g * o)
    (hn : ∑ j, a' j • y j = g • ∑ j, a j • b j)
    (hq : ∑ j, a j • q (b j) = 0)
    (z z' : ⋀[R]^3 N)
    (hz : ∀ j, a j • z = signedOmitted R (q ∘ b) j)
    (hz' : ∀ j, a' j • z' = signedOmitted R (q ∘ y) j) :
    o' • z' = o • z := by
  let n := ∑ j, a j • b j
  have hzero : q n = 0 := by simpa only [n, map_sum, map_smul] using hq
  have hc (j : Fin 4) : b.coord j n = a j := by
    simp only [n, map_sum, map_smul, Basis.coord_apply, Basis.repr_self]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Finsupp.single_eq_of_ne (Ne.symm hk)]
    · simp
  apply eq_of_bezout a' c' h'
  intro k
  let u := y ∘ k.succAbove
  let d := b.det (Fin.cons n u)
  have hw : exteriorPower.ιMulti R 3 (q ∘ u) = d • z := by
    apply eq_of_bezout a c h
    intro j
    rw [smul_comm (a j) d, hz j, ← hc j]
    exact wedge_conormal_det b j q n hzero u
  have hd : g * d = a' k * (-1 : R)^k.val * b.det y := by
    have he := det_coeff_omitted b k y a'
    rw [hn] at he
    change b.det.curryLeft (g • n) u = _ at he
    change g * (b.det.curryLeft n) u = _
    simpa only [map_smul, smul_apply, smul_eq_mul] using he
  have he : o' * (-1 : R)^k.val * d = a' k * o := by
    apply hg.mul_left_cancel
    have hs : (-1 : R)^k.val * (-1 : R)^k.val = 1 := by rw [← mul_pow]; simp
    calc
      _ = o' * (-1 : R)^k.val * (g * d) := by ring
      _ = a' k * ((-1 : R)^k.val * (-1 : R)^k.val) * (o' * b.det y) := by rw [hd]; ring
      _ = _ := by rw [hs, mul_one, hv]; ring
  rw [smul_comm (a' k) o', hz']
  change o' • ((-1 : R)^k.val • exteriorPower.ιMulti R 3 (q ∘ u)) = _
  rw [hw, smul_smul, smul_smul, he, smul_smul]

end Bezout


end CycleQ2LiteralThreefoldResidueGluing
#print axioms CycleQ2LiteralThreefoldResidueGluing.bezout_residue_change
