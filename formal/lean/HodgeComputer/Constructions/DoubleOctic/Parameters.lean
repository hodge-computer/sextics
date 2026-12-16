import HodgeComputer.Constructions.DoubleOctic.Pole
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# The polynomial chart at infinity

With u the reciprocal of the candidate primitive, localize first at
(u,x) and then at (x). The ordered variables give a regular system of
parameters for the first local ring. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Parameters

open MvPolynomial RingTheory.Sequence DoubleOctic.Pole
noncomputable section

variable {K σ : Type*} [Field K]

/-- Evaluation of the spatial variables at the origin. -/
def zeroEval (K σ : Type*) [Field K] : MvPolynomial σ K →ₐ[K] K :=
  aeval fun _ => 0

section
variable [DecidableEq σ]

/-- Set a prefix of the coordinates to zero. -/
def eraseVars (K : Type*) [Field K] (s : List σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => if i ∈ s then 0 else X i)

theorem mem_variables (s : List σ) (p : MvPolynomial σ K) :
    p ∈ Ideal.ofList (s.map X) ↔ eraseVars K s p = 0 := by
  let I : Ideal (MvPolynomial σ K) := Ideal.ofList (s.map X)
  constructor
  · suffices h : I ≤ RingHom.ker (eraseVars K s).toRingHom from fun hp => h hp
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    change eraseVars K s (X i) = 0
    simp [eraseVars, hi]
  · intro hp
    let q := Ideal.Quotient.mk I
    have eq : q = q.comp (eraseVars K s).toRingHom := by
      apply ringHom_ext
      · intro r
        simp [eraseVars, algebraMap_eq]
      · intro i
        by_cases h : i ∈ s
        · have hi : X i ∈ I := Ideal.subset_span (List.mem_map.mpr ⟨i, h, rfl⟩)
          simp [q, eraseVars, h, Ideal.Quotient.eq_zero_iff_mem.mpr hi]
        · simp [eraseVars, h]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [eq, RingHom.comp_apply]
    exact (congrArg q hp).trans (map_zero _)

/-- A list of distinct variables is weakly regular. -/
theorem variables_regular (K : Type*) [Field K] (s : List σ) (hs : s.Nodup) :
    IsWeaklyRegular (MvPolynomial σ K) (s.map (X (R := K))) := by
  constructor
  intro i hi
  have hi' : i < s.length := by simpa using hi
  have hni : s[i] ∉ s.take i := by
    intro h
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    rw [List.getElem_take] at e
    obtain rfl := hs.getElem_inj_iff.mp e
    simp at hj
  rw [← List.map_take, List.getElem_map, Ideal.smul_eq_mul, Ideal.mul_top]
  apply (isSMulRegular_on_quot_iff_lsmul_comap_le _ _).mpr
  intro z hz
  change X s[i] * z ∈ Ideal.ofList ((s.take i).map X) at hz
  rw [mem_variables, map_mul] at hz
  have he : eraseVars K (s.take i) (X s[i]) = X s[i] := by simp [eraseVars, hni]
  rw [he] at hz
  exact (mem_variables _ _).mpr ((mul_eq_zero.mp hz).resolve_left (X_ne_zero _))

end

theorem all_variables [Fintype σ] :
    ∃ s : List (MvPolynomial σ K), IsWeaklyRegular (MvPolynomial σ K) s ∧
      Ideal.ofList s = RingHom.ker (zeroEval K σ).toRingHom := by
  classical
  let t := (Finset.univ : Finset σ).toList
  refine ⟨t.map X, variables_regular _ t (Finset.nodup_toList _), ?_⟩
  have e : (eraseVars K t).toRingHom = C.comp (zeroEval K σ).toRingHom := by
    apply ringHom_ext
    · intro a
      simp [eraseVars, zeroEval, algebraMap_eq]
    · intro i
      simp [eraseVars, t, zeroEval]
  rw [← RingHom.ker_comp_of_injective (zeroEval K σ).toRingHom
    (C_injective (σ := σ) (R := K)), ← e]
  ext p
  exact mem_variables _ _

/-- Separate the parameter u from the spatial coordinates. -/
theorem chart_variables [Fintype σ] :
    ∃ s : List (Polynomial (MvPolynomial σ K)),
      IsWeaklyRegular (Polynomial (MvPolynomial σ K)) s ∧
        Ideal.ofList s = origin (zeroEval K σ) := by
  obtain ⟨s, hs, he⟩ := all_variables (K := K) (σ := Option σ)
  let e := optionEquivLeft K σ
  let i := e.toRingEquiv.toRingHom
  refine ⟨s.map i, ?_, ?_⟩
  · refine (AddEquiv.isWeaklyRegular_congr (e := e.toRingEquiv.toAddEquiv) ?_).mp hs
    refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr ?_)
    intro r _ x
    exact map_mul e r x
  · let g := (zeroEval K σ).toRingHom.comp Polynomial.constantCoeff
    have eq : (zeroEval K (Option σ)).toRingHom = g.comp i := by
      apply ringHom_ext
      · intro a
        change zeroEval K (Option σ) (C a) = zeroEval K σ (Polynomial.constantCoeff (e (C a)))
        simp [e, zeroEval]
      · intro j
        change zeroEval K (Option σ) (X j) = zeroEval K σ (Polynomial.constantCoeff (e (X j)))
        cases j <;> simp [e, zeroEval]
    rw [← Ideal.map_ofList, he, eq]
    exact Ideal.map_comap_of_surjective i e.surjective (RingHom.ker g)

/-- The regular parameters generate the maximal ideal after localization. -/
theorem parameters [Fintype σ] (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra (Polynomial (MvPolynomial σ K)) R]
    [IsLocalization.AtPrime R (origin (zeroEval K σ))] :
    ∃ s : List R, IsWeaklyRegular R s ∧ Ideal.ofList s = IsLocalRing.maximalIdeal R := by
  obtain ⟨s, hs, he⟩ := chart_variables (K := K) (σ := σ)
  refine ⟨_, hs.of_isLocalization R (origin (zeroEval K σ)).primeCompl, ?_⟩
  rw [← Ideal.map_ofList, he, IsLocalization.AtPrime.map_eq_maximalIdeal]

end
end DoubleOctic.Parameters
