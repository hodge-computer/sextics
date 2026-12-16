import HodgeComputer.Constructions.DoubleOctic.Embedding

/-!
# The parameter field and the four spatial coordinates

Use the five tangent rows of the inverse Jacobian to apply the
regularity test twice. The parameter coordinate is kept constant
when differentiating in the spatial variables and in the normal row.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Tower

open DoubleOctic.Legal DoubleOctic.Pullback DoubleOctic.Embedding DoubleOctic.SeedRelation MvPolynomial
  DoubleOctic.Euler Matrix

noncomputable section

abbrev Line := MvPolynomial Unit ℂ

def tail {K : Type*} (U : Fin 6 → K) (i : Fin 4) : K := U i.succ.succ

variable {F : R} {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {U : I → K} {hf : Prime F}

def der (U : I → K) (i : I) : Derivation ℤ K K :=
  coords (dz K) (jac U)⁻¹ i

theorem acts (hj : (jac U).det ≠ 0) (j i : I) :
    der U j (U i) = if i = j then 1 else 0 :=
  row (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj)) i j

theorem ground (i : I) (a : ℂ) : der U i (algebraMap R K (C a)) = 0 := by
  rw [der, chain]
  simp [dz_map]

theorem tangent (hU : U 0 = algebraMap R K F) (hj : (jac U).det ≠ 0)
    (i : I) (hi : i ≠ 0) : der U i (algebraMap R K F) = 0 := by
  rw [← hU, acts hj, ite_eq_right (Ne.symm hi)]

theorem regular (hu : ∀ i, U i ∈ localRing K hf)
    (hi : (jac U).det⁻¹ ∈ localRing K hf) (j : I) (z : K) (hz : z ∈ localRing K hf) :
    der U j z ∈ localRing K hf :=
  DoubleOctic.Lift.coord_regular hf (DoubleOctic.Lift.inverse_regular hf hu hi) j hz

variable (k : Type) [Field k] [Algebra Line k] [IsFractionRing Line k]

def parameter := algebraMap Line k (X ())

theorem along (hU : U 0 = algebraMap R K F) (hu : ∀ i, U i ∈ localRing K hf)
    (hj : (jac U).det ≠ 0) (hi : (jac U).det⁻¹ ∈ localRing K hf) :
    ∃ φ : k →+* K, (∀ z, φ z ∈ localRing K hf) ∧
      φ (parameter k) = U 1 ∧ ∀ j : I, j ≠ 1 → ∀ z, der U j (φ z) = 0 := by
  let f : ℂ →+* K := (algebraMap R K).comp C
  have hφ (z : ℂ) : f z ∈ localRing K hf := (localRing K hf).algebraMap_mem _
  obtain ⟨φ, hreg, hp⟩ := regular_lift k f (fun _ : Unit => U 1) hφ
    (fun _ => hu 1) (fun _ => der U 1)
    (fun _ => tangent hU hj 1 (by decide)) (fun _ => regular hu hi 1)
    (fun _ z => ground 1 z) (fun j i => by simp [acts hj])
  refine ⟨φ, hreg, ?_, fun j h => fixed hp (der U j) (fun a => ground j a) ?_⟩
  · rw [parameter, hp, eval₂Hom_X']
  · intro i
    rw [acts hj, ite_eq_right (Ne.symm h)]

variable [CharZero k] (B : Type*) [Field B] [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

theorem embed (hU : U 0 = algebraMap R K F) (hu : ∀ i, U i ∈ localRing K hf)
    (hj : (jac U).det ≠ 0) (hi : (jac U).det⁻¹ ∈ localRing K hf) :
    ∃ ψ : B →+* K, (∀ z, ψ z ∈ localRing K hf) ∧
      (∀ z, der U 0 (ψ z) = 0) ∧
      (∀ (i : Fin 4) z, der U i.succ.succ (ψ z) = ψ (dx k B i z)) ∧
      ψ (algebraMap (Poly k) B (C (parameter k))) = U 1 ∧
      ψ (algebraMap (Poly k) B (C (8 : k)⁻¹)) = 8⁻¹ ∧
      ∀ i : Fin 4, ψ (algebraMap (Poly k) B (X i)) = tail U i := by
  obtain ⟨φ, hφ, hl, hfixed⟩ := along k hU hu hj hi
  have h1 (i : Fin 4) : i.succ.succ ≠ (1 : I) := by fin_cases i <;> decide
  have hx (i j : Fin 4) : der U i.succ.succ (tail U j) = if j = i then 1 else 0 := by
    simp [tail, acts hj]
  obtain ⟨ψ, hreg, hp⟩ := regular_lift B φ (tail U) hφ (fun i => hu i.succ.succ)
    (fun i => der U i.succ.succ) (fun i => tangent hU hj _ (Fin.succ_ne_zero _))
    (fun i => regular hu hi _) (fun i => hfixed _ (h1 i)) hx
  refine ⟨ψ, hreg, fixed hp _ (hfixed 0 (by decide)) ?_,
    fun i => partial_rule hp _ (hfixed _ (h1 i)) i (hx i), ?_, ?_, ?_⟩
  · intro i
    rw [tail, acts hj, ite_eq_right (Fin.succ_ne_zero _)]
  · rw [hp, eval₂Hom_C, hl]
  · rw [hp, eval₂Hom_C, map_inv₀, map_ofNat]
  · intro i
    rw [hp, eval₂Hom_X']

end
end DoubleOctic.Tower
