import HodgeComputer.Constructions.HoldoutCover.FiniteResidueClearing
import HodgeComputer.Constructions.HoldoutCover.HomogeneousCertificate
import HodgeComputer.Constructions.HoldoutCover.PolynomialFamilyBridge
import Proposal.GenusOneReduction
import Proposal.ReflectionQuotient

/-!
End-to-end genus-one residue pipeline for `reflection-coupled-residual`.

This module assembles the complete bridge from a dominant genus-one curve family
`w^2 = x^4 + p x^2 + q x + r` covering the physical sextic fourfold `X = {F = 0}`
all the way to `HodgeComputer.HasCertificate HodgeSubmission.F 1 HodgeSubmission.A`.

### Proved (zero `sorry`)
- Exact deck-involution parity theorem (`DividedConicGenusOneCover.normalSourceDensity_odd`
  and `normalSourceDensity_eq_div_two_w`): the full normal source density
  (determinant variations, source jet, and Hessian correction) is strictly odd
  under `w ↦ -w`, so it has the exact form `p_A / (2 w)` with `σ(p_A) = p_A`.
- Constructive `fqlx` C1 → R1 reduction (`holomorphicReduction_of_twoCoeff`):
  given any two-coefficient compact reduction `(c_0 + c_1 (x^2 + p/6)) / w`,
  subtracting `secondKindField / w` eliminates `c_1` and produces a single
  time-constant holomorphic remainder `R_* / w` (`D_x R_* = 0`).
- Rolling-wheel and non-resonant Euler sufficiency theorems
  (`compactPrimitive_of_rollingWheel`, `compactPrimitive_of_nonresonant_euler`).
- Full Piola + trace descent + legal denominator clearing + homogenization
  closure (`certificate_of_genusOne_primitives`): any `GenusOneCoverFamily`
  equipped with a `HolomorphicReduction` and a `CompactPrimitive` produces
  `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`.

### Open milestones (`sorry`, isolated at the bottom of this file)
1. `open_divided_conic_genus_one_cover`: formalize `fqlx` C1's divided-conic
   incidence lift to a concrete `DividedConicGenusOneCover`.
2. `open_infinity_tail_cancellation`: formalize `fqlx` C1's polynomial-exact and
   `Y0 = 0` normal-transgression infinity cancellation to a
   `TwoCoeffCompactReduction`.
3. `open_compact_holomorphic_primitive`: the core mathematically open problem —
   solving `div_5(C_comp) = R_* / w` on the genus-one cover.
-/

set_option autoImplicit false
noncomputable section

namespace ReflectionCoupledResidual

open MvPolynomial HoldoutConstruction
open scoped BigOperators

section GenusOneStructures

/-- A dominant genus-one curve family `w^2 = x^4 + p x^2 + q x + r` covering the
physical sextic fourfold `X = {F = 0}`, with depressed quartic coordinate
derivations `D = (∂_a, ∂_p, ∂_q, ∂_r, ∂_x)`, a normal vector `ψ`, and an
invertible evaluation matrix `M`. -/
structure GenusOneCoverFamily where
  L : Type
  [fieldL : Field L]
  [charZeroL : CharZero L]
  [algL : Algebra PhysicalField L]
  [finL : FiniteDimensional PhysicalField L]
  a : L
  p : L
  q : L
  r : L
  x : L
  w : L
  w_ne_zero : w ≠ 0
  cover_eq : w ^ 2 = depressedQuartic p q r x
  D : Fin 5 → Derivation ℤ L L
  D_commute : ∀ i j : Fin 5, Function.Commute (D i) (D j)
  D_coords : DepressedQuarticDerivations D a p q r x
  D_const : ∀ (i : Fin 5) (c : ℂ),
    D i (finiteQuotientEvaluation (K := PhysicalField) (L := L) physicalProj (C c)) = 0
  cover_Y2 :
    finiteQuotientEvaluation (K := PhysicalField) (L := L) physicalProj (X 5) = w
  ψ : Fin 6 → L
  normal_pairing :
    (∑ j : Fin 6,
      finiteQuotientEvaluation (K := PhysicalField) (L := L) physicalProj
        (pderiv j physicalF) * ψ j) = 1
  M : Matrix (Fin 6) (Fin 6) L
  M_col0 : ∀ j : Fin 6, M j 0 = ψ j
  M_colSucc : ∀ (k : Fin 6) (i : Fin 5),
    M k i.succ =
      D i (finiteQuotientEvaluation (K := PhysicalField) (L := L) physicalProj (X k))
  M_det_ne_zero : M.det ≠ 0

attribute [instance] GenusOneCoverFamily.fieldL GenusOneCoverFamily.charZeroL
  GenusOneCoverFamily.algL GenusOneCoverFamily.finL

namespace GenusOneCoverFamily

/-- The canonical evaluation homomorphism `ℂ[X0, ..., Y2] →+* G.L` factoring
through the physical sextic function field `PhysicalField`. -/
def ρ (G : GenusOneCoverFamily) : HodgeComputer.Sextic.Poly →+* G.L :=
  finiteQuotientEvaluation (K := PhysicalField) (L := G.L) physicalProj

/-- Physical gradient vector `g_j = ρ(∂_j F)` in `G.L`. -/
def grad (G : GenusOneCoverFamily) (j : Fin 6) : G.L :=
  G.ρ (pderiv j physicalF)

/-- Physical Hessian matrix `H_{jk} = ρ(∂_k ∂_j F)` in `G.L`. -/
def hess (G : GenusOneCoverFamily) (j k : Fin 6) : G.L :=
  G.ρ (pderiv k (pderiv j physicalF))

/-- Source jet `b_j = ρ(∂_j A)` for `A = X0^3 * Y0^3`. -/
def sourceGrad (G : GenusOneCoverFamily) (j : Fin 6) : G.L :=
  G.ρ (pderiv j (residualSource (R := ℂ)))

/-- Evaluated target numerator `B = ρ(A)`. -/
def sourceVal (G : GenusOneCoverFamily) : G.L :=
  G.ρ (residualSource (R := ℂ))

/-- The exact normal source density from `HoldoutConstruction.normal_density_formula`,
retaining the evaluation determinant, source jet, normal-vector variations, and
Hessian correction (`fqlx` C1's `p_A / (2 w)`). -/
def normalSourceDensity (G : GenusOneCoverFamily) : G.L :=
  G.M.det * (∑ j : Fin 6, G.ψ j * G.sourceGrad j) +
    G.sourceVal * ((∑ i : Fin 5, (G.M.updateCol i.succ (fun j => G.D i (G.ψ j))).det) -
      G.M.det * (∑ j : Fin 6, ∑ k : Fin 6, G.ψ j * G.hess j k * G.ψ k))

theorem ρ_physicalF (G : GenusOneCoverFamily) : G.ρ physicalF = 0 := by
  change algebraMap PhysicalField G.L (algebraMap PhysicalRing PhysicalField (physicalProj physicalF)) = 0
  rw [(physicalProj_kernel physicalF).mpr (dvd_refl _), map_zero, map_zero]

theorem grad_zero_ne_zero (G : GenusOneCoverFamily) : G.grad 0 ≠ 0 := by
  change algebraMap PhysicalField G.L
    (algebraMap PhysicalRing PhysicalField (physicalProj (pderiv 0 physicalF))) ≠ 0
  exact (map_ne_zero (algebraMap PhysicalField G.L)).2 physical_normal_ne_zero

end GenusOneCoverFamily

/-- A dominant genus-one cover carrying the `Y2`-reflection deck involution
`σ : w ↦ -w` and `σ`-equivariant normal `ψ` (`fqlx` C1's divided-conic cover). -/
structure DividedConicGenusOneCover extends GenusOneCoverFamily where
  σ : L ≃+* L
  σ_w : σ w = -w
  σ_C : ∀ c : ℂ, σ (toGenusOneCoverFamily.ρ (C c)) = toGenusOneCoverFamily.ρ (C c)
  σ_X : ∀ k : Fin 6,
    σ (toGenusOneCoverFamily.ρ (X k)) =
      (if k = 5 then -1 else 1) * toGenusOneCoverFamily.ρ (X k)
  σ_ψ : ∀ k : Fin 6, σ (ψ k) = (if k = 5 then -1 else 1) * ψ k
  σ_D : ∀ (i : Fin 5) (y : L), σ (D i y) = D i (σ y)

namespace DividedConicGenusOneCover

private def rowSign (L : Type*) [Ring L] (j : Fin 6) : L :=
  if j = 5 then -1 else 1

private theorem rowSign_sq (L : Type*) [Ring L] (j : Fin 6) :
    rowSign L j * rowSign L j = 1 := by
  by_cases hj : j = 5 <;> simp [rowSign, hj]

private theorem σ_ρ_eq_signChange (G : DividedConicGenusOneCover)
    (P : HodgeComputer.Sextic.Poly) :
    G.σ (G.ρ P) = G.ρ (HodgeComputer.signChange reflSign P) := by
  have h : G.σ.toRingHom.comp G.ρ = G.ρ.comp (HodgeComputer.signChange reflSign) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        HodgeComputer.signChange_C, G.σ_C c]
    · intro k
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        HodgeComputer.signChange_X, map_mul, G.σ_X k]
      fin_cases k <;> simp [reflSign]
  exact congrArg (fun f : HodgeComputer.Sextic.Poly →+* G.L => f P) h

private theorem σ_M_entry (G : DividedConicGenusOneCover) (j k : Fin 6) :
    G.σ (G.M j k) = rowSign G.L j * G.M j k := by
  induction k using Fin.cases with
  | zero =>
    rw [G.M_col0]
    exact G.σ_ψ j
  | succ i =>
    rw [G.M_colSucc, G.σ_D]
    change G.D i (G.σ (G.ρ (X j))) = rowSign G.L j * G.D i (G.ρ (X j))
    rw [G.σ_X j]
    by_cases hj : j = 5
    · simp only [rowSign, hj, ↓reduceIte, neg_mul, one_mul, map_neg]
    · simp only [rowSign, hj, ↓reduceIte, one_mul]

private theorem det_scale_last_row {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R) :
    (Matrix.of fun j k => rowSign R j * A j k).det = -A.det := by
  have heq : (Matrix.of fun j k => rowSign R j * A j k) =
      A.updateRow 5 ((-1 : R) • A 5) := by
    ext j k
    by_cases hj : j = 5
    · subst hj; simp [rowSign]
    · simp [rowSign, hj]
  rw [heq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  ring

theorem σ_M_det (G : DividedConicGenusOneCover) : G.σ G.M.det = -G.M.det := by
  have hmap : G.σ.toRingHom.mapMatrix G.M =
      Matrix.of fun j k => rowSign G.L j * G.M j k := by
    ext j k
    exact G.σ_M_entry j k
  rw [show G.σ G.M.det = G.σ.toRingHom G.M.det from rfl, RingHom.map_det, hmap]
  exact det_scale_last_row G.M

theorem σ_updateCol_det (G : DividedConicGenusOneCover) (i : Fin 5) :
    G.σ ((G.M.updateCol i.succ (fun j => G.D i (G.ψ j))).det) =
      -(G.M.updateCol i.succ (fun j => G.D i (G.ψ j))).det := by
  let A := G.M.updateCol i.succ (fun j => G.D i (G.ψ j))
  have hmap : G.σ.toRingHom.mapMatrix A =
      Matrix.of fun j k => rowSign G.L j * A j k := by
    ext j k
    change G.σ (A j k) = rowSign G.L j * A j k
    by_cases hk : k = i.succ
    · subst hk
      simp only [A, Matrix.updateCol_self, G.σ_D, G.σ_ψ j]
      by_cases hj : j = 5
      · simp only [rowSign, hj, ↓reduceIte, neg_mul, one_mul, map_neg]
      · simp only [rowSign, hj, ↓reduceIte, one_mul]
    · simp only [A, Matrix.updateCol_ne hk]
      exact G.σ_M_entry j k
  rw [show G.σ A.det = G.σ.toRingHom A.det from rfl, RingHom.map_det, hmap]
  exact det_scale_last_row A

private theorem reflSign_val (G : DividedConicGenusOneCover) (j : Fin 6) :
    G.ρ (C (reflSign j)) = rowSign G.L j := by
  fin_cases j <;> simp [reflSign, rowSign]

theorem σ_sourceVal (G : DividedConicGenusOneCover) :
    G.σ G.sourceVal = G.sourceVal := by
  unfold GenusOneCoverFamily.sourceVal
  rw [G.σ_ρ_eq_signChange, ← protected_A, signChange_refl_A, protected_A]

theorem σ_sourceGrad (G : DividedConicGenusOneCover) (j : Fin 6) :
    G.σ (G.sourceGrad j) = rowSign G.L j * G.sourceGrad j := by
  unfold GenusOneCoverFamily.sourceGrad
  rw [G.σ_ρ_eq_signChange]
  have hpd := HodgeComputer.pderiv_signChange reflSign j (residualSource (R := ℂ))
  have hA : HodgeComputer.signChange reflSign (residualSource (R := ℂ)) =
      residualSource (R := ℂ) := by
    simpa [protected_A] using signChange_refl_A
  rw [hA] at hpd
  have hmul : C (reflSign j) * pderiv j (residualSource (R := ℂ)) =
      HodgeComputer.signChange reflSign (pderiv j (residualSource (R := ℂ))) := by
    have hsq : (C (reflSign j) : HodgeComputer.Sextic.Poly) * C (reflSign j) = 1 := by
      rw [← map_mul, reflSign_sq j, map_one]
    calc
      C (reflSign j) * pderiv j (residualSource (R := ℂ))
          = C (reflSign j) * (C (reflSign j) *
              HodgeComputer.signChange reflSign (pderiv j (residualSource (R := ℂ)))) := by
            rw [← hpd]
      _ = (C (reflSign j) * C (reflSign j)) *
            HodgeComputer.signChange reflSign (pderiv j (residualSource (R := ℂ))) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [← hmul, map_mul, G.reflSign_val j]

theorem σ_hess (G : DividedConicGenusOneCover) (j k : Fin 6) :
    G.σ (G.hess j k) = rowSign G.L j * rowSign G.L k * G.hess j k := by
  unfold GenusOneCoverFamily.hess
  rw [G.σ_ρ_eq_signChange]
  have hF : HodgeComputer.signChange reflSign physicalF = physicalF := by
    simpa [protected_F] using signChange_refl_F
  have hpd1 := HodgeComputer.pderiv_signChange reflSign j physicalF
  rw [hF] at hpd1
  have hpd2 := HodgeComputer.pderiv_signChange reflSign k (pderiv j physicalF)
  have h1 : HodgeComputer.signChange reflSign (pderiv j physicalF) =
      C (reflSign j) * pderiv j physicalF := by
    have hsq : (C (reflSign j) : HodgeComputer.Sextic.Poly) * C (reflSign j) = 1 := by
      rw [← map_mul, reflSign_sq j, map_one]
    calc
      HodgeComputer.signChange reflSign (pderiv j physicalF)
          = (C (reflSign j) * C (reflSign j)) *
              HodgeComputer.signChange reflSign (pderiv j physicalF) := by rw [hsq, one_mul]
      _ = C (reflSign j) * (C (reflSign j) *
            HodgeComputer.signChange reflSign (pderiv j physicalF)) := by ring
      _ = C (reflSign j) * pderiv j physicalF := by rw [← hpd1]
  rw [h1, pderiv_C_mul] at hpd2
  have h2 : HodgeComputer.signChange reflSign (pderiv k (pderiv j physicalF)) =
      C (reflSign j) * C (reflSign k) * pderiv k (pderiv j physicalF) := by
    have hsq : (C (reflSign k) : HodgeComputer.Sextic.Poly) * C (reflSign k) = 1 := by
      rw [← map_mul, reflSign_sq k, map_one]
    calc
      HodgeComputer.signChange reflSign (pderiv k (pderiv j physicalF))
          = (C (reflSign k) * C (reflSign k)) *
              HodgeComputer.signChange reflSign (pderiv k (pderiv j physicalF)) := by
            rw [hsq, one_mul]
      _ = C (reflSign k) * (C (reflSign k) *
            HodgeComputer.signChange reflSign (pderiv k (pderiv j physicalF))) := by ring
      _ = C (reflSign k) * (C (reflSign j) * pderiv k (pderiv j physicalF)) := by rw [← hpd2]
      _ = C (reflSign j) * C (reflSign k) * pderiv k (pderiv j physicalF) := by ring
  rw [h2, map_mul, map_mul, G.reflSign_val j, G.reflSign_val k]

/-- Deck-parity theorem (`fqlx` C1): the full normal source density on the
divided-conic genus-one cover is strictly odd under `σ : w ↦ -w`. -/
theorem normalSourceDensity_odd (G : DividedConicGenusOneCover) :
    G.σ G.normalSourceDensity = -G.normalSourceDensity := by
  unfold GenusOneCoverFamily.normalSourceDensity
  simp only [map_add, map_sub, map_mul, map_sum, G.σ_M_det, G.σ_sourceVal,
    G.σ_updateCol_det, G.σ_ψ, G.σ_sourceGrad, G.σ_hess]
  have hsum1 :
      (∑ j : Fin 6, (if j = 5 then (-1 : G.L) else 1) * G.ψ j *
        (rowSign G.L j * G.sourceGrad j)) =
      ∑ j : Fin 6, G.ψ j * G.sourceGrad j := by
    apply Finset.sum_congr rfl
    intro j _
    change rowSign G.L j * G.ψ j * (rowSign G.L j * G.sourceGrad j) = _
    calc
      rowSign G.L j * G.ψ j * (rowSign G.L j * G.sourceGrad j)
          = (rowSign G.L j * rowSign G.L j) * (G.ψ j * G.sourceGrad j) := by ring
      _ = G.ψ j * G.sourceGrad j := by rw [rowSign_sq, one_mul]
  have hsum2 :
      (∑ j : Fin 6, ∑ k : Fin 6,
        (if j = 5 then (-1 : G.L) else 1) * G.ψ j *
          (rowSign G.L j * rowSign G.L k * G.hess j k) *
          ((if k = 5 then (-1 : G.L) else 1) * G.ψ k)) =
      ∑ j : Fin 6, ∑ k : Fin 6, G.ψ j * G.hess j k * G.ψ k := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    change rowSign G.L j * G.ψ j * (rowSign G.L j * rowSign G.L k * G.hess j k) *
      (rowSign G.L k * G.ψ k) = _
    calc
      rowSign G.L j * G.ψ j * (rowSign G.L j * rowSign G.L k * G.hess j k) *
          (rowSign G.L k * G.ψ k)
          = (rowSign G.L j * rowSign G.L j) * (rowSign G.L k * rowSign G.L k) *
              (G.ψ j * G.hess j k * G.ψ k) := by ring
      _ = G.ψ j * G.hess j k * G.ψ k := by rw [rowSign_sq, rowSign_sq, one_mul, one_mul]
  rw [hsum1, hsum2, Finset.sum_neg_distrib]
  ring

/-- Every divided-conic normal source density has the exact `fqlx` C1 form
`p_A / (2 w)` with `σ`-even numerator `p_A`. -/
theorem normalSourceDensity_eq_div_two_w (G : DividedConicGenusOneCover) :
    ∃ pA : G.L, G.σ pA = pA ∧ G.normalSourceDensity = pA / (2 * G.w) := by
  refine ⟨2 * G.w * G.normalSourceDensity, ?_, ?_⟩
  · simp only [map_mul, map_ofNat, G.σ_w, G.normalSourceDensity_odd]
    ring
  · have h2 : (2 : G.L) ≠ 0 := by norm_num
    field_simp [h2, G.w_ne_zero]

end DividedConicGenusOneCover

/-- `fqlx` C1's two-coefficient compact reduction on a genus-one cover:
explicit rational currents cancel all polynomial-exact and infinity terms,
leaving `(c_0 + c_1 (x^2 + p/6)) / w` with `x`-constant coefficients. -/
structure TwoCoeffCompactReduction (G : GenusOneCoverFamily) where
  partialCurrent : Fin 5 → G.L
  c0 : G.L
  c1 : G.L
  c0_time_constant : G.D 4 c0 = 0
  c1_time_constant : G.D 4 c1 = 0
  splitting :
    G.normalSourceDensity =
      fieldDivergence G.D partialCurrent + (c0 + c1 * (G.x ^ 2 + G.p / 6)) / G.w

/-- `fqlx` R1's single-holomorphic-coefficient reduction:
`normalSourceDensity = div_5(C_part) + R_* / w` with `D_x R_* = 0`. -/
structure HolomorphicReduction (G : GenusOneCoverFamily) where
  partialCurrent : Fin 5 → G.L
  holomorphicRemainder : G.L
  remainder_time_constant : G.D 4 holomorphicRemainder = 0
  splitting :
    G.normalSourceDensity =
      fieldDivergence G.D partialCurrent + holomorphicRemainder / G.w

/-- A compact primitive eliminating the remaining single holomorphic coefficient
`R_* / w` on the genus-one cover. -/
structure CompactPrimitive (G : GenusOneCoverFamily) (H : HolomorphicReduction G) where
  compactCurrent : Fin 5 → G.L
  eliminates : fieldDivergence G.D compactCurrent = H.holomorphicRemainder / G.w

end GenusOneStructures

section ProvedReductionsAndClosure

/-- Constructive `fqlx` C1 → R1 reduction: any two-coefficient compact reduction
reduces explicitly (with zero `sorry`) to a single time-constant holomorphic
coefficient `R_* / w` via the Gauss-Manin current `secondKindField / w`. -/
def holomorphicReduction_of_twoCoeff (G : GenusOneCoverFamily)
    (T : TwoCoeffCompactReduction G) : HolomorphicReduction G where
  partialCurrent := fun α =>
    T.partialCurrent α + secondKindField G.p G.q G.r G.x T.c1 α / G.w
  holomorphicRemainder := reducedHolomorphicCoeff G.D G.p G.q G.r T.c0 T.c1
  remainder_time_constant :=
    reducedHolomorphicCoeff_time_constant G.D G.D_commute G.D_coords
      T.c0_time_constant T.c1_time_constant
  splitting := by
    have hadd :
        fieldDivergence G.D
            (fun α => T.partialCurrent α + secondKindField G.p G.q G.r G.x T.c1 α / G.w) =
          fieldDivergence G.D T.partialCurrent +
            fieldDivergence G.D (fun α => secondKindField G.p G.q G.r G.x T.c1 α / G.w) := by
      simp only [fieldDivergence, map_add, Finset.sum_add_distrib]
    rw [hadd, add_assoc, ← secondKind_reduction_div_w G.D G.D_coords G.w_ne_zero G.cover_eq
      T.c1_time_constant]
    exact T.splitting

/-- `fqlx` R1 rolling-wheel sufficiency: solving `T(h) + V(k) = R_*` with
`D_x k = 0` (in particular for `h, k ∈ E`) immediately supplies a `CompactPrimitive`. -/
def compactPrimitive_of_rollingWheel (G : GenusOneCoverFamily)
    (H : HolomorphicReduction G) (h k : G.L)
    (hk : G.D 4 k = 0)
    (heq : T_deriv G.D h + V_deriv G.D G.p G.q G.r k = H.holomorphicRemainder) :
    CompactPrimitive G H where
  compactCurrent := fun α => rollingWheelField G.p G.q G.r G.x h k α / G.w
  eliminates := by
    rw [rollingWheel_div5_div_w G.D G.D_coords G.w_ne_zero G.cover_eq hk, heq]

/-- Non-resonant Euler sufficiency: if `R_*` is Euler-homogeneous of constant
weighted `(p, q, r)`-degree `d ≠ -8`, the weighted scaling current immediately
supplies a `CompactPrimitive`. -/
def compactPrimitive_of_nonresonant_euler (G : GenusOneCoverFamily)
    (H : HolomorphicReduction G) (d : G.L)
    (hd_const : ∀ i : Fin 5, G.D i d = 0)
    (heuler : eulerPQR G.D G.p G.q G.r H.holomorphicRemainder = d * H.holomorphicRemainder)
    (hnonres : d + 8 ≠ 0) :
    CompactPrimitive G H where
  compactCurrent := fun α =>
    scalingField G.p G.q G.r G.x (H.holomorphicRemainder / (d + 8)) α / G.w
  eliminates :=
    scalingField_primitive_of_nonresonant G.D G.D_coords G.w_ne_zero G.cover_eq
      H.remainder_time_constant hd_const heuler hnonres

/-- Core Piola transport theorem: combining `H.partialCurrent` and
`C.compactCurrent` solves the exact physical residue divergence equation on
`G.L` for `(physicalF, residualSource)`. -/
theorem residue_solution_of_genusOne_primitives
    (G : GenusOneCoverFamily) (H : HolomorphicReduction G) (C : CompactPrimitive G H) :
    let E := fun i : Fin 5 =>
      residueTangent physicalProj physicalProj_surjective (integerPartial 0)
        (integerPartial i.succ) physicalF physicalProj_kernel physical_normal_ne_zero
    let E' := fun i : Fin 5 => extendFiniteDerivation (L := G.L) (E i)
    ∃ w : Fin 5 → G.L,
      algebraMap PhysicalField G.L
        ((algebraMap PhysicalRing PhysicalField
            (physicalProj (integerPartial 0 (residualSource (R := ℂ)))) *
          algebraMap PhysicalRing PhysicalField
            (physicalProj (integerPartial 0 physicalF)) -
          algebraMap PhysicalRing PhysicalField
            (physicalProj (residualSource (R := ℂ))) *
          algebraMap PhysicalRing PhysicalField
            (physicalProj (integerPartial 0 (integerPartial 0 physicalF)))) /
          (algebraMap PhysicalRing PhysicalField
            (physicalProj (integerPartial 0 physicalF))) ^ 2) +
        ∑ i : Fin 5, (E' i (w i) -
          w i * E' i (algebraMap PhysicalField G.L
            (algebraMap PhysicalRing PhysicalField
              (physicalProj (integerPartial 0 physicalF)))) /
            algebraMap PhysicalField G.L
              (algebraMap PhysicalRing PhysicalField
                (physicalProj (integerPartial 0 physicalF)))) = 0 := by
  intro E E'
  let N : Matrix (Fin 6) (Fin 6) G.L := G.M⁻¹
  have hunit : IsUnit G.M.det := isUnit_iff_ne_zero.mpr G.M_det_ne_zero
  have hMN : G.M * N = 1 := Matrix.mul_nonsing_inv G.M hunit
  have hNM : N * G.M = 1 := Matrix.nonsing_inv_mul G.M hunit
  have hchain (i : Fin 5) (P : HodgeComputer.Sextic.Poly) :
      G.D i (G.ρ P) = ∑ j : Fin 6, G.ρ (pderiv j P) * G.D i (G.ρ (X j)) :=
    derivation_polynomial_ringHom_chain (G.D i) G.ρ (G.D_const i) P
  have hgM : ∀ j : Fin 6, (∑ k : Fin 6, G.grad k * G.M k j) = if j = 0 then 1 else 0 := by
    intro j
    induction j using Fin.cases with
    | zero =>
      simpa only [GenusOneCoverFamily.grad, GenusOneCoverFamily.ρ, G.M_col0, ↓reduceIte] using
        G.normal_pairing
    | succ i =>
      have h := hchain i physicalF
      rw [G.ρ_physicalF, map_zero] at h
      simpa only [GenusOneCoverFamily.grad, GenusOneCoverFamily.ρ, Fin.succ_ne_zero, ↓reduceIte,
        G.M_colSucc] using h.symm
  have hN : ∀ j : Fin 6, N 0 j = G.grad j := inverse_normal_row G.M N G.grad hMN hgM
  have hg : ∀ (i : Fin 5) (j : Fin 6),
      G.D i (G.grad j) = ∑ k : Fin 6, G.hess j k * G.M k i.succ := by
    intro i j
    simpa only [GenusOneCoverFamily.grad, GenusOneCoverFamily.hess, GenusOneCoverFamily.ρ,
      G.M_colSucc] using hchain i (pderiv j physicalF)
  have hE (i : Fin 5) (P : HodgeComputer.Sextic.Poly) :
      E' i (G.ρ P) = G.ρ (pderiv i.succ P) -
        G.ρ (pderiv i.succ physicalF) / G.ρ (pderiv 0 physicalF) * G.ρ (pderiv 0 P) := by
    change extendFiniteDerivation (L := G.L) (E i)
      (algebraMap PhysicalField G.L (algebraMap PhysicalRing PhysicalField (physicalProj P))) = _
    rw [extendFiniteDerivation_apply]
    refine (congrArg (algebraMap PhysicalField G.L)
      (residueTangent_apply physicalProj physicalProj_surjective (integerPartial 0)
        (integerPartial i.succ) physicalF physicalProj_kernel physical_normal_ne_zero P)).trans ?_
    simp only [map_sub, map_mul, map_div₀]
    rfl
  have htan : ∀ (j : Fin 5) (y : G.L),
      E' j y = ∑ i : Fin 5, tangentInverse N G.grad i j * G.D i y :=
    finite_quotient_tangent_chain (K := PhysicalField) physicalProj physicalProj_surjective
      physicalF G.D E' G.M N G.ψ hMN hN G.M_col0 G.M_colSucc G.grad_zero_ne_zero G.D_const hE
  have hmixed : ∀ (i j k : Fin 5), G.D k (G.M j.succ i.succ) = G.D i (G.M j.succ k.succ) := by
    intro i j k
    rw [G.M_colSucc, G.M_colSucc]
    exact G.D_commute k i (G.ρ (X j.succ))
  have hb : ∀ j : Fin 5,
      E' j G.sourceVal = G.sourceGrad j.succ - (G.grad j.succ / G.grad 0) * G.sourceGrad 0 :=
    fun j => hE j (residualSource (R := ℂ))
  have hH : ∀ j : Fin 5,
      E' j (G.grad 0) = G.hess j.succ 0 - (G.grad j.succ / G.grad 0) * G.hess 0 0 := by
    intro j
    dsimp only [GenusOneCoverFamily.grad, GenusOneCoverFamily.hess]
    rw [hE j, pderiv_commute j.succ 0 physicalF]
  have hdens := normal_density_formula G.D E' G.M N G.hess G.grad G.ψ G.sourceGrad G.sourceVal
    G.grad_zero_ne_zero hMN hN G.M_col0 G.normal_pairing hg htan hb hH
  let u : Fin 5 → G.L := fun α => -(H.partialCurrent α + C.compactCurrent α)
  have hu : fieldDivergence G.D u = -G.normalSourceDensity := by
    have hdiv_u : fieldDivergence G.D u =
        -(fieldDivergence G.D H.partialCurrent + fieldDivergence G.D C.compactCurrent) := by
      simp only [u, fieldDivergence, map_neg, map_add, Finset.sum_neg_distrib,
        Finset.sum_add_distrib]
    rw [hdiv_u, C.eliminates, ← H.splitting]
  let z : Fin 5 → G.L := fun j => ∑ i : Fin 5, (u i / G.M.det) * G.M j.succ i.succ
  have hz : residueDivergence E' (G.grad 0) z = fieldDivergence G.D u / G.M.det :=
    residue_piola G.D E' (G.M.submatrix Fin.succ Fin.succ) (tangentInverse N G.grad)
      (G.grad 0) G.M.det G.grad_zero_ne_zero G.M_det_ne_zero
      (normal_matrix_determinant G.M G.grad hgM)
      (tangentInverse_right G.M N G.grad G.ψ G.grad_zero_ne_zero hMN hN G.M_col0)
      (tangentInverse_left G.M N G.grad G.grad_zero_ne_zero hNM hN)
      htan hmixed u
  let w : Fin 5 → G.L := fun j => G.sourceVal * G.ψ j.succ + z j
  refine ⟨w, ?_⟩
  have hres :
      (G.sourceGrad 0 / G.grad 0 - G.sourceVal * G.hess 0 0 / (G.grad 0) ^ 2) +
        residueDivergence E' (G.grad 0) w = 0 := by
    have hadd : residueDivergence E' (G.grad 0) w =
        residueDivergence E' (G.grad 0) (fun j => G.sourceVal * G.ψ j.succ) +
          residueDivergence E' (G.grad 0) z :=
      residueDivergence_add E' (G.grad 0) (fun j => G.sourceVal * G.ψ j.succ) z
    rw [hadd, hz, hu]
    have hdiv_dens :
        (G.sourceGrad 0 / G.grad 0 - G.sourceVal * G.hess 0 0 / (G.grad 0) ^ 2) +
          residueDivergence E' (G.grad 0) (fun j => G.sourceVal * G.ψ j.succ) =
        G.normalSourceDensity / G.M.det := by
      rw [eq_div_iff G.M_det_ne_zero, mul_comm]
      exact hdens
    linear_combination hdiv_dens
  have hs :
      G.sourceGrad 0 / G.grad 0 - G.sourceVal * G.hess 0 0 / (G.grad 0) ^ 2 =
        (G.sourceGrad 0 * G.grad 0 - G.sourceVal * G.hess 0 0) / (G.grad 0) ^ 2 := by
    field_simp [G.grad_zero_ne_zero]
  rw [hs] at hres
  convert hres using 1
  simp only [GenusOneCoverFamily.grad, GenusOneCoverFamily.hess,
    GenusOneCoverFamily.sourceGrad, GenusOneCoverFamily.sourceVal,
    GenusOneCoverFamily.ρ, finiteQuotientEvaluation, RingHom.comp_apply,
    map_sub, map_mul, map_pow, map_inv₀, integerPartial_apply,
    residueDivergence, fieldDivergence, Finset.sum_sub_distrib,
    div_eq_mul_inv, Finset.sum_mul]

/-- Target-independent bridge from any finite-extension residue divergence
solution to unrestricted legal normalized polynomial data `(d, N, Q)`. -/
theorem normalized_data_of_residue_solution
    {B K L : Type*} [CommRing B] [IsDomain B]
    [Field K] [CharZero K] [Algebra B K] [IsFractionRing B K]
    [Field L] [CharZero L] [Algebra K L] [FiniteDimensional K L]
    (π : HodgeComputer.Sextic.Poly →+* B) (hπ : Function.Surjective π)
    (f A : HodgeComputer.Sextic.Poly)
    (hirr : Irreducible f) (hker : ∀ p, π p = 0 ↔ f ∣ p)
    (hg0 : algebraMap B K (π (integerPartial 0 f)) ≠ 0)
    (w : Fin 5 → L)
    (heq :
      let E := fun i : Fin 5 =>
        residueTangent π hπ (integerPartial 0) (integerPartial i.succ) f hker hg0
      let E' := fun i : Fin 5 => extendFiniteDerivation (L := L) (E i)
      algebraMap K L
        ((algebraMap B K (π (integerPartial 0 A)) * algebraMap B K (π (integerPartial 0 f)) -
          algebraMap B K (π A) * algebraMap B K (π (integerPartial 0 (integerPartial 0 f)))) /
          (algebraMap B K (π (integerPartial 0 f))) ^ 2) +
        ∑ i : Fin 5, (E' i (w i) -
          w i * E' i (algebraMap K L (algebraMap B K (π (integerPartial 0 f)))) /
            algebraMap K L (algebraMap B K (π (integerPartial 0 f)))) = 0) :
    ∃ d : HodgeComputer.Sextic.Poly, ∃ N : Fin 6 → HodgeComputer.Sextic.Poly,
      ∃ Q : HodgeComputer.Sextic.Poly,
        d ≠ 0 ∧ IsRelPrime f d ∧
        HodgeTestbed.directional f N = A * d ∧
        HodgeTestbed.divergenceNumerator d N = f * Q := by
  obtain ⟨d, N0, N, Q, hd, hlegal, hnormal, hdiv, _⟩ :=
    finite_residue_solution_clearing_canonical (K := K) (L := L)
      π hπ (integerPartial 0) (fun i : Fin 5 => integerPartial i.succ) f A w
      hirr hker hg0 (fun i => integerPartial_commute i.succ 0 f) heq
  refine ⟨d, Fin.cases N0 N, Q, hd, hlegal, ?_, ?_⟩
  · simp only [HodgeTestbed.directional, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, integerPartial, mul_comm] at hnormal ⊢
    exact hnormal
  · simp only [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence,
      HodgeTestbed.directional, residueDivNum, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, integerPartial, mul_comm] at hdiv ⊢
    exact hdiv

/-- Complete end-to-end certificate closure (zero `sorry`):
any `GenusOneCoverFamily` equipped with a `HolomorphicReduction` and a
`CompactPrimitive` produces the exact protected `HasCertificate` theorem via
Piola transport, normalized trace descent, legal denominator clearing, and
homogeneous extraction. -/
theorem certificate_of_genusOne_primitives
    (G : GenusOneCoverFamily) (H : HolomorphicReduction G) (C : CompactPrimitive G H) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨w, hw⟩ := residue_solution_of_genusOne_primitives G H C
  obtain ⟨d, N, Q, _, hlegal, hnormal, hdiv⟩ :=
    normalized_data_of_residue_solution (K := PhysicalField) (L := G.L)
      physicalProj physicalProj_surjective physicalF (residualSource (R := ℂ))
      (physical_irreducible coupling) physicalProj_kernel physical_normal_ne_zero w hw
  rw [protected_F, protected_q, protected_A]
  exact hasCertificate_of_normalized physicalF (residualSource (R := ℂ)) d N Q
    (physical_isHomogeneous coupling) residualSource_isHomogeneous
    (physical_irreducible coupling).prime hlegal hnormal hdiv 0
    (hypersurface_not_dvd_pderiv_zero coupling 6 2 (by decide))

/-- One-shot specialization: combining a `TwoCoeffCompactReduction` (`fqlx` C1)
with a rolling-wheel solution `T(h) + V(k) = R_*` (`fqlx` R1) for the
constructively reduced holomorphic coefficient `R_*` immediately yields the
protected certificate. -/
theorem certificate_of_twoCoeff_and_rollingWheel
    (G : GenusOneCoverFamily) (T : TwoCoeffCompactReduction G) (h k : G.L)
    (hk : G.D 4 k = 0)
    (heq : T_deriv G.D h + V_deriv G.D G.p G.q G.r k =
      reducedHolomorphicCoeff G.D G.p G.q G.r T.c0 T.c1) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let H := holomorphicReduction_of_twoCoeff G T
  exact certificate_of_genusOne_primitives G H
    (compactPrimitive_of_rollingWheel G H h k hk heq)

end ProvedReductionsAndClosure

section OpenMilestones

/-- **Open Milestone 1 (Formalization of `fqlx` C1):**
Construct the dominant divided-conic genus-one cover `w^2 = x^4 + p x^2 + q x + r`
of the physical sextic `F = 0` over the finite incidence field `E / ℂ(a, p, q, r)`,
including its étale characteristic-zero lift, generic transversality (`M.det ≠ 0`),
and `Y2`-reflection deck involution `σ : w ↦ -w`. -/
theorem open_divided_conic_genus_one_cover :
    Nonempty DividedConicGenusOneCover := by
  sorry

/-- **Open Milestone 2 (Formalization of `fqlx` C1 infinity-tail cancellation):**
On the divided-conic genus-one cover `G`, construct the explicit polynomial-exact
and `Y0 = 0` normal-transgression partial primitive cancelling the polar tail of
`G.normalSourceDensity = p_A / (2 w)` and leaving only the two compact elliptic
classes `(c_0 + c_1 (x^2 + p/6)) / w` with `D_x c_0 = D_x c_1 = 0`. -/
theorem open_infinity_tail_cancellation (G : DividedConicGenusOneCover) :
    Nonempty (TwoCoeffCompactReduction G.toGenusOneCoverFamily) := by
  sorry

/-- **Open Milestone 3 (Core open mathematical problem — `fqlx` R1 / `benediamond` C2):**
Solve the remaining single-holomorphic-coefficient compact equation
`div_5(C_comp) = R_* / w` on the genus-one cover (for instance via `fqlx` R1's
rolling wheel `T(h) + V(k) = R_*`, or via `benediamond` C2's incidence-curve
rational integration `du = ω_g` with closed residue functions `(g_Y, g_0, g_1)`). -/
theorem open_compact_holomorphic_primitive
    (G : GenusOneCoverFamily) (H : HolomorphicReduction G) :
    Nonempty (CompactPrimitive G H) := by
  sorry

end OpenMilestones

end ReflectionCoupledResidual
