import Proposal.Symmetry
import Proposal.EigenChart
import Proposal.ReflectionDescent

/-!
# Degree-3 canonical-trace reduction and the single open mathematical milestone

Building on `kmehltretter82` C3 and `benediamond` C1, this module proves (with zero `sorry`)
the exact polynomial canonical-trace reduction on the `(01)`-reflection cubic chart
`f_diag(λ, b, c, d, u) = ell * u^3 + B_coeff * u^2 + C_coeff * u + D_coeff`:

1. Unlike `symmetric-sextic-residual` (where the cubic coefficient vanishes), the descended
   target `P_diag` has leading term `p3 = 2 λ^3 ≠ 0`. Setting the `u`-independent polynomials
   `K0 = 6 ell^2 p0 - 2 ell C_coeff p2 + (3 ell D_coeff + B_coeff C_coeff) p3`,
   `K1 = 6 ell^2 p1 - 4 ell B_coeff p2 + 2 B_coeff^2 p3`,
   and `K_lin = K0 + K1 * u`, we prove the exact polynomial identity
   `6 ell^2 (f_u P_u - f_uu P) = (f_u K1 - f_uu K_lin) + 6 ell p3 (3 ell u + B_coeff) f_diag`.
2. We prove **both directions** of the equivalence between the full degree-3 relative-primitive
   equation `IsRelativePrimitive P_diag D C Q` and the strictly linear-in-`u` canonical-trace
   equation `IsCanonicalTracePrimitive D C Q` (allowing all four tangential components
   `(C_λ, C_b, C_c, C_d)` so that no generality is lost relative to `HasCertificate F 1 A`).
3. We also prove the fiberwise special case (`C_λ = 0`), recovering the exact
   `(D, C) ↦ (6 ell^2 D, C)` scaling of `kmehltretter82` C3.
4. Finally, we isolate the **single remaining open mathematical milestone** as the named
   `sorry` theorem `canonical_trace_primitive_exists`.
-/

set_option autoImplicit false

noncomputable section

namespace DiagonalPermutation.CanonicalTrace

open MvPolynomial
open DiagonalPermutation.Symmetry DiagonalPermutation.EigenChart
  DiagonalPermutation.ReflectionDescent
open scoped BigOperators

/-- Constant-in-`u` coefficient `K0(λ, b, c, d)` of the linear-in-`u` canonical trace. -/
def K0 : Poly5 :=
  6 * ell ^ 2 * p0 - 2 * ell * C_coeff * p2 + (3 * ell * D_coeff + B_coeff * C_coeff) * p3

/-- Linear-in-`u` slope `K1(λ, b, c, d)` of the canonical trace. -/
def K1 : Poly5 :=
  6 * ell ^ 2 * p1 - 4 * ell * B_coeff * p2 + 2 * B_coeff ^ 2 * p3

/-- Strictly linear-in-`u` canonical-trace numerator `K_lin = K0 + K1 * u`. -/
def K_lin : Poly5 := K0 + K1 * vU

/-- Generic cubic canonical-trace polynomial identity over any commutative ring. -/
theorem cubic_canonical_trace_identity {R : Type*} [CommRing R]
    (a b c d q3 q2 q1 q0 u : R) :
    let f := a * u ^ 3 + b * u ^ 2 + c * u + d
    let fu := 3 * a * u ^ 2 + 2 * b * u + c
    let fuu := 6 * a * u + 2 * b
    let P := q3 * u ^ 3 + q2 * u ^ 2 + q1 * u + q0
    let Pu := 3 * q3 * u ^ 2 + 2 * q2 * u + q1
    let k0 := 6 * a ^ 2 * q0 - 2 * a * c * q2 + (3 * a * d + b * c) * q3
    let k1 := 6 * a ^ 2 * q1 - 4 * a * b * q2 + 2 * b ^ 2 * q3
    6 * a ^ 2 * (fu * Pu - fuu * P) =
      (fu * k1 - fuu * (k0 + k1 * u)) + 6 * a * q3 * (3 * a * u + b) * f := by
  dsimp only
  ring

/-- Exact polynomial canonical-trace identity for `(f_diag, P_diag)` (`kmehltretter82` C3). -/
theorem canonical_trace_identity :
    6 * ell ^ 2 * (pderiv 4 f_diag * pderiv 4 P_diag - pderiv 4 (pderiv 4 f_diag) * P_diag) =
      (pderiv 4 f_diag * K1 - pderiv 4 (pderiv 4 f_diag) * K_lin) +
        6 * ell * p3 * (3 * ell * vU + B_coeff) * f_diag := by
  rw [pderiv_4_pderiv_4_f_diag, pderiv_4_f_diag, pderiv_4_P_diag]
  exact cubic_canonical_trace_identity ell B_coeff C_coeff D_coeff p3 p2 p1 p0 vU

/-- Linear-in-`u` canonical-trace relative-primitive equation on `(λ, b, c, d, u)`,
retaining all four tangential components `(C_λ, C_b, C_c, C_d)`. -/
def IsCanonicalTracePrimitive (D : Poly5) (C : Fin 4 → Poly5) (Q : Poly5) : Prop :=
  ¬ f_diag ∣ D ∧
  D ^ 2 * (pderiv 4 f_diag * K1 - pderiv 4 (pderiv 4 f_diag) * K_lin) +
    6 * ell ^ 2 * pderiv 4 f_diag ^ 2 * ∑ j : Fin 4,
      (C j * relDeriv f_diag j D - D * relDeriv f_diag j (C j)) =
  f_diag * Q

/-- Exact forward reduction: any linear-in-`u` canonical-trace relative primitive yields a
full degree-3 relative primitive for `P_diag` (with zero loss of generality). -/
theorem relative_primitive_of_canonical_trace {D : Poly5} {C : Fin 4 → Poly5} {Q : Poly5}
    (h : IsCanonicalTracePrimitive D C Q) :
    ∃ Q' : Poly5, IsRelativePrimitive P_diag D C Q' := by
  obtain ⟨hD_nd, heq⟩ := h
  set S : Poly5 :=
    D ^ 2 * (pderiv 4 f_diag * pderiv 4 P_diag - pderiv 4 (pderiv 4 f_diag) * P_diag) +
      pderiv 4 f_diag ^ 2 * ∑ j : Fin 4,
        (C j * relDeriv f_diag j D - D * relDeriv f_diag j (C j))
  have hmul : 6 * ell ^ 2 * S =
      f_diag * (Q + 6 * ell * p3 * (3 * ell * vU + B_coeff) * D ^ 2) := by
    have hid := canonical_trace_identity
    dsimp only [S]
    linear_combination D ^ 2 * hid + heq
  have hdvd : f_diag ∣ 6 * ell ^ 2 * S := ⟨_, hmul⟩
  rcases f_diag_prime.dvd_or_dvd hdvd with h6ell | hS
  · exact (f_diag_not_dvd_six_ell_sq h6ell).elim
  · obtain ⟨Q', hQ'⟩ := hS
    exact ⟨Q', hD_nd, hQ'⟩

/-- Exact converse: any full degree-3 relative primitive for `P_diag` solves the
linear-in-`u` canonical-trace equation with the same denominator and tangential field. -/
theorem canonical_trace_of_relative_primitive {D : Poly5} {C : Fin 4 → Poly5} {Q : Poly5}
    (h : IsRelativePrimitive P_diag D C Q) :
    ∃ Q' : Poly5, IsCanonicalTracePrimitive D C Q' := by
  obtain ⟨hD_nd, heq⟩ := h
  refine ⟨6 * ell ^ 2 * Q - 6 * ell * p3 * (3 * ell * vU + B_coeff) * D ^ 2, hD_nd, ?_⟩
  have hid := canonical_trace_identity
  linear_combination 6 * ell ^ 2 * heq - D ^ 2 * hid

private lemma pderiv_succ_ell (j : Fin 3) : pderiv j.succ.castSucc ell = 0 := by
  have h0 : pderiv j.succ.castSucc vLam = 0 := by
    apply pderiv_X_of_ne
    intro h
    have hv := congrArg Fin.val h
    dsimp [Fin.succ, Fin.castSucc] at hv
    omega
  have h2 : pderiv j.succ.castSucc (2 : Poly5) = 0 := by
    rw [show (2 : Poly5) = C (2 : ℂ) from (map_ofNat C 2).symm, pderiv_C]
  have h10 : pderiv j.succ.castSucc (10 : Poly5) = 0 := by
    rw [show (10 : Poly5) = C (10 : ℂ) from (map_ofNat C 10).symm, pderiv_C]
  simp only [ell, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C,
    h0, h2, h10, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]

private lemma relDeriv_succ_six_ell_sq (j : Fin 3) :
    relDeriv f_diag j.succ (6 * ell ^ 2) = 0 := by
  have h6_4 : pderiv 4 (6 : Poly5) = 0 := by
    rw [show (6 : Poly5) = C (6 : ℂ) from (map_ofNat C 6).symm, pderiv_C]
  have h6_j : pderiv j.succ.castSucc (6 : Poly5) = 0 := by
    rw [show (6 : Poly5) = C (6 : ℂ) from (map_ofNat C 6).symm, pderiv_C]
  rw [relDeriv, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_pow, pderiv_succ_ell j, pderiv_4_ell, h6_4, h6_j]
  simp

/-- Fiberwise special case (`C_λ = 0`, matching `kmehltretter82` C3): since `6 ell(λ)^2` is
constant along `(∂_b, ∂_c, ∂_d, ∂_u)`, scaling `(D, C_bcd) ↦ (6 ell^2 D, C_bcd)` converts an
unscaled fiberwise canonical-trace solution into `IsCanonicalTracePrimitive`. -/
theorem canonical_trace_of_fiberwise {D : Poly5} {C_bcd : Fin 3 → Poly5} {Q : Poly5}
    (hD_nd : ¬ f_diag ∣ D)
    (hfib : D ^ 2 * (pderiv 4 f_diag * K1 - pderiv 4 (pderiv 4 f_diag) * K_lin) +
      pderiv 4 f_diag ^ 2 * ∑ j : Fin 3,
        (C_bcd j * relDeriv f_diag j.succ D - D * relDeriv f_diag j.succ (C_bcd j)) =
      f_diag * Q) :
    IsCanonicalTracePrimitive (6 * ell ^ 2 * D) (Fin.cons 0 C_bcd) ((6 * ell ^ 2) ^ 2 * Q) := by
  refine ⟨?_, ?_⟩
  · intro hd
    rcases f_diag_prime.dvd_or_dvd hd with h6ell | hD
    · exact f_diag_not_dvd_six_ell_sq h6ell
    · exact hD_nd hD
  · have hsum :
        ∑ j : Fin 4,
          (Fin.cons (α := fun _ => Poly5) 0 C_bcd j * relDeriv f_diag j (6 * ell ^ 2 * D) -
            (6 * ell ^ 2 * D) * relDeriv f_diag j (Fin.cons (α := fun _ => Poly5) 0 C_bcd j)) =
        6 * ell ^ 2 * ∑ j : Fin 3,
          (C_bcd j * relDeriv f_diag j.succ D - D * relDeriv f_diag j.succ (C_bcd j)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_mul]
      have h0 : relDeriv f_diag 0 0 = 0 := by simp [relDeriv]
      rw [h0, mul_zero, sub_self, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hrel_mul : relDeriv f_diag j.succ (6 * ell ^ 2 * D) =
          6 * ell ^ 2 * relDeriv f_diag j.succ D := by
        have hzero := relDeriv_succ_six_ell_sq j
        unfold relDeriv at hzero ⊢
        rw [Derivation.leibniz (a := 6 * ell ^ 2) (b := D),
          Derivation.leibniz (a := 6 * ell ^ 2) (b := D)]
        simp only [smul_eq_mul]
        linear_combination D * hzero
      rw [hrel_mul]
      ring
    rw [hsum]
    linear_combination (6 * ell ^ 2) ^ 2 * hfib

/-- **Open mathematical milestone**: existence of a legal 4-variable polynomial solution to
the strictly linear-in-`u` canonical-trace relative-primitive equation on the
`(01)`-reflection cubic chart `(λ, b, c, d, u)`.

Combined with the sorry-free theorems `CanonicalTrace.relative_primitive_of_canonical_trace`,
`ReflectionDescent.certificate_of_relative_primitive`, and `Symmetry.hasCertificate_A_iff_B2`,
this single statement yields `HodgeComputer.HasCertificate HodgeSubmission.F 1 HodgeSubmission.A`.
Conversely, any `(01)`-invariant certificate for `B2` gives such a solution.

See `solution.md` for the known geometric obstructions (`benediamond` C1, C4; `kejace` C2)
and potential lines of attack (higher-degree `deg D ≥ 7` certificates or non-toric
correspondences supporting the `(69, 288, 69)` standard-sector variation). -/
theorem canonical_trace_primitive_exists :
    ∃ (D : Poly5) (C : Fin 4 → Poly5) (Q : Poly5),
      IsCanonicalTracePrimitive D C Q := by
  sorry

end DiagonalPermutation.CanonicalTrace
