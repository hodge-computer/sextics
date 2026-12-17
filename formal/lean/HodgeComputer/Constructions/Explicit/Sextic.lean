import HodgeComputer.Constructions.Explicit.Basic

/-!
# Strict sextic checks by evaluation

Bundle the common arguments of the displayed sextic witnesses. The coefficient
identities still have to hold at every point. One affine line only checks
coprimality, with the additional requirement that the leading term of the
hypersurface survive on that line.
-/

noncomputable section

namespace HodgeComputer

open MvPolynomial HodgeTestbed

/-- Check all homogeneous degrees by scaling, and the two normalized strict
equations by evaluation. The base point `p` and direction `v` are also nonzero
evaluation witnesses for `D` and `F` respectively. -/
theorem Verify.of_sextic_evaluation {F A D : AmbientPoly 5} {N : Fin 6 → AmbientPoly 5}
    {q δ : ℕ} (k : Fin 6) (p v : Fin 6 → ℂ) (hq : 0 < q)
    (hvk : v k = 1) (hFv : eval v F ≠ 0) (hDp : eval p D ≠ 0)
    (hline : IsCoprime (lineEval p v F) (lineEval p v D))
    (hscale : ∀ (t : ℂ) (x : Fin 6 → ℂ),
      eval (t • x) F = t ^ 6 * eval x F ∧
      eval (t • x) A = t ^ (6*q) * eval x A ∧
      eval (t • x) D = t ^ δ * eval x D ∧
      ∀ i, eval (t • x) (N i) = t ^ (δ + 6*q - 5) * eval x (N i))
    (hdir : ∀ x, eval x ((q : AmbientPoly 5) * directional F N) = eval x (A * D))
    (hdiv : ∀ x, eval x (divergenceNumerator D N) = 0) :
    Verify F A 6 q D N 0 := by
  have hf : F.IsHomogeneous 6 :=
    isHomogeneous_of_eval_scale (fun t x => (hscale t x).1)
  have ha : A.IsHomogeneous (6*q) :=
    isHomogeneous_of_eval_scale (fun t x => (hscale t x).2.1)
  have hd : D.IsHomogeneous δ :=
    isHomogeneous_of_eval_scale (fun t x => (hscale t x).2.2.1)
  have hn (i) : (N i).IsHomogeneous (δ + 6*q - 5) :=
    isHomogeneous_of_eval_scale (fun t x => (hscale t x).2.2.2 i)
  refine Verify.of_normalized (ne_zero_of_eval_ne_zero v hFv) hf ?_
    (ne_zero_of_eval_ne_zero p hDp) hd hn ?_
    (relPrime_of_line_specialization k p v hf hvk hFv hline)
    (MvPolynomial.funext hdir) ?_
  · convert Homogeneous.of_isHomogeneous ha using 1
    omega
  · omega
  · apply MvPolynomial.funext
    intro x
    rw [hdiv, mul_zero, map_zero]

end HodgeComputer
