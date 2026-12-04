# Draft Proof Sketch for `quadratic-cubic-pullback`

> **Status: Incomplete proof sketch (draft).** This submission does **not** solve `quadratic-cubic-pullback`. It formalizes in Lean 4 the exact quadratic-cubic geometry, a sorry-free strict degree-6 Piola pullback certificate for the Jacobian determinant density \(\delta\), the structural obstructions ruling out both ternary quadratic-net blocks and Jacobian triviality, the canonical trace-stripping decomposition \(A - c\,\delta = \sum_{k=0}^5 Q_k H_k\) with \(c \neq 0\), the canonical \(m = 1\) Piola \(E_1\) witness on \(D_{\mathrm{ram}} = \delta \prod_{k=0}^5 Q_k\), an exact lossless equivalence with homogeneous tangent corrections, and sorry-free trace descent from finite covering fields. Two named open milestones (`exists_covering_field_primitive` and `homogenize_regular_tangent_correction`) remain as `sorry` in [`ResidualTarget.lean`](ResidualTarget.lean).

## Overview

The instance [`instance.rec`](instance.rec) (see also the [motivation](why.md) and [`provenance.json`](provenance.json)) asks for a \(q = 1\) rational-vector-field certificate for the sextic source \(A = X_0^3 Y_0^3\) on the smooth sextic fourfold \(X = \{F = 0\} \subset \mathbb{P}^5\) in coordinates \((X_0, X_1, X_2, Y_0, Y_1, Y_2) = (Z_0, \dots, Z_5)\), invariant under the reflection \(\tau(X, Y) = (X, -Y)\).

The defining sextic admits the exact quadratic-cubic pullback presentation
\[
F \;=\; \sum_{k=0}^{5} Q_k^3,
\]
where the six \(\tau\)-even quadratic forms \(Q_0, \dots, Q_5\) are
\[
\begin{aligned}
Q_0 &= X_0^2 + \tfrac{5}{7}(X_1 X_2 + Y_0 Y_1), &
Q_3 &= Y_0^2 + \tfrac{5}{17}(X_0 X_1 + Y_1 Y_2), \\
Q_1 &= X_1^2 + \tfrac{5}{11}(X_0 X_2 + Y_1 Y_2), &
Q_4 &= Y_1^2 + \tfrac{5}{19}(X_1 X_2 + Y_0 Y_2), \\
Q_2 &= X_2^2 + \tfrac{5}{13}(X_0 X_1 + Y_0 Y_2), &
Q_5 &= Y_2^2 + \tfrac{5}{23}(X_0 X_2 + Y_0 Y_1).
\end{aligned}
\]
Geometrically, \(Q = (Q_0 : \dots : Q_5) : \mathbb{P}^5 \to \mathbb{P}^5\) is a finite morphism of degree \(32\) factoring through the reflection quotient \(X/\tau \to C_{\mathrm{Fermat}}\) of degree \(16\) onto the Fermat cubic fourfold \(C_{\mathrm{Fermat}} = \{\sum_{k=0}^5 U_k^3 = 0\} \subset \mathbb{P}^5\).

By [Chapter 3, §3.4](../../docs/03-geometric-support.md#34-nonlinear-polynomial-piola-maps-are-finite-fano-maps), the Jacobian determinant density
\[
\delta \;=\; \det\bigl(\partial Q_i / \partial Z_j\bigr)_{0 \le i,j \le 5}
\]
represents the global residue pullback of the constant source \(1\) on \(C_{\mathrm{Fermat}}\) and therefore admits an explicit \(q = 1\) certificate on \(X\). As established in Discussion #175 ([Comment 3](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19350147) and [Comment 4](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19399928)), the target \(A = X_0^3 Y_0^3\) has a nonzero projection along \(\delta\) modulo the quadric ideal \((Q_0, \dots, Q_5)\), yielding a canonical calibrated residual
\[
A_0 \;=\; A - c\,\delta \;=\; \sum_{k=0}^{5} Q_k H_k,
\]
where \(c \in \mathbb{Q}^{\times}\) is uniquely determined and the quartics \(H_0, \dots, H_5\) are \(\tau\)-odd. Exact rational elimination gives
\[
c \;=\; \frac{157913946327807852423858137336641085993261146647653164683720331716739326334777025}{53692429375142725105911483552555708710771347579837977428131451454525899928998152896} \;\approx\; 0.002941084025542625,
\]
with \(5\)-adic valuation \(v_5(c) = 2\) and \(c \equiv 25 \pmod{125}\). In Lean, we prove existence, uniqueness, and nonvanishing \(c \neq 0\) conceptually via good reduction modulo \(5\) without hardcoding large rational arrays.

## What is already proved in Lean (zero `sorry`)

### 1. Exact quadratic-cubic presentation, symmetries, and coprimality — [`Quadrics.lean`](Quadrics.lean)

- Defines the sign-flip involution `tau` and the six explicit quadrics `Q : Fin 6 → Poly`, proving `Q_isHomogeneous`, `Q_tau_even`, and the exact identity `F_eq_sum_Q_cube` showing \(\sum_{k=0}^5 Q_k^3 = F\).
- Proves `F_isHomogeneous`, `F_ne_zero`, `F_totalDegree`, `A_isHomogeneous`, `A_homogeneous`, `F_tau_even`, and `A_tau_odd`.
- Defines the Jacobian matrix `jacQ` and determinant `delta`, proving `delta_isHomogeneous`, `delta_homogeneous`, `delta_tau_odd`, and `delta_ne_zero`.
- Uses explicit coordinate-chart monicity (`chartEquiv_F_monic`) and line specialization (`fiberEval`, `lineSpec`, `fiber_delta_zero`) to prove the coprimality statements `isRelPrime_F_Q`, `isRelPrime_F_prod_Q`, `isRelPrime_F_D_delta`, and `isRelPrime_F_delta`.

### 2. General Piola pullback calculus and strict certificate for \(\delta\) — [`PiolaPullback.lean`](PiolaPullback.lean)

- Proves the classical polynomial Piola identity over any commutative ring: `column_adjugate_divergence_zero` (\(\sum_j \partial_j \operatorname{adj}(dP)_{jk} = 0\)), `piola_directional_Q`, `piola_directional_sum_cubes`, `piola_divergence`, `piola_divergence_linear_Q`, and `piola_isHomogeneous`.
- Pulls back the subset-Euler certificate \((U_0, U_1, U_2, 0, 0, 0) / (U_0^3 + U_1^3 + U_2^3)\) on \(C_{\mathrm{Fermat}}\) via the adjugate vector field `N_delta` (`piolaPullbackField Q (fun k => C (subsetEulerCoeff k) * Q k)`) on the degree-6 denominator `D_delta` (\(Q_0^3 + Q_1^3 + Q_2^3\)).
- Proves `verify_delta : Verify HodgeSubmission.F delta 6 1 D_delta N_delta 0` (strict, with remainder \(Q_{\mathrm{rem}} = 0\)) and `hasCertificate_delta : HasCertificate HodgeSubmission.F 1 delta`.
- Proves scalar scaling (`verify_C_mul`, `hasCertificate_C_mul`) and the shift equivalences `hasCertificate_of_residual_shift` and `hasCertificate_residual_shift_of_target` reducing `HasCertificate` for \(A\) to `HasCertificate` for \(A - c\,\delta\) for any scalar \(c \in \mathbb{C}\).

### 3. Structural obstructions and canonical trace decomposition — [`StructuralObstructions.lean`](StructuralObstructions.lean)

All four parts are proved with zero `sorry`:

1. **Mixed bidegree rank-6 obstruction** (`contractionSubmatrix42_det_ne_zero`, `contractionSubmatrix24_det_ne_zero`): extracts explicit \(6 \times 6\) lower-triangular and upper-triangular submatrices of the \((4, 2)\) and \((2, 4)\) contractions of \(F\) with nonzero diagonals \((15/7, 15/11, 15/13, 75/289, 75/361, 75/529)\) and \((15/17, 15/19, 15/23, 75/49, 75/121, 75/169)\). Full rank \(6\) in both sectors rules out both \(Y\)-block and \(X\)-block ternary quadratic-net constructions of [Chapter 3C](../../docs/03c-quadratic-nets.md), matching the discussion findings.
2. **Good reduction modulo \(5\)**: constructs cleared integral models `Q_int`, `F_int`, `delta_int` whose reductions modulo \(5\) are purely diagonal (`Q_int_mod5`, `F_int_mod5`, `pderiv_F_int_mod5`, `delta_int_mod5`), with \(\delta_{\mathrm{int}} \equiv 64 M_{\mathrm{prod}} \prod_{i=0}^5 Z_i \pmod{5}\).
3. **Jacobian linear independence** (`target_independent_of_delta_mod_jacobian`, `A_not_mem_jacobian`, `delta_not_mem_jacobian`, `residual_not_mem_jacobian`): combines complex-to-rational linear descent (`exists_ratLinear_ne_zero`, `mapRatLin`) with \(5\)-adic descent (`jacobian_int_indep`) to prove that no nontrivial \(\mathbb{C}\)-linear combination \(a\,A + b\,\delta\) lies in the Jacobian ideal \(J(F) = (\partial_0 F, \dots, \partial_5 F)\). In particular, neither \(A\), nor \(\delta\), nor any shifted residual \(A - c\,\delta\) is Jacobian-trivial.
4. **Canonical socle/trace decomposition with \(c \neq 0\)** (`existsUnique_traceConstant`, `delta_not_mem_quadric_ideal`, `A_not_mem_quadric_ideal`): proves mod-\(5\) Koszul exactness in the \(\tau\)-odd sector (`ker_quadricIdealMap_Q5`, `mem_range_quadricIdealMap_Q5_iff`) using the parity observation that a \(\tau\)-odd degree-6 monomial has at most two exponents \(\ge 2\) (`at_most_two_ge_two_of_yOdd6`). Lifting through integral \(5\)-adic descent yields the unique scalar \(c \in \mathbb{C}\) with \(A - c\,\delta \in (Q_0, \dots, Q_5)\) and \(\delta \notin (Q_0, \dots, Q_5)\). Finally, combining Koszul-syzygy lifting modulo \(5\) (`mod5_mem_range_of_pow5_mul_mem_Q_int`) with the explicit \((Q_0, Q_3)\)-congruence
   \[
   14161\bigl(X_0^3 Y_0^3 - Q_0 E_0 - Q_3 E_3\bigr) \;=\; 25\bigl(119\,X_0 X_1 X_2 Y_0 Y_1 Y_2 + 5\,R_{\mathrm{int}}\bigr)
   \]
   proves `A_not_mem_quadric_ideal`, whence \(c \neq 0\).

### 4. Canonical \(m = 1\) Piola \(E_1\) witness, lossless \(\leftrightarrow\) equivalence, and trace descent — [`ResidualTarget.lean`](ResidualTarget.lean) and [`Solution.lean`](Solution.lean)

- Defines `canonicalTraceConstant`, `residualQuartics`, and `residualTarget` (\(A_0 = A - c\,\delta\)), proving `canonicalTraceConstant_ne_zero`, `canonicalTraceConstant_unique`, `residualTarget_eq_sum_Q_mul`, `residualTarget_isHomogeneous`, `residualTarget_tau_odd`, and `residualTarget_not_mem_jacobian`.
- Constructs the canonical \(m = 1\) transfer witness from Discussion #175 ([Comment 3](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19350147)) on the degree-18 ramification-and-quadric denominator `D_ram` (\(\delta \prod_{k=0}^5 Q_k\)) with degree-19 Piola vector field
  \[
  N_{\mathrm{ram}} \;=\; \operatorname{adj}(dQ)\cdot\Bigl(\tfrac{1}{3} H_k \prod_{i \neq k} Q_i\Bigr)_{k=0}^{5}.
  \]
  Proves `D_ram_isHomogeneous`, `D_ram_ne_zero`, `isRelPrime_F_D_ram`, `N_ram_isHomogeneous`, the exact \(E_1\) identity `E1_residual_ram : directional HodgeSubmission.F N_ram = residualTarget * D_ram`, and `defect_residual_ram`.
- Introduces `TangentCorrection D_ram N_ram e` (a homogeneous rational vector field \(M / E\) of denominator degree \(e\), tangent to \(X\) with \(dF(M) = F\,B\), cancelling \(\operatorname{div}(N_{\mathrm{ram}}/D_{\mathrm{ram}})\) modulo \(F\)) and proves **both directions** of the exact lossless equivalence `hasCertificate_target_iff_tangentCorrection`:
  \[
  \operatorname{HasCertificate}(F, 1, A) \;\Longleftrightarrow\; \exists e \in \mathbb{N},\; \operatorname{Nonempty}(\mathtt{TangentCorrection}\;D_{\mathrm{ram}}\;N_{\mathrm{ram}}\;e).
  \]
- Using [`FractionDerivation.lean`](../../formal/lean/HodgeComputer/Constructions/FiniteAlgebra/FractionDerivation.lean) from [`FiniteAlgebra`](../../formal/lean/HodgeComputer/Constructions/FiniteAlgebra/README.md), defines `CoveringFieldPrimitive` (a finite field extension \(L / K\) of \(K = \operatorname{Frac}(\mathbb{C}[Z])\) with lifted coordinate derivations commuting with \(\operatorname{Tr}_{L/K}\) and a tangent vector field \(M_L\) cancelling \(\operatorname{div}(N_{\mathrm{ram}}/D_{\mathrm{ram}})\) modulo \(F\) whose normalized trace is regular along \(X\)) and proves `CoveringFieldPrimitive.descend_trace` with zero `sorry`, descending any `CoveringFieldPrimitive` to an ungraded `RegularTangentCorrection D_ram N_ram`.
- [`Solution.lean`](Solution.lean) assembles `Submission.certificate` with zero local `sorry` by composing `exists_covering_field_primitive`, `CoveringFieldPrimitive.descend_trace`, `homogenize_regular_tangent_correction`, `TangentCorrection.hasCertificate_residual`, and `hasCertificate_of_residual_shift`.

## Open subgoals (`sorry` inventory)

Only two declarations in the entire submission use `sorry`, both located in [`ResidualTarget.lean`](ResidualTarget.lean):

| Declaration | File | Statement summary | Mathematical roadmap |
| --- | --- | --- | --- |
| `exists_covering_field_primitive` | [`ResidualTarget.lean`](ResidualTarget.lean) | `Nonempty CoveringFieldPrimitive` | **Core open geometric frontier.** Construct a finite extension \(L / \operatorname{Frac}(\mathbb{C}[Z])\) and a rational tangent field \(M_L\) solving \(dF(M_L) = F\,B_L\) and \(\operatorname{div}_L(M_L) - B_L + \operatorname{div}(N_{\mathrm{ram}}/D_{\mathrm{ram}}) = F\,Q_L\) whose normalized trace is regular along \(X = \{F = 0\}\). Note that `kejace` ([Comment 2](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19345493)) and `benediamond` ([Reply 2.1](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-20118224)) proved every certificate for \(A\) has \(\deg D \ge 7\); and [Comments 3–6](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19869134) rule out pure ramification-support witnesses, fixed-plane marked lines, and one-contact / rigid K3 pullbacks. Promising attacks include a moving-branch / correspondence primitive on the degree-16 cover \(X/\tau \to C_{\mathrm{Fermat}}\) or an auxiliary correspondence solving the remaining two-contact class ([Comment 4](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19399928), [Comment 5](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19451544)). |
| `homogenize_regular_tangent_correction` | [`ResidualTarget.lean`](ResidualTarget.lean) | `RegularTangentCorrection D_ram N_ram → ∃ e, Nonempty (TangentCorrection D_ram N_ram e)` | **Graded projective extraction (purely algebraic).** Given an ungraded regular tangent correction \((E, M, B, Q_{\mathrm{rem}})\) with \(\operatorname{IsRelPrime}(F, E)\), shift \(E \mapsto E - F\,S\) to strip any top homogeneous terms divisible by \(F\) (the tangent-divergence equation modulo \(F\) is invariant under \(E \mapsto E + F\,S\)), let \(E_e\) be the leading homogeneous component (coprime to \(F\) by irreducibility of the smooth sextic \(F\)), expand \(M / E\), \(B / E\), and \(Q_{\mathrm{rem}} / (D_{\mathrm{ram}}^2 E^2)\) as Laurent series under \(Z \mapsto t\,Z\), and extract the homogeneous weight-\(1\) / weight-\(0\) / weight-\((-6)\) coefficients clearing a power \(E_e^r\) (analogous to [`Homogenization.lean`](../../formal/lean/HodgeComputer/Constructions/RationalFields/Homogenization.lean) in [`RationalFields`](../../formal/lean/HodgeComputer/Constructions/RationalFields/README.md)). |

## Credits and provenance

- The geometric analysis, exact six-quadric presentation, canonical trace constant, \(m = 1\) ramification-support analysis, and obstruction taxonomy on Discussion #175 are due to `benediamond` ([Comment 1](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19150512), [Comment 3](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19350147), [Reply 3.1](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19357518), [Comment 4](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19399928), [Comment 5](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19451544), [Comment 6](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19869134)) and `kejace` ([Comment 2](https://github.com/hodge-computer/sextics/discussions/175#discussioncomment-19345493)).
- The reusable fraction-field derivation infrastructure [`FractionDerivation.lean`](../../formal/lean/HodgeComputer/Constructions/FiniteAlgebra/FractionDerivation.lean) in [`FiniteAlgebra`](../../formal/lean/HodgeComputer/Constructions/FiniteAlgebra/README.md) is due to `HeadOfNaps`.
- This Lean 4 draft proof sketch and exposition were authored with AI assistance.
