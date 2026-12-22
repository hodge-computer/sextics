# Moving lines on cubic surfaces and global residue cancellation on an \(S_3 \times S_3\) quotient

This proof establishes `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A` for the protected instance `symmetric-sextic-residual`,
\[
F = \sum_{i=0}^{2}(X_i^6 + Y_i^6) + \frac{5}{7} Q_X^2 Q_Y + \frac{10}{7} Q_X Q_Y^2,
\qquad
A = X_0 X_1 X_2 Y_0 Y_1 Y_2,
\qquad
q = 1,
\]
where \(Q_X = X_0 X_1 + X_0 X_2 + X_1 X_2\) and \(Q_Y = Y_0 Y_1 + Y_0 Y_2 + Y_1 Y_2\).

The proof descends the first-order residue-divergence equation on \(X=\{F=0\}\) to a quotient \(F_5=0\) by block permutations and block signs. Seven Poisson brackets account for part of the source. For the remaining term, lines on a two-parameter family of cubic surfaces give 34 local contributions. The global residue theorem on \(\mathbb P^1_U\) computes their sum, and a normalized trace descends the resulting solution.

## 1. Quotient reduction and ambient Piola pullback

Set the elementary symmetric polynomials \(e_{1,X} = \sum X_i\), \(Q_X = \sum_{i<j} X_i X_j\), \(e_{3,X} = X_0 X_1 X_2\) (and analogously \(e_{1,Y}, Q_Y, e_{3,Y}\)), together with the Vandermonde discriminants \(\Delta_X = \prod_{i<j}(X_i - X_j)\) and \(\Delta_Y = \prod_{i<j}(Y_i - Y_j)\). As explained in [`why.md`](why.md), transpositions in either block fix \(A\) while negating the residue volume, so the residue has the sign character in each block.

De-homogenizing by \(Q_Y\), introduce the six ambient rational coordinates \((Q_Y, S, Q, T, x, y)\) defined by
\[
S = \frac{e_{1,X}^2}{Q_Y}, \qquad
Q = \frac{Q_X}{Q_Y}, \qquad
T = \frac{e_{1,Y}^2}{Q_Y}, \qquad
x = \frac{e_{1,X}^3 - 2 e_{1,X} Q_X + e_{3,X}}{e_{1,X} Q_Y}, \qquad
y = \frac{e_{1,Y}^3 - 2 e_{1,Y} Q_Y + e_{3,Y}}{e_{1,Y} Q_Y}.
\]
In these coordinates, \(F = Q_Y^3 F_5(S, Q, T, x, y)\) where
\[
F_5(S, Q, T, x, y) = 3 S x^2 + 3 T y^2 + H_0(S, Q, T),
\]
\[
H_0(S, Q, T) = -2 S^3 + 6 S^2 Q - 3 S Q^2 - 2 Q^3 - 2 T^3 + 6 T^2 - 3 T - 2 + \frac{5}{7} Q^2 + \frac{10}{7} Q.
\]
Put \(D_X=\Delta_X^2/Q_Y^3\) and \(D_Y=\Delta_Y^2/Q_Y^3\). These are polynomials in the quotient coordinates, denoted by `DX2_of` and `DY2_of` in [`SheetCalculus.lean`](SheetCalculus.lean). The weight in [`SymmetricPiola.lean`](SymmetricPiola.lean) is \(W_A=e_{1,X}\cdot e_{1,Y}\cdot\Delta_X\cdot\Delta_Y/Q_Y^4\). The transformed source satisfies \(M_A/W_A=A/(\Delta_X\cdot\Delta_Y)\) (`MA_over_W`). Both \(W_2=W_A^2\) and \(M_A\) descend to the quotient
\[
W_2=S\cdot T\cdot D_X\cdot D_Y,\qquad
M_A=S\cdot T\cdot(x-S+2Q)\cdot(y-T+2).
\]

Let \(K_4 = \operatorname{Frac}(\mathbb{C}[S, Q, T, y])\) and let \(K_5 = K_4[x] / (F_5)\) be the quadratic function field of the quotient hypersurface \(F_5 = 0\), with tangent derivations \(\delta_0, \delta_1, \delta_2, \delta_3\) along \((S, Q, T, y)\) constrained to \(F_5 = 0\). Define the weighted residue divergence
\[
\operatorname{resDiv}_W(w) = \sum_{i=0}^{3} \left( \delta_i w_i - w_i \frac{\delta_i F_x}{F_x} - w_i \frac{\delta_i W_2}{2 W_2} \right),
\qquad F_x = 6 S x.
\]
Using the \(6 \times 6\) ambient Piola identity ([`Piola.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/Piola.lean)), [`SymmetricPiola.lean`](SymmetricPiola.lean) (`certificate_of_K5_pde`) proves that any solution \(w \in K_5^4\) of
\[
\operatorname{src}_X + \operatorname{resDiv}_W(w) = 0
\]
pulls back to a legal ambient rational vector field whose cleared numerator, denominator, and quotient satisfy `HodgeComputer.Verify` (assembled via [`HomogeneousCertificate.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean)), yielding `HasCertificate`.

Furthermore, [`K5Field.lean`](K5Field.lean) (`radial_normal_chart_identity`) establishes the radial normal-chart identity
\[
2 \operatorname{src}_X - \operatorname{resDiv}_W\!\left(0, 0, 0, \frac{y M_A}{H_0}\right) + \frac{N_{A,Q}}{2 W_2 H_0} = 0,
\]
where \(N_{A,Q} = 2 W_2 E_{\mathrm{rad}}(M_A) - M_A E_{\mathrm{rad}}(W_2)\) and \(E_{\mathrm{rad}} = x \partial_x + y \partial_y\). Thus it suffices to solve
\[
2 W_2 H_0^2 \operatorname{resDiv}_W(w_{\mathrm{tot}}) = N_{A,Q} H_0
\]
in \(K_5\) (or, by normalized-trace descent, over any finite extension \(L / K_5\)).

## 2. Seven-term Poisson identity

Write \(B_{ij}=(\partial_i F_5)\cdot\partial_j-(\partial_j F_5)\cdot\partial_i\). Each \(B_{ij}\) is tangent to \(F_5=0\). For \((r_0,r_1,r_2)=(S,Q,T)\) and seven polynomials \(u_i\) from [`VerticalData.lean`](VerticalData.lean), take
\[
w_V=\sum_{i=0}^2\frac{u_i\cdot B_{r_i,y}+u_{i+3}\cdot B_{x,r_i}}{H_0}
+\frac{u_6\cdot B_{y,x}}{H_0^2}.
\]
Only the last bracket is vertical over \((S,Q,T)\). The other six mix a base coordinate with a fiber coordinate. Their combined contribution leaves a polynomial \(P_{\mathrm{horiz}}\) for the moving lines,
\[
2W_2\cdot H_0^2\cdot\operatorname{resDiv}_W(w_V)+P_{\mathrm{horiz}}
=N_{A,Q}\cdot H_0\quad\text{in }K_5.
\]
In [`VerticalIdentity.lean`](VerticalIdentity.lean), the cleared \(5\)-variable polynomial identity `vertical_poly5_identity` is verified in the Lean kernel via sparse \((x, y)\)-bivariate encoding and \(3\)-variable \((S, Q, T)\) Kronecker substitution ([`KroneckerCheck.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/KroneckerCheck.lean), built on [`BivariateExpressions.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/BivariateExpressions.lean)), and then evaluated in \(K_5\) to yield `vertical_K5_identity`.

## 3. Moving lines on cubic surfaces

The auxiliary polynomial \(H_{\mathrm{cub}}(S,Q,T,V_0;U,V)\) of [`SheetCalculus.lean`](SheetCalculus.lean) is homogeneous of degree three in \(S,Q,T,V_0\) for fixed \(U,V\). In the chart \(V_0=1\) it admits two decompositions,
\[
\begin{aligned}
H_{\mathrm{cub}}&=U\cdot V\cdot(F_5-G)-P_Q\\
&=U\cdot V\cdot H_0+u\cdot A_1+v\cdot B_1,
\end{aligned}
\]
where \(u=(U-1)/9\), \(v=(V-1)/9\), \(G=u\cdot D_X+v\cdot D_Y\), and \(P_Q=3V\cdot S\cdot L_X^2+3U\cdot T\cdot L_Y^2\). The forms \(L_X,L_Y\) are affine linear in \(x,y\), respectively. At \(U=V=1\) the equation is \(H_0=0\).

A line through \((S,Q,T)\) with direction \((a,b,1)\) lies on the surface if and only if the four coefficients \(E_0,E_1,E_2,E_3\) of \(H_{\mathrm{cub}}(S+a\cdot t,Q+b\cdot t,T+t,1;U,V)\) vanish.

Let \(J_{\mathrm{fib}}\) and \(M_{abSQ}\) be the Jacobian matrices of \((E_0,E_1,E_2,E_3)\) with respect to \((a,b,U,V)\) and \((a,b,S,Q)\), respectively. Over any finite extension \(L / K_5\), [`SheetCalculus.lean`](SheetCalculus.lean) (`sheet_horiz_identity`) constructs an explicit moving-sheet vector field \(w_{\mathrm{horiz}}(a, b, U, V) \in L^4\) by contracting three \(1\)-forms in the two-parameter family and proves that for every nondegenerate sheet (with \(U, V \notin \{0, 1\}\), \(\det J_{\mathrm{fib}} \ne 0\), and \(\det M_{abSQ} \ne 0\)),
\[
2 W_2 H_0^2 \operatorname{resDiv}_{W,L}\bigl(w_{\mathrm{horiz}}(a, b, U, V)\bigr)
= -\frac{P_{18}(S, Q, T, x, y, a, b, U, V)}{81 \det J_{\mathrm{fib}}(S, Q, T, a, b, U, V)},
\]
where \(P_{18}\) is the exact numerator assembled from the \(10\) invariant line weights (`numM`) and the \(3\)-form contractions (`QY_num`, `QX_num`, `cA1_of`, `EB_of`).

## 4. Elimination cover and rational 1-form on \(\mathbb{P}^1_U\)

For \(U\ne 0\), set \(W=U\cdot V\). Dividing \(U\cdot E_0=0\) by its leading coefficient in \(W\) gives
\[
W^2 + b_W(U) W + c_W(U) = 0.
\]
Work in the quadratic extension \(A_C=K_5(U)[W]/(W^2+b_W(U)\cdot W+c_W(U))\). Setting \(z=W\cdot a\), we can solve for \(b\) using
\[
U\cdot E_1=c_a(U)\cdot z+c_b(U)\cdot W\cdot b+c_0(U,W).
\]
After substitution and clearing denominators, \(E_2,E_3\) give a quadratic and a cubic in \(z\). Write \(\operatorname{res}_z\) for their resultant and \(\widehat c_b\) for the monic quadratic proportional to \(c_b\). In [`CoverAlgebra.lean`](CoverAlgebra.lean), `nm_z_K5_factor` gives
\[
\operatorname{Nm}_{A_C/K_5(U)}(\operatorname{res}_z)
=\ell_{34}\cdot U^{15}\cdot \widehat c_b(U)^{12}\cdot P_{34}(U),
\qquad \ell_{34}\in K_5^\times.
\]
The monic degree-\(34\) factor \(P_{34}\) parametrizes the sheets. The quintic \(Q_5\) is the leading coefficient of the quadratic in \(z\). It is coprime to \(U\), \(c_b\) and \(P_{34}\), hence to the entire norm. The proof checks these coprimalities and the squarefreeness of \(P_{34}\) and \(Q_5\) by lifting Bézout identities from the specialization \((S,Q,T)=(2,3,5)\) over \(\mathbb F_{1009}\).

The quintic enters when we reduce the interpolated \(P_{18}\) modulo the quadratic in \(z\). Write \(P_1\cdot z+P_0\) for the remainder after multiplying the quartic interpolant by \(Q_5^3\), and \(d_1\cdot z+d_0\) for the remainder of the cubic after multiplying it by \(Q_5^2\). In [`CoverResidue.lean`](CoverResidue.lean), `eta_AC_num` and `eta_AC` give the coefficient
\[
\eta_{A_C}=
\frac{(P_0\cdot d_1-P_1\cdot d_0)\cdot U^3\cdot W\cdot c_b^4}
{81A_{v,0}\cdot(2W+b_W)\cdot Q_5^3\cdot\operatorname{res}_z},
\]
where \(A_{v,0}\) is the coefficient of \(W^2\) in \(U\cdot E_0\) after substituting \(V=W/U\). Taking the trace gives the coefficient of a rational differential on \(\mathbb P^1_U\),
\[
\eta=\operatorname{Tr}_{A_C/K_5(U)}(\eta_{A_C}).
\]

Passing to a finite splitting field \(\mathrm{CoverL} / K_5\) that splits \(\eta\)'s denominator, \(P_{34}\), \(Q_5\), and every fiber quadratic above the \(34\) roots \(R_{34}\) of \(P_{34}\), [`CoverResidue.lean`](CoverResidue.lean) proves:

- `regularAt_eta_L_of_notMem`: \(\eta_L\) has no finite poles outside \(\{0\} \cup R_{Q_5} \cup R_{34}\), where \(R_{Q_5}\) is the set of \(5\) roots of \(Q_5\).
- `residue_eta_L_at_R34` and `sum_R34_eq_sheet_div`: at every \(r \in R_{34}\), the simple-pole residue \(\operatorname{Res}_{U = r}(\eta_L)\) coincides with \(-P_{18} / (81 \det J_{\mathrm{fib}})\) on a nondegenerate sheet above \(r\), so there exists \(w_{H,L} \in \mathrm{CoverL}^4\) satisfying
\[
2 W_2 H_0^2 \operatorname{resDiv}_{W,\mathrm{CoverL}}(w_{H,L}) = \sum_{r \in R_{34}} \operatorname{Res}_{U = r}(\eta_L).
\]

## 5. Local residues at \(U = 0\), \(U = \infty\), and \(Q_5 = 0\)

The remaining poles of \(\eta_L\) on \(\mathbb{P}^1_U\) are evaluated exactly in three dedicated modules, with the exact target polynomials stored in [`LocalResidueData.lean`](LocalResidueData.lean) and [`Q5WeightsData.lean`](Q5WeightsData.lean) and denominator factor \(L_K = 77 S - 210 Q + 45\):

1. **Pole at \(U = 0\) ([`LocalResidueU0.lean`](LocalResidueU0.lean)):** Over `LaurentSeries K5`, the two branches of \(W^2 + b_W W + c_W = 0\) around \(U = 0\) have valuations \(v_U(W_1) = 0\) and \(v_U(W_2) = 1\). Tracking exact leading valuations and dual-number jets proves that branch \(1\) has vanishing residue (`br1_0_eta_AC_coeff_neg_one`) while branch \(2\) contributes `toK5_RU` (`br2_0_eta_AC_coeff_neg_one`), establishing
\[
\operatorname{Res}_{U = 0}(\eta) = R_U.
\]
2. **Pole at \(U = \infty\) ([`LocalResidueInfAlg.lean`](LocalResidueInfAlg.lean), [`LocalResidueInf.lean`](LocalResidueInf.lean)):** Expanding in \(t = U^{-1}\) over `LaurentSeries K5`, the two branches satisfy \(v_t(W_1) = -2\) and \(v_t(W_2) = -1\). Branch \(2\) vanishes at order \(t^1\) (`br2_inf_eta_AC_coeff_one`) while branch \(1\) evaluates to \(-R_\infty / L_K^2\) (`br1_inf_eta_AC_coeff_one`), establishing
\[
\operatorname{coeff}_\infty(\eta) = -\frac{R_\infty}{L_K^2}.
\]
3. **Spurious poles at \(Q_5(U) = 0\) ([`LocalResidueQ5Alg.lean`](LocalResidueQ5Alg.lean), [`LocalResidueQ5Poly.lean`](LocalResidueQ5Poly.lean), [`LocalResidueQ5Bridge.lean`](LocalResidueQ5Bridge.lean), [`LocalResidueQ5Trace.lean`](LocalResidueQ5Trace.lean), [`LocalResidueQ5CheckA.lean`](LocalResidueQ5CheckA.lean), [`LocalResidueQ5CheckB.lean`](LocalResidueQ5CheckB.lean), [`LocalResidueQ5.lean`](LocalResidueQ5.lean)):** Splitting \(\eta_{A_C}\) into its principal part at \(Q_5 = 0\) plus a remainder regular at every \(r \in R_{Q_5}\) reduces \(\sum_{r \in R_{Q_5}} \operatorname{Res}_{U = r}(\eta_L)\) to a linear combination of the \(13\) Euler power sums \(\sum_{r \in R_{Q_5}} r^k / (Q_7(r) Q_5'(r))\) (\(0 \le k \le 12\)). These power sums are certified algebraically in \(K_5\) from the exact recurrence relations of \(Q_5\) and \(Q_7\) (`Q5_Q7_recurrences_K5`, `sum_RQ5_power_eq_W_k`). The resulting polynomial identity in \((S, Q, T, x, y)\) is verified in the kernel by a factored \(2\text{D}\) Kronecker (in \(S, Q\)) \(\times\) \(1\text{D}\) centered grid (in \(T\)) check (`master_bivL_zero_K5`), proving
\[
\sum_{r \in R_{Q_5}} \operatorname{Res}_{U = r}(\eta_L) = \iota_L\!\left(\frac{R_{Q_5}}{L_K^2}\right).
\]
4. **Global residue cancellation ([`LocalResidueQ5.lean`](LocalResidueQ5.lean)):** An exact \(5\)-variable Kronecker check (`global_residue_cancellation`) verifies
\[
P_{\mathrm{horiz}} = -\frac{R_\infty}{L_K^2} - R_U - \frac{R_{Q_5}}{L_K^2} \qquad \text{in } K_5.
\]

## 6. Global residue theorem, descent, and certificate closure

In [`Certificate.lean`](Certificate.lean), the global rational residue theorem ([`Residues.lean`](../../formal/lean/HodgeComputer/Constructions/EllipticCompanions/Residues.lean), `CrossedRationalResidue.residue_sum_eq_infinity`) applied to \(\eta_L\) over \(\{0\} \cup R_{Q_5} \cup R_{34}\) gives
\[
\operatorname{Res}_{U = 0}(\eta_L) + \sum_{r \in R_{Q_5}} \operatorname{Res}_{U = r}(\eta_L) + \sum_{r \in R_{34}} \operatorname{Res}_{U = r}(\eta_L) = \operatorname{coeff}_\infty(\eta_L).
\]
Substituting the three local evaluations and `global_residue_cancellation` yields `sum_R34_eta_L`:
\[
\sum_{r \in R_{34}} \operatorname{Res}_{U = r}(\eta_L) = \iota_L(P_{\mathrm{horiz}}).
\]
Adding the Poisson field \(\iota_L(w_V)\) to the summed horizontal sheet field \(w_{H,L}\) cancels \(P_{\mathrm{horiz}}\) completely:
\[
\operatorname{resDiv}_{W,\mathrm{CoverL}}\bigl(\iota_L(w_V) + w_{H,L}\bigr) = \iota_L\!\left(\frac{N_{A,Q}}{2 W_2 H_0}\right).
\]
Applying finite normalized-trace descent ([`FiniteTrace.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/FiniteTrace.lean), `ResidueCalculus.finiteNormalizedTrace_firstOrder`) over the finite extension \(\mathrm{CoverL} / K_5\) descends this equation to a rational field \(w_{\mathrm{tot}} \in K_5^4\). Setting
\[
w_{\mathrm{final}} = \frac{1}{2}\!\left(w_{\mathrm{tot}} - \left(0, 0, 0, \frac{y M_A}{H_0}\right)\right) \in K_5^4
\]
satisfies \(\operatorname{src}_X + \operatorname{resDiv}_W(w_{\mathrm{final}}) = 0\) by `radial_normal_chart_identity` (`exists_K5_pde_solution`). Finally, `SymmetricPiola.certificate_of_K5_pde` lifts \(w_{\mathrm{final}}\) back to \(\mathbb{C}[X_0, X_1, X_2, Y_0, Y_1, Y_2]\) and closes `Submission.certificate` in [`Solution.lean`](Solution.lean).

### Simplifying the field before summing over the sheets

The form of `w_horiz` in [`SheetCalculus.lean`](SheetCalculus.lean) separates the three terms in the divergence calculation. Combining them removes two apparent denominators. First, the three minors of \(dU\wedge dV\) used in `w_horiz` satisfy
\[
(J_S,J_Q,J_T)=\frac{\det M_{abSQ}}{\det J_{\mathrm{fib}}}\cdot(a,b,1).
\]
This is the [Jacobian identity of §3B.11](../../docs/03b-weighted-threefolds.md#moving-lines-on-an-auxiliary-cubic-threefold), used in `sheet_horiz_identity`. The contraction `w_of_1form` is linear in this triple, so the factor \(\det M_{abSQ}\) cancels its reciprocal in all three weights.

Second, write \(\beta\) for the form `br_fn`. The three one-forms being contracted are
\[
\alpha_Y=\frac{D_Y}{G}\cdot\beta,\qquad
\alpha_X=-\frac{D_X}{G}\cdot\beta,\qquad
\alpha_0=\frac{N}{H_0\cdot G}\cdot\beta,\qquad
N=A_1\cdot D_Y-B_1\cdot D_X.
\]
The weights have common denominator \(81\det M_{abSQ}\) and respective numerators \(A_Y,A_X,A_{0U}/U+A_{0V}/V\) (`A_Y`, `A_X`, `A_0U`, `A_0V`). To cancel these divisions, write \(A_1=V\cdot A_*\) and \(B_1=U\cdot B_*\), with \(A_*,B_*\) polynomial by `A1_of` and `B1_of`. Set \(C=A_*+B_*+9H_0\). Then \(E_0=0\) gives \(V\cdot A_*+U\cdot B_*=U\cdot V\cdot C\). Using this relation in the first or second term of \(N\) gives
\[
\begin{aligned}
N_U:=N/U&=V\cdot C\cdot D_Y-B_*\cdot(D_X+D_Y),\\
N_V:=N/V&=A_*\cdot(D_X+D_Y)-U\cdot C\cdot D_X.
\end{aligned}
\]
Thus both quotients have polynomial representatives. If \(\mathcal C(\beta,a,b,1)\) denotes the contraction with the triple \((a,b,1)\), the same sheet field takes the form
\[
w_{\mathrm{horiz}}=
\frac{A_{0U}\cdot N_U+A_{0V}\cdot N_V+
H_0\cdot(A_Y\cdot D_Y-A_X\cdot D_X)}
{81H_0\cdot G\cdot\det J_{\mathrm{fib}}}
\cdot\mathcal C(\beta,a,b,1).
\]

These identities hold on the nondegenerate sheets of §3. Thus summing the field over the 34 sheets requires no separate norms of \(\det M_{abSQ}\) or \(U\cdot V\). Further cancellations in the sum, the behavior at chart boundaries and the denominators of the physical lift would all matter for an expanded certificate.

## Module map and attribution

- [`PhysicalField.lean`](PhysicalField.lean), [`K5Field.lean`](K5Field.lean), [`SymmetricPiola.lean`](SymmetricPiola.lean): quotient field \(K_5\), radial normal-chart identity, and \(6 \times 6\) ambient Piola lift.
- [`VerticalData.lean`](VerticalData.lean), [`VerticalIdentity.lean`](VerticalIdentity.lean): \(7\)-term Poisson field \(w_V\) and its divergence identity with remainder \(P_{\mathrm{horiz}}\).
- [`SheetCalculus.lean`](SheetCalculus.lean), [`CoverAlgebra.lean`](CoverAlgebra.lean), [`CoverResidue.lean`](CoverResidue.lean): moving-line incidence calculus on \(H_{\mathrm{cub}} = 0\), quadratic elimination cover \(A_C\), splitting field \(\mathrm{CoverL}\), and the \(34\)-sheet residue sum.
- [`LocalResidueData.lean`](LocalResidueData.lean), [`Q5WeightsData.lean`](Q5WeightsData.lean), [`LocalResidueU0.lean`](LocalResidueU0.lean), [`LocalResidueInfAlg.lean`](LocalResidueInfAlg.lean), [`LocalResidueInf.lean`](LocalResidueInf.lean), [`LocalResidueQ5Alg.lean`](LocalResidueQ5Alg.lean), [`LocalResidueQ5Poly.lean`](LocalResidueQ5Poly.lean), [`LocalResidueQ5Bridge.lean`](LocalResidueQ5Bridge.lean), [`LocalResidueQ5Trace.lean`](LocalResidueQ5Trace.lean), [`LocalResidueQ5CheckA.lean`](LocalResidueQ5CheckA.lean), [`LocalResidueQ5CheckB.lean`](LocalResidueQ5CheckB.lean), [`LocalResidueQ5.lean`](LocalResidueQ5.lean): local residue evaluations at \(U = 0\), \(U = \infty\), and \(Q_5 = 0\), plus global residue cancellation.
- [`Certificate.lean`](Certificate.lean), [`Solution.lean`](Solution.lean): global residue assembly, normalized-trace descent, and final theorem `Submission.certificate`.

The mathematical existence background and moving-lines residue construction are developed in [Chapter 3](../../docs/03-geometric-support.md), [Chapter 3B, §3B.11](../../docs/03b-weighted-threefolds.md#3b11-moving-lines-on-a-cubic-threefold-and-global-residue-cancellation), and [Chapter 5, §5.8](../../docs/05-computation.md#58-factored-kronecker-grid-verification-and-algebraic-residue-evaluation). The formal proof builds on the shared library packages [`QuadraticCovers`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/README.md) ([`PairAlgebra.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/PairAlgebra.lean), [`LaurentJets.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/LaurentJets.lean), [`RationalCoverResidues.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/RationalCoverResidues.lean)), [`PolynomialEncoding`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/README.md) ([`BivariateExpressions.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/BivariateExpressions.lean), [`KroneckerCheck.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/KroneckerCheck.lean), [`PolyOps.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/PolyOps.lean)), [`Piola.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/Piola.lean), [`FiniteTrace.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/FiniteTrace.lean), and [`Residues.lean`](../../formal/lean/HodgeComputer/Constructions/EllipticCompanions/Residues.lean). Symbolic discovery, residue elimination, and Lean formalization were carried out with AI assistance under contributor supervision.
