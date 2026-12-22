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

These identities hold on the nondegenerate sheets of §3. Thus summing the field over the 34 sheets requires no separate norms of \(\det M_{abSQ}\) or \(U\cdot V\).

### The poles on the generic conic

Over \(K=\mathbb C(S,Q,T)\), the affine conic \(F_5=0\) carries **136 simple poles** of \(w_{\rm final}\). They form a single closed point of degree \(136\) over \(K\). The calculation below concerns this particular field. It supplements the existence proof and uses a separate exact verification in [`verify-symmetric-poles.py`](../../scripts/verify-symmetric-poles.py).

Put \(k=(V-1)/(U-1)\) on each sheet. The only possible affine poles of this summand satisfy
\[
 D_X+k\cdot D_Y=0.
\]
At such a point \(E_0=0\) gives \(N=-9U\cdot V\cdot H_0\cdot D_Y/(U-1)\). Thus the scalar numerator of the simplified field, after removing \(H_0\cdot D_Y/(U-1)\), is
\[
 (U-1)\cdot A_Y+(V-1)\cdot A_X-9V\cdot A_{0U}-9U\cdot A_{0V}.
\]
The verification checks that this is nonzero on every sheet. The contraction in the \(T\) component is \(2S\cdot T\cdot(L_X\cdot dL_Y-L_Y\cdot dL_X)\) evaluated on the tangent \(F_x\cdot\partial_y-F_y\cdot\partial_x\). It cannot vanish at a simple zero of \(G\). Indeed \(P_Q=-U\cdot V\cdot G\) on the conic. If both linear forms vanish, so does the differential of \(P_Q\). Otherwise vanishing of the contraction makes their derivative vector proportional to their value vector, again giving zero derivative of \(P_Q\).

The line equations depend only on \(S,Q,T\). In particular all the factors in the denominator except \(G\) are constant along the conic. To check simplicity, form the product of the 34 polynomials \(D_X+k\cdot D_Y\) and multiply by its conjugate under \(x\mapsto-x\), using \(3S\cdot x^2=-3T\cdot y^2-H_0\). This gives a polynomial of degree at most \(136\) in \(y\). At \((S,Q)=(2,3)\) modulo \(1009\) the script finds 34 solutions of the line equations with distinct \(U\), invertible fiber Jacobians and nonzero elimination pivots. In each test the product with its conjugate is squarefree of degree \(136\), coprime to \(D_Y\) and to \(x^2\) expressed in \(y\). The factor degrees are
\[
\begin{array}{c|l}
T&\text{degrees}\\ \hline
5&10,10,116\\
11&4,66,66\\
17&1,1,2,10,10,20,92 .
\end{array}
\]
Choose lifts of \(S,Q,T\) in each of these residue classes in \(\mathbb Q_{1009}\), algebraically independent over \(\mathbb Q\). The simple line solutions lift by Hensel’s lemma. They exhaust the generic sheets since their 34 distinct \(U\) are roots of \(P_{34}\) by §4. The squarefree product gives four transverse intersections on each sheet, exhausting the Bézout bound. They lift as well. Consequently all 136 zeros are distinct even after projection to \(y\). The sheet sum is Galois invariant, so normalized trace preserves it. Only one sheet has a pole at each point, and the Poisson and radial terms are regular there. The product with its conjugate is therefore the least common denominator in \(K[y]\), up to a unit, when using the basis \(1,x\) as in [the lift](K5Field.lean).

For irreducibility, fix an embedding of \(\overline{\mathbb Q}\) in \(\overline{\mathbb Q}_{1009}\) for all the lifts. In the absolute Galois group of \(\mathbb Q(S,Q,T)\) consider the inverse image of the decomposition group at this prime of the constants. Each lift embeds the field of rational functions into the local field. The resulting local Galois images lie in this inverse image and map onto the same decomposition group on constants. The inverse image acts transitively on the 136 points since it contains Frobenius elements of the first two types, which have no common proper nonempty subset sum. At the third lift the entire local Galois group fixes a point. Its image together with the geometric subgroup generates the inverse image. Thus the geometric subgroup alone is transitive. This proves irreducibility over \(K\) by extension of algebraically closed constants. In particular the 34 distinct slopes form a single orbit as well.

### The equation on the sextic

The pole just found pulls back to a single irreducible divisor cut out by an equation of degree \(342\). To compute the degree, homogenize the base to \((S,Q,T,W)\), where \(W\) replaces \(V_0=1\). In this calculation we write
\[
 e=243H_{\rm cub}=A\cdot U^2V+B\cdot UV^2+C\cdot UV+D\cdot V+E\cdot U,
\]
with \(A=-4(S-3Q)^3,\ B=-4(T-3W)^3,\ D=-25S(5S-9Q)^2,\ E=-25T(5T-9W)^2\). Take the [directional resultant](../../docs/02-explicit-constructions.md#a-directional-resultant) \(R\) of the three positive Taylor terms of \(e\) in \(S,Q,T\). Put \(p=R/(U^2V^5)\). After substituting \(V=1+k(U-1)\), form \(J=\operatorname{Res}_U(e,p)\) in degrees \(3,24\). The primitive slope polynomial is proportional to
\[
 \frac{J}{k^{12}(k-1)^5(A+kB)^3\cdot W^{18}S^3(5S-9Q)^{12}(5T-9W)^6}.
\]

We give the degree and boundary checks. The resultant \(R\) has multidegree \((6,3,2)\) in the Taylor terms, hence base degree \(15\). Wherever the linear term has a unit coefficient, restrict the other terms to its kernel. If both vanish to order one the resultant vanishes to order at least five. If their reductions are powers of the same linear form, the Sylvester matrix has nullity at least two. The latter test applies at \(U=0\) and to the top total degree in \(U,V\), since the limiting cubics depend on only two linear forms. At \(V=0\) the leading cubic depends on \(T\) alone in the moving directions, so the former test applies. This gives the divisions in \(p\) and total degree at most \(33-2-7=24\). Thus \(J\) has base degree \(3\cdot15+24\cdot3=117\).

The resultant \(J\) is the product of \(p\) over the three roots of \(e\) times \((k\cdot(A+kB))^{24}\). Compute orders at generic points of each boundary. We may switch from \(dW=0\) to any other direction chart with unit base coordinate when \(W\) is a unit. Indeed on \(e=0\), projection along the base point from \(dW=0\) to \(dS=0\) has determinant \(\pm W/S\). Adding multiples of the base point changes higher Taylor terms only by multiples of lower ones. The transformation law for the resultant therefore supplies a factor \((W/S)^6\) in the original chart, giving \(W^{18}\) in \(J\).

- At \(A+kB=0\) one root escapes to infinity. After dividing \(e\) by \(U^3\), the limiting sum of two cubes vanishes at the base point. On its tangent plane the quadratic and cubic terms both vanish. This gains three orders beyond the two already counted at infinity.
- At \(k=0\) one root has \(U\) of order \(-1\) and \(V\) of order \(1\). The leading cubic of \(k\cdot e\) depends only on \(S-3Q,T\) in the moving coordinates. Thus \(R\) has order at least \(-11+2\), and \(p\) at least \(-12\), giving \(12\) in \(J\). Switching to \(dQ=0\) and interchanging the roles of \(U,V\) at \(1/k=0\) gives order at least \(24-9-2+5=18\) in the reversed resultant, so \(\deg_k J\le 3\cdot24-18=54\). At \(k=1\) one root has both \(U,V\) of order one in \(k-1\). The leading cubic is a linear combination of \(D,E\). It contains a line through the base point, obtained by fixing the ratio of the two forms before squaring and imposing the remaining linear relation. Thus \(R\) has order at least \(11+1\), giving five in \(p\).
- At \(S=0\) a root has \(\operatorname{ord}(U)=1\) and the linear equation forces \(dS=O(S)\), giving order at least \(5-2=3\) in \(p\). At \(\delta=5S-9Q=0\) a root has \(\operatorname{ord}(U)=2\). The linear term has order one and its normalized equation forces \(d\delta=O(\delta)\). The restricted higher terms have order at least two. Thus \(R\) has order at least \(6+2\cdot5=16\), leaving \(12\) in \(p\). At \(5T-9W=0\) the same calculation with \(\operatorname{ord}(V)=2\) leaves \(16-10=6\).

The displayed quotient therefore has base degree \(69\) and slope degree at most \(34\). All 34 distinct slopes are roots because the line supplies a common direction and transitivity excludes the exceptional values \(0,1,-A/B\). The script checks primitivity by restriction to a projective line modulo \(1000003\). Three slope evaluations retain degree \(69\) and have gcd one. A common base factor would give a common projective zero on this line.

Substitute \((e_{1,X}^2,Q_X,e_{1,Y}^2,Q_Y)\) and evaluate the binary slope form at \((-\Delta_X^2,\Delta_Y^2)\). This gives degree \(2\cdot69+6\cdot34=342\). No vertical component appears. Indeed in the symmetric coordinates set \(r=e_{3,X}+e_{1,X}^3-2e_{1,X}Q_X\) and similarly \(s\) for the other block. The fiber is \(3r^2+3s^2+H_0=0\), with \(H_0\) homogenized. The discriminants are quadratics in \(r,s\) with leading coefficients \(-27\) and linear coefficients \(10e_{1,X}(5S-9Q),10e_{1,Y}(5T-9W)\). Constancy of their ratio on a smooth conic forces both linear coefficients to vanish. On either line over \(H_0=0\) it requires \(S(5S-9Q)^2+T(5T-9W)^2=0\), coprime to \(H_0\). To see coprimality restrict to \(Q=S,\ W=0\), giving \(16S^3+25T^3\) and \(-S^3-2T^3\). Both exceptions have codimension at least two. The map to symmetric coordinates is finite, and every affine fiber in \(r,s\) has dimension one.

Finally, ordering the coordinates and choosing the relative sign amounts to splitting the two cubics
\[
 S z^3-S z^2+Q z-(x-S+2Q),\qquad
 T z^3-T z^2+z-(y-T+2)
\]
and adjoining \(\sqrt{S/T}\). The script exhibits five regular points modulo \(1009\) whose Frobenius types in \(S_3\times S_3\times C_2\) are
\[
 (1,1,+),\quad (2,1,+),\quad (1,2,+),\quad (3,3,+),\quad (3,2,-),
\]
where \(2,3\) denote cycle lengths. Use algebraically independent lifts as before. Conjugating the two separate transpositions by the pair of 3-cycles generates both symmetric groups. The last element supplies the sign. At the split point the local group fixes all the choices, so the geometric group is again the full group. This proves the assertion about the pullback.

### What the lift forces

The coordinate Jacobian, weight and normal derivative are units at the generic point of this divisor, so the pole persists on the sextic. Moreover, the specific ambient construction in [`SymmetricPiola.lean`](SymmetricPiola.lean) forces a second divisor. It represents the \(T\) component by \(n/d\), with \(d\) independent of \(x\), before dividing by the weight. The irreducible degree-\(136\) polynomial in \(y\) must divide \(d\). It cannot cancel completely in the ambient fraction, since cancellation there would give a regular representative on the conic at the pole.

Thus the ambient field has a pole above the whole hypersurface given by this polynomial with \(x\) free. Its intersection with the conic includes the conjugate under \(x\mapsto-x\). In symmetric coordinates this replaces \(r\) by \(-r\), preserving the degree of the equation and the argument excluding vertical components. The conjugate is distinct by injectivity of the projection to \(y\) on the original 136 points. It also pulls back with multiplicity one. At the original closed point \(D_X(-x)\) is nonzero, since its norm has degree at most four in \(y\). Hence the covering and the coordinate change are étale at the generic points of both loci. Near each, pulling back the ambient fraction and applying the invertible Piola matrix preserves its pole along the ambient hypersurface. Every ambient clearing must vanish on both loci.

Each locus has class \(342\) times the hyperplane class. Comparing degrees on the sextic gives a lower bound of \(684\) for any legal homogeneous clearing of this ambient field. Both vanishings survive [homogeneous extraction](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean), since adding a multiple of \(F\), multiplying by a polar, taking homogeneous components on a cone and raising to a power all preserve them. This bound is specific to the chosen lift. Over \(K\), allowing the ambient denominator to depend on \(x\) avoids the second copy. One can lift the displayed sheet sum itself, whose common denominator on this chart is the product of the 34 linear combinations of discriminants. The next section examines the remaining base and boundary factors for this alternative lift.

## 7. A proposed degree-342 denominator

The aim is to realize the divisor of §6 with no extra components. The accepted existence proof above is independent of this refinement. In Lean, [`Ordering.regular_of_moments`](Ordering.lean) and [`Slope.verify342`](Projective.lean) reduce it to polynomiality of the symmetric moments of the descended field and their common radial value at \(W=0\). The sheet calculation below gives an unconditional multiplier on the generic conic. The remaining scalar division, the comparison of the two formulas for the field and the extension over the base still require formalization.

### The two polynomial conditions

Use the symmetric coordinates \(a=e_{1,X}, b=e_{1,Y}, Q=Q_X,W=Q_Y, r=e_{3,X}+a^3-2aQ, s=e_{3,Y}+b^3-2bW\). Set \(S=a^2,T=b^2,x=r/a,y=s/b\). In this section \(z=(S,Q,T,W,x,y)\) has ordinary degree one in quotient coordinates, hence weight two upstairs. Write \(Z=(S,Q,T,W)\). Then
\[
 F=H(Z)+3Sx^2+3Ty^2,\qquad \mathcal R=\mathbb C[a,b,Q,W,r,s]/(H+3r^2+3s^2).
\]
Write \(D_X,D_Y\) for the squared Vandermondes before setting \(W=1\). Let \(P\) be the primitive binary slope form of §6 at \((-D_X,D_Y)\), of degree \(2\cdot69+6\cdot34=342\) upstairs.

Let \(p\) be \(W^3\) times the chart field of §6 at \(z/W\), before division by the weight, with \(p_W=0\) and with \(p_x\) supplied by the normal equation. Use the component order of \(z\). Thus \(dF(p)=W H_{\!A}\) on \(F=0\), where \(H_{\!A}=ST(x-S+2Q)(y-T+2W)\). In particular \(H_{\!A}=ab A\). The Piola normalization gives the symmetric velocity
\[
 V_a=\frac{p_S}{2a\,abW},\quad V_b=\frac{p_T}{2b\,abW},\quad V_Q=\frac{p_Q}{abW},\quad V_W=0,\quad
 V_r=\frac{a p_x}{abW}+x V_a,\quad V_s=\frac{b p_y}{abW}+y V_b.
\]
We prove \(WPV\in\mathcal R^6\) and \(WPV\bmod W=\lambda(a,b,2Q,2W,3r,3s)\).

### A compact equation

The equation can be evaluated using a cubic algebra. Write the cubic in §6 as
\[
 e=(A_c U+B_c V+C)UV+D V+E U .
\]
Put \(n=-D_X,\ d=D_Y,\ k=n/d,\ a_0=7A_c,\ b_0=7B_c\) and \(L=n(a_0d+b_0n)\). Substitute \(V=1+k(U-1)\) in \(7d^2 e\). This gives a cubic \(L U^3+g_2U^2+g_1U+g_0\). Use the free cubic algebra
\[
 t^3=-g_2t^2-g_1Lt-g_0 L^2,\quad u=t,\quad v=nt+(d-n)L .
\]
Its norm is a three-by-three determinant. In the algebra take the cubic in the base variables given by \(7d^2 L^3 e\) at \(U=u/L,V=v/(dL)\), freezing the fiber parameters and scale. Use twice its gradient in \(S,Q,T\), say \((f,g,h)\), and restrict the quadratic and cubic Taylor terms to directions
\[
 (-h,0,f)z+(-g,f,0)z'.
\]
Multiply these binary forms by four and two respectively, writing their coefficients as \(q_i,c_i\) in increasing powers of \(z'\). All terms can be evaluated by trilinear polarization. Form
\[
 r_0=q_2^2c_0-q_0(q_2c_2-q_1c_3),\qquad
 r_1=q_2^2c_1-q_2q_0c_3-q_1(q_2c_2-q_1c_3).
\]
Then take the ratio
\[
 \frac{\operatorname{Nm}(q_2 r_0^2-q_1r_0r_1+q_0 r_1^2)}
 {\operatorname{Nm}(q_2^2 f^6 u^2 v^5)\,
 d^{45}L^{54} n^{12}(n-d)^5(a_0d+b_0 n)^3
 W^{18}S^3(5S-9Q)^{12}(5T-9W)^6}.
\]
Indeed the first division by \(q_2^2\) gives the binary resultant by reduction modulo the quadratic. The sixth power of the pivot converts it to the directional resultant. The doubled gradient and the two rescalings leave a scalar \(2^{14}\) per root. The cubic scaling contributes \((7d^2L^3)^{11}\), while \(u^2v^5=d^5L^7 U^2V^5\). Taking the norm and using \(L=7d^2k(A_c+kB_c)\) gives \(2^{42}7^{54}\) times the binary specialization in §6, in its resultant normalization. In particular the divisions are exact by the boundary orders there. The raw numerator and denominator upstairs have degrees 4776 and 4434.

**Division inside the cubic algebra.** In fact the entire factor inside the denominator norm divides before taking norms. Here is a calculation valid even with zero divisors. The binary numerator is \(q_2^2\) times the Sylvester determinant by expansion. In the three Taylor forms before restriction, terms involving the third direction coordinate are divisible by \(u\), and the pure terms in the first two coordinates by \(v\). In particular the linear coefficients are \((v\cdot f',v\cdot g',u\cdot h')\). Scale the third direction by \(v\) and divide each form by \(v\), term by term. In the new frame the linear coefficients are \((f',g',u\cdot h')\). Returning to the original restricted forms multiplies each by \(v\) and scales the second frame vector by \(v\). The determinant gains \(v^{3+2+6}=v^{11}\).

Put
\[
 A'=(-u\cdot h',0,f'),\quad B'=(-g',f',0),\quad C'=(0,-u\cdot h',g').
\]
Write \(R(A',B')\) for the binary resultant in these directions. Since \(g'\cdot A'=f'\cdot C'+u\cdot h'\cdot B'\), shear invariance gives
\[
 (g')^6\cdot R(A',B')=(f')^6\cdot R(C',B').
\]
In the second frame every coefficient except \(q_2,c_3\) is a multiple of \(u\). The Sylvester determinant therefore contains \(u^2\). Treat \(g'\) first as an indeterminate. Comparing coefficients removes \((g')^6\) from the divisibility by \((f')^6\cdot u^2\) before specializing. Treating \(f'\) as an indeterminate in turn shows that the same quotient works for the other pivot. Restoring \(v^{11}\) gives exactly \(f^6\cdot u^2\cdot v^5\). Taking determinants of multiplication now removes degree 2976 from both raw expressions. This leaves degrees \(1800\) and \(1458\).

**Two double roots.** Another \(1140\) degrees come from \(L^{52}d^{34}\). Write \(I=(t,L)\) and \(J=(t-L,d)\) in the monic cubic algebra. Modulo \(L\) the cubic has a double root at zero. Modulo \(d\) it has a double root at \(L\), since the original cubic reduces to \(b_0 n^2 U(U-1)^2\). In both cases the value at the double root is divisible by the **square** of the parameter. For the second root this follows by setting \(U=V=1\) before clearing \(d^2\).

One can choose a quotient inside the norm in \(I^{26}\), and likewise one in \(J^{17}\). For the first ideal give \(u,v,L\) weight one. For the second give \(v,d\) weight one, using \(v=n(t-L)+dL\). The Taylor forms before restriction have respective weights three and two under these scalings. The raw numerator inside the norm has weights \(69,46\), and the removed factor has weights \(43,29\). To justify subtraction in an algebra with zero divisors, apply the frame division in the Rees algebra of each ideal. Multiply the weight-one inputs by an indeterminate and take the component of the quotient in degree \(26\) or \(17\).

Here is the norm calculation. If the generator \(z\) satisfies \(z^3=c z^2+b\cdot h z+a\cdot h^2\), use the lattice with basis \(h,z,z^2\). Multiplication by \(z\) has matrix \(M\) with determinant divisible by \(h^2\) and adjugate \(h B\). The operators \(M,B\) commute. Three vectors in \((M,h)^j\) times the lattice have determinant divisible by \(h^{2j}\). Expand each column as \(M x+h y\) and induct. The only mixed term needing a second factor of \(h\) is
\[
 \det(Mx,My',h y'')=h^2\det(x,y',B y'').
\]
Apply this to the three columns of multiplication by the quotient. The change of lattice does not change the determinant. Take \((z,h)=(t,L)\) and \((t-L,d)\). To combine the two divisions first take \(d\) indeterminate, so \(d\nmid L\), then specialize. The remaining degrees are \(660\) and \(318\). The remaining scalar is
\[
 d^{11} L^2 n^{12}(n-d)^5(a_0d+b_0n)^3 W^{18} S^3(5S-9Q)^{12}(5T-9W)^6.
\]

One may specify the polynomial without choosing a quotient algorithm. Write the two raw expressions as \(N,D_0\) and use the point \(z_*=(-2,3,6,2i,3i,6i)\) of the sextic. Both expressions are nonzero there. On \(\ell=-X_0/2=1\), take the Taylor terms through degree 342 of
\[
 \frac{N}{D_0(z_*)}\sum_{j=0}^{342}\left(1-\frac{D_0}{D_0(z_*)}\right)^j
\]
about \(z_*\). Homogenize the degree-\(j\) term by evaluating it at \(z-\ell(z)z_*\) and multiplying by \(\ell(z)^{342-j}\). For an exact quotient the error vanishes to order 343, so this recovers it without changing the divisor.

### What clearing on the generic conic gives

The only denominators in a sheet value that vary along the conic are the factors \(G\). To see this over the splitting field, differentiate the four incidence equations along the conic. The right hand side of the linear system is zero, and the fiber Jacobian is invertible. Thus \(a,b,U,V\) here, with \(a,b\) denoting the two direction parameters of §3, are constants for this derivation. The simplification in §6 shows that the sheet multiplied by \(G\) is polynomial in \(x,y\) over these constants. It suffices for the binary form to vanish at each sheet slope. Indeed on the sheet with \(k_j=(V_j-1)/(U_j-1)\), the factor theorem gives a factor \(D_X+k_j\cdot D_Y\) after evaluation at \((-D_X,D_Y)\). This is a nonzero constant times \(G_j\) over the fiber. Thus the same form clears each summand independently. This step requires neither distinct slopes nor a product comparison up to a unit. Normalized trace preserves polynomiality since it commutes with the derivation and \(x,y\) are downstairs.

For the integral circuit one can work with the whole ray \(n=k_j d\) for \(d\ne0\). First exclude \(k_j=1,-A_c/B_c\). At the former value substitute \(V=U\) and cancel \(U\). At the latter use \(A_c U+B_c V=A_c+B_c\). In each resulting quadratic algebra take the norm of the binary frame resultant, scaling the root by the quadratic leading coefficient to make the equation monic. A line would force that norm to vanish. Both integral norms are nonzero already at \((S,Q,T)=(2,3,5)\). The remaining exception \(k_j=0\) would give \(V=1\).

Specialize \(t\) to \(LU\). At least one of the two pivots works, since otherwise the first row of \(M_{abSQ}\) would vanish. Shear this frame to put its first direction along the line. Both restricted forms now have zero constant coefficient, so their resultant vanishes. The corresponding pivot equation forces the **quotient inside the cubic algebra** to vanish there. The row \((1,t,t^2)\) therefore kills its multiplication matrix. This proves the norm vanishing even if the cancelled frame determinant vanishes on another branch. Neither \(L^{52}d^{34}\) nor the remaining scalar vanishes on the ray. The quotient by the proven factors is nonzero on the conic, as one checks on the raw numerator at \((S,Q,T,x,y)=(1,0,1,-1,0)\), where \((n,d)=(100,-16)\).

There is a useful elementary way to check that this leaves only a base denominator. Let \(\partial\) be the fiber derivative with \(\partial y=1\), and write a constant as \(a+b x\) over \(K_4=\mathbb C(S,Q,T,y)\). Put \(R=3Ty^2+H_0\). Differentiating \(b^2R=-3S(bx)^2\) and separating the coefficients of \(1,x\) gives \(\partial a=\partial(b^2 R)=0\), with the case \(b=0\) immediate. A reduced rational function killed by \(\partial\) has denominator dividing its derivative, hence independent of \(y\), and then its numerator is also independent of \(y\). For \(b=p/q\) reduced, write \(b^2R=A/d\) with \(d\) independent of \(y\). Thus \(q^2\mid dR\). Differentiating gives \(q\mid dR_y\), so \(q\mid d(R-yR_y/2)=d H_0\). This suffices for clearing even without determining the whole field of constants. The vertical summands have only base denominators to begin with. Thus for the actual solution \(w\) of §6 and the integral quotient \(p_{\rm red}\) after removing the frame norm and \(L^{52}d^{34}\), there are \(b\ne0\) in the base polynomial ring and polynomial representatives of all four components of \(b\cdot p_{\rm red}(-D_X,D_Y)\cdot w\). This is the conclusion of [`horizontal_solution`](Multiplier.lean). It does not imply that \(b\) can be omitted.

### Why a cubic algebra occurs

There is also a direct way to solve the equation of §1 using the same three roots. At a marked point of the conic, freeze \(k=-D_X/D_Y\). The roots correspond to the three singular members of the pencil through that point generated by \(F_5\) and \(D_X+kD_Y\).

In the [three-conic formula of §3B.11](../../docs/03b-weighted-threefolds.md#the-three-singular-conics-of-a-pencil) use \(W=1\), divide \(F_5\) by \(3\) and multiply both discriminants by \(-1/27\). The data in the book's notation are
\[
 (H,A,B)_{\rm book}=(H/3,A_c/729,B_c/729),\qquad
 (R,N)=\tfrac5{27}\cdot(5S-9Q,5T-9W),\qquad
 (X,Y)_{\rm book}=(S-2Q,T-2W).
\]
The cubic surface \(H=0\) is smooth already modulo five. The coupling terms drop out there. In the first block, if \(Q\ne0\) the two partials would require \(r=S/Q\) to satisfy \(2r^2-4r+1=r^2-r-1=0\), which is impossible. If \(Q=0\) they force \(S=0\). The second block gives the same conclusion.

For \(U=1+t,\ V=1+kt\) the determinant polynomial \(g\) in that formula is \(e/729\). The moving quadric is simply
\[
 \bigl(U\cdot(S-2Q)-(U-1)\cdot R\bigr)
 \cdot\bigl(V\cdot(T-2W)-(V-1)\cdot N\bigr).
\]
Dividing the resulting field by three gives normal component \(M_A\) for \(F_5\) and leaves its weighted divergence zero. This solves the residue equation directly. In fact it gives **the same field as the 34-sheet construction**. We compute the latter by residues and compare the two quadrics below.

### A residue formula for the field

Keep the letters \(A_c,B_c,C,D,E\) for the five coefficients of \(e\) in §6, reserving \(A\) for the source. Thus
\[
 h=e/(UV)=A_c U+B_c V+C+D/U+E/V,\qquad h(1,1)=243H.
\]
Put \(X=S-3Q,\ Y=T-3W,\ \chi=5S-9Q,\ \psi=5T-9W,\ R=5\chi/27,\ N=5\psi/27\). Then \(A_c=-4X^3,B_c=-4Y^3,D=-25S\chi^2,E=-25T\psi^2\).

Use the four quadrics \(M_U,M_V,M_Y,M_X\) given by the weights \(A_{0U},A_{0V},A_Y,A_X\) in §6, replacing each line minor `numM` by its monomial in \(Z\). For example \(M_U=\chi(-19708S/1257375+1472Q/1257375-16T/729+188W/2025)\). Define
\[
 \mathcal N=[V(-D+A_c U)D_Y-U(-E+B_c V)D_X]/27,\quad
 m=(M_U/U+M_V/V)\mathcal N+H(M_Y D_Y-M_X D_X).
\]
Here and below, for a variation only the quadrics are evaluated in the moving argument. The scalars multiplying them are frozen at the original point. Put \(9G=(U-1)D_X+(V-1)D_Y\).

For base directions \(d\) write \(l=Ux-(U-1)R,\ n=Vy-(V-1)N\), and set
\[
 b_x=-2STUn,\quad b_y=2STVl,\quad
 b_c=(S\,dT-T\,dS)ln+2ST[-l(V-1)dN+n(U-1)dR].
\]
With \(f=d_Z F,\ c=F_x b_y-F_y b_x\), define the six linear forms
\[
 L=W(c\,dZ,\ F_y b_c-f b_y,\ f b_x-F_x b_c)-c z\,dW.
\]
They annihilate \(Z\) on the sextic by substitution. This allows any direction frame complementary to \(Z\). At \(W=1,dW=0\) they are precisely the contractions in the sheet formula, including the dependent component.

Write \(\mathscr R(h)\) for the [directional resultant of §2.4B](../../docs/02-explicit-constructions.md#a-directional-resultant). At a fixed point of the parameter curve \(e=0\), use the cubic \(h\) with quadratic source \(m\). Contract its field \(z_m\) with \(L_i\) as in [§3B.11](../../docs/03b-weighted-threefolds.md#residues-of-a-moving-incidence-equation). The differential to sum is
\[
 \Omega_i=\frac{dU}{e_V}\cdot\frac{1}{UVG}\cdot
 \partial_{L_i\cdot m}\log\mathscr R(h)
 =\frac{dU}{e_V}\cdot\frac{6L_i(z_m)}{UVG}.
\]
Indeed the perturbation at \(Z+d\) is \(L_i(d)\cdot m(Z+d)\). It preserves the marked point because \(L_i(Z)=0\). The earlier divergence computation treats the moving parameters. Here we compute the field itself.

The curve is generically smooth on the torus. Indeed a singularity would require \(C\pm2\sqrt{A_cD}\pm2\sqrt{B_cE}=0\), excluded already at \(S=T=0,Q=1,W=0\). Its four boundary points have the local parameters below and \(dU/e_V=-dV/e_U\) is regular there.

**Sheet identity.** Twice the horizontal contribution to the final field (that is, the sheet sum before taking the half) is \(729/(16H)\) times the sum of the 34 sheet residues of \(\Omega\). To see this, first work with \(e/243\) as cubic. Use \(dT=1,dW=0\) at a simple sheet. In the [two determinants of §3B.11](../../docs/03b-weighted-threefolds.md#residues-of-a-moving-incidence-equation) the first columns differentiate in the two free direction coordinates. For the numerator the replacement column consists of the three coefficients of \(L_i(d)\cdot m(Z+t\cdot d)\). Its determinant is \(-16L_i(d)\cdot\operatorname{numM}(m)\) by expansion. The denominator is \(-J_{\rm fib}/(e_V/243)\) by expanding the full Jacobian along the constant equation. Switching from \(e/243\) to \(h\) multiplies the variation ratio by \(UV/243\). Comparing with §6 gives \(243^2/(16\cdot81)=729/16\). Scaling to general \(W\) follows by homogeneity.

To count the zeros, at each corner multiply \(h\) by a uniformizer \(t\). The resultant has degree eleven in the cubic. At low-low, mixed, mixed and high-high the orders of \(\mathscr R(th)\) are at least \(1,2,2,5\), respectively, by the common line, Sylvester nullity and vanishing of both restricted terms as in §6. Hence the total pole degree of \(\mathscr R(h)\) is at most \(10+9+9+6=34\). The 34 distinct sheets force equality throughout, simple zeros and no other zeros. In particular the common direction used above is unique and reduced. The global residue theorem now replaces the sum by **minus** the residues at the four corners and the three zeros of \(G\).

### Computing the residues

Write each residue in the normalization of \(\Omega\), before the minus sign. It is useful throughout that \(\partial_g\log\mathscr R(h)=t\,\partial_g\log\mathscr R(th)\).

**Mixed corner.** Let \(U=1/t,\ V\sim-Et/A_c\). Then \((dU/e_V)/(UV)\sim dt/E\), \(m/G\sim -A_c M_V/(3t)\). Write \(L_-\) for the coefficient of \(U\) in \(L|_{V=0}\). The residue is
\[
 B_1=\frac{-A_c}{3E}\lim_{t\to0}\partial_{L_-M_V}\log\mathscr R(th).
\]
Here is a formula including a check of which terms survive. Use coordinates \(X,Q,T,\psi\), with \(d\psi=0\). Eliminate \(dT\) using the linear term of \(th\). Its pivot tends to \(-A_c/T\). At the limit the tangent directions are \(o=(3,1,0,0)\) and \(j=(X,0,0,0)+3T e_T'\) in the original coordinates, where \(e_T'=(0,0,1,5/9)\). Lift them for nearby \(t\) by varying only along \(e_T'\). The limiting restricted quadratic and cubic in direction \(o u+j v\) are \(q v^2,\ q v^3/3\) with \(q=-12X^3\). The first-order terms come from \(C\), since \(E\) is linear in this frame. Set
\[
 r_0=C_{oo}/2,\quad h_1=C_{oj},\quad v_1=C_{ooj}/2,\quad w_1=C_{ojj}/2,\quad C(o)=27 .
\]
Subscripts indicate constant directional derivatives at \(Z\). With \(m_0=M_V\) and \(\ell=L_-\), define
\[
 \alpha=\frac{-54w_1+27h_1+v_1^2-4v_1r_0/3+r_0^2/3}{729},\qquad
 \beta=(r_0-v_1)/27.
\]
Then
\[
 E B_1=2T m_0(Z)\left(\ell(e_T')-\frac{C_{oo e_T'}}{162}\ell(o)\right)
 -\frac{\alpha(m_0)_o\ell(o)+\beta[(m_0)_j\ell(o)+(m_0)_o\ell(j)]+3(m_0)_j\ell(j)}9 .
\]
Indeed the resultant is the sixth power of the linear pivot times the binary resultant. For coefficients \(q_i,c_i\) indexed by the power of \(v\), the leading term of the binary resultant is \(t^2 q^3 27^2\). Its logarithmic partials in \(q_0,q_1,q_2\) tend to \((\alpha,\beta,3)/q\). The logarithmic partial in \(c_0\) starts with \(2/(27t)\), and the others are bounded. These follow by expanding the degree-two versus degree-three Sylvester determinant. The perturbation has zero cubic part in this frame because \(M_V\) is divisible by \(\psi\). The change of the eliminated direction in \(c_0\) supplies the \(C_{oo e_T'}\) term. Thus the logarithmic variation is bounded for the leading perturbation. For a general perturbation it is \(O(1/t)\). To discard the next term of \(t^2 Lm/G\), note that its quadratic factors are again multiples of \(\psi\). Indeed
\[
 \mathcal N/G=-9 B_* /(U-1)-9UVH D_Y/((U-1)G),\quad B_*=U(-E+B_cV)/27.
\]
Consequently the constant term of \(m/G\) involves only \(M_V\) and \(M_X/U\). The term of order \(t^2\) and higher in the normalized perturbation cannot contribute.

In detail, let the coefficients of the two binary forms be \((t r,t h,q)\) and \((t b,t v,t w,d)\), with entries now allowed to depend on \(t\). In the same reduction as for the compact equation put
\[
 A'=q^2b-tr(qw-hd),\qquad B'=q^2v-qrd-th(qw-hd).
\]
The resultant is \(t^2(qA'^2-thA'B'+trB'^2)/q^2\). Vary the quadratic by \((x',y',z')\) and the cubic by \((t i',0,0,0)\). Differentiating before specializing, then putting \(t=0, b=27, d=q/3\), gives
\[
 (\alpha x'+\beta y'+3z')/q+2i'/27
\]
for the logarithmic variation, with \((r,h,v,w)=(r_0,h_1,v_1,w_1)\) at the limit. This also explains why order one in the constant cubic coefficient has to be retained.

For \(B_2\) swap the two base blocks and use \(M_U\), retaining the original components of \(L\) and taking the coefficient of \(V\) at \(U=0\). The minus sign of the swapped differential cancels the sign change in the scalar. The constant term now involves \(M_U\) and the coefficient of \(V\) in \(M_Y|_{U=0}\), both multiples of \(\chi\).

**Low-low.** Take \(U=t,\ V\sim -Et/D\). The limiting cubic is \(D'-D E'/E\), where primes denote evaluation at a variable point. Its line through \(Z\) fixes \(S:T\) and \(\chi:\psi\), and meets the singular line at \(\chi'=\psi'=0\). The differential prefactor is \(-dt/(Et^2)\) to leading order. Set
\[
 m_{00}=(D M_V-E M_U)/3-9H M_Y(0,0)D_Y/(D_X+D_Y).
\]
This is the limit of \(m/G\). It vanishes at the indicated singular point. The limiting \(b_c\) is \(-ST RN/D\) times the linear term of the limiting cubic. Thus the limiting \(L\) is zero in the base entries and proportional to that linear term in the fiber entries. Replacing the latter linear term by the actual one for \(th\) changes the variation by \(O(t)\) times a perturbation vanishing at the singular point. Such a perturbation has zero first variation of the limiting resultant. Indeed the differential of evaluation on the line at the singular point annihilates both direction columns, so it tests the remaining equation, by the simple order one already proved. The same reasoning handles the first-order change in \(m/G\), since the limiting linear term vanishes along the line. For a perturbation equal to the actual linear term times a quadric, only the sixth power of the pivot changes. We get
\[
 B_{00}=\frac{6 W ST RN}{DE}m_{00}(Z)(0,0,0,0,F_y,-F_x).
\]
All base denominators cancel by the factors of the quadrics. Denote by \(B_{00}^0\) the part omitting the \(H\)-term. After division by \(H\) the other part has only \(D_X+D_Y\) in its denominator and its last two components are constant multiples of \(W(F_y,-F_x)D_Y/(D_X+D_Y)\).

**High-high.** Put \(U=1/t,\ V\sim k/t,\ k=-A_c/B_c\). Use \(dY=0\) and eliminate \(dX\). On \(dX=dY=0\) both restricted terms of \(th\) start at order one, with coefficients from \(C\). Moving the eliminated direction has no first-order effect at the limit, since the limiting higher terms are powers of \(dX\). The leading quadric of \(M_Y/(UV)\) is
\[
 -\frac{123236}{24249375}\left(\frac{C_o}{189}-\frac{10}{7}X^2\right).
\]
This follows by expansion of the weight. Multiplication by a linear form \(\ell\) therefore changes the two leading restricted forms by an infinitesimal change of variables \(d\mapsto d+\epsilon\ell(d)o\), up to the displayed constant and the factor \(1/189\). The \(X^2\) term contributes only to the linear equation in this frame. The logarithmic variation of the binary resultant under this change is \(6\ell(o)\). Writing \(L_{11}\) for the coefficient of \(UV\), the residue is
\[
 B_{\infty\infty}=\frac{54\cdot123236}{189\cdot24249375}\,
 \frac{H D_Y}{B_c D_X-A_c D_Y}\,L_{11}(o)
\]
where the sign uses \(dU/e_V\). More explicitly the scalar before simplifying is \(6(-123236/24249375)/189\) times \(9 H kD_Y/[A_c(D_X+kD_Y)]\), since the differential prefactor is \(t^2dt/(A_c k)\). Only regularity over the base will be needed.

### Computing the three slope residues in one algebra

Write \(B_G\) for their sum, still before the minus sign. Put
\[
 k=-D_X/D_Y,\qquad V=1+k\cdot(U-1),\qquad f(U)=e(U,V).
\]
In the rank-three algebra defined by \(f\) use \(\lambda\) and \(E_1\) of [§5.8](../../docs/05-computation.md#evaluation-at-a-marked-point). Thus \(\lambda\) takes the quadratic coefficient of the remainder divided by the leading coefficient of \(f\), and \(E_1\) evaluates the remainder at one. Use the unscaled cubic and put
\[
 \rho=\mathscr R(e),\qquad
 \widehat m=(U-1)\cdot M_Y+(V-1)\cdot M_X-9V\cdot M_U-9U\cdot M_V,\qquad
 \nu_i=\partial_{L_i\cdot\widehat m}\rho.
\]
On \(G=0\), the weight relation in §6 gives \((U-1)\cdot m=H\cdot D_Y\cdot\widehat m\). Passing from \(h\) to \(e\) cancels \(1/(UV)\) in \(\Omega\), and the residue of \((dU/e_V)/G\) is \(-9/(D_Y\cdot f'(U))\) at a simple root. Since \(f(1)=243H\), interpolation followed by the marked-point identity gives
\[
 B_{G,i}=-9H\cdot\lambda\left(\frac{\nu_i}{(U-1)\cdot\rho}\right)
 =\frac1{27}\cdot E_1(\rho^{-1}\cdot\nu_i).
\]
Equivalently \(27B_{G,i}\) is the logarithmic variation of the three-by-three multiplication determinant of \(\rho\) in the rank-one direction \(\nu_i\otimes E_1\). This need not be a coefficient variation of the primitive equation \(P\).

### Cancellation at the marked point

The apparent pole in \(B_G/H\) has a polynomial correction. Work first with \(W=1,dW=0\). At \(U=V=1\) put \(m_0=(M_U+M_V)(Z)\). Let \(\xi\) be the vector of the three variations of \(\rho\) by the direction coordinates times \(\widehat m\) at this parameter. Keep the numerator, without dividing by \(\rho(1)\). The linear Taylor form of \(e\) is \(243\cdot dH\), and \(\widehat m(Z)=-9m_0\). The [linear-form calculation of §2.4B](../../docs/02-explicit-constructions.md#a-directional-resultant) gives
\[
 243\cdot dH(\xi)=6\cdot(-9m_0)\cdot\rho(1).
\]
This polynomial identity works off the incidence locus as well. On \(F=0\) substitution in \(L\) gives the first four components \(-4STH\cdot dZ\) and
\[
 L_x=2TxH\cdot dS-2STx\cdot dH,\qquad
 L_y=2SyH\cdot dT-2STy\cdot dH.
\]
Consequently, with the factor \(W\) restored in the definition of \(B_*^0\),
\[
\begin{aligned}
 B_*^0&=\frac{12 W ST}{729}\cdot m_0\cdot(0,0,0,0,x,y),\\
 g&=\nu-27B_*^0\cdot\rho,\\
 g(1)&=H\cdot(-4ST\cdot\xi_S,-4ST\cdot\xi_Q,-4ST\cdot\xi_T,0,
                     2Tx\cdot\xi_S,2Sy\cdot\xi_T)
 \qquad(W=1).
\end{aligned}
\]
Write \(c\) for the vector in parentheses divided by 243. Using the polynomial representatives **before** reduction, set \(r=(g-c\cdot f)/(U-1)\). This is polynomial since \(g(1)=c\cdot f(1)\). A second application of [§5.8](../../docs/05-computation.md#evaluation-at-a-marked-point) yields
\[
 \frac{B_G-B_*^0}{H}=-9\cdot\lambda(\rho^{-1}\cdot r).
\]
After multiplication by the norm of \(\rho\), the right side uses only its adjugate. There is no division by \(H\), by a root derivative or by \(\rho(1)\). The identity after clearing the norm therefore includes collisions at the marked point.

**The polynomial computation.** Homogenize the first six \(u_i\) of §2 to degree four and write \(u_6'\) for the degree-seven homogenization of \(u_6\) divided by \(H\). The division is exact. Put \(u=(u_0,u_1,u_2),v=(u_3,u_4,u_5), f_0=(F_S,F_Q,F_T)\). The Poisson and normal terms in \(2p\) have numerator
\[
 J=(F_xv-F_yu,\ 0,\ -WxH_{\!A}+F_yu_6'-f_0v,\ -WyH_{\!A}-F_xu_6'+f_0u)
\]
over \(H\), with dot products understood. The \(x\)-entry follows from contraction with \(dF\). With \(c_0=729/16\) one has
\[
 J-c_0(B_1+B_2+B_{00}^0+B_*^0)=H K\pmod F,
\]
where the entire remaining polynomial vector is
\[
\begin{aligned}
 K_S&=ST(21548 W-36750 S)/1257375,\\
 K_Q&=-ST(147 W+1750 Q)/59875,\\
 K_T&=ST(42 W-14 T)/479,\qquad K_W=0,\\
 K_x&=TW(y-T+2W)/3-Tx(36750 S+10774W)/1257375,\\
 K_y&=SW(2Q-S)/3-Sy(42T+63W)/1437.
\end{aligned}
\]
To verify the congruence over \(\mathbb Q\), divide each entry on the left by \(F-H\) in \(x\), then divide the remainder by \(H\) in \(Q\). The second remainder vanishes. Writing the quotients as \(q,u'\), one obtains \(q(F-H)+u'H=qF+(u'-q)H\), with \(u'-q\) equal to the corresponding entry of \(K\). In particular
\[
 2p=K-c_0\left(\frac{B_G-B_*^0}{H}+\frac{B_{00}-B_{00}^0}{H}+\frac{B_{\infty\infty}}H\right).
\]
The separate fractions are used only for vertical valuations. For horizontal poles we keep the original sheet formula.

### Comparing the two fields

Set \(W=1\), suppress the zero \(W\)-component, and write \(X'=S-2Q,\ Y'=T-2\). For any moving quadric \(q\) use the normalization
\[
 \mathcal V_q=\sum_{f(U)=0}\frac{L(z_q^e)}{(U-1)\cdot f'(U)},\qquad
 m_{\rm con}=(UX'-(U-1)R)\cdot(VY'-(V-1)N),
\]
where \(z_q^e\) is the directional-resultant field of \(e\). Thus \(-c_0 B_G/H=54c_0\mathcal V_{\widehat m}\). With \(\delta=Sx\cdot\partial_y-Ty\cdot\partial_x\) and \(\mathcal E=x\cdot\partial_x+y\cdot\partial_y\), the three-conic formula for twice the field, in this normalization, is
\[
 K' -\frac{STX'Y'}{H}\cdot\mathcal E
 +\frac{\delta}{3(1-k)}+648c_0\cdot\mathcal V_{m_{\rm con}},
 \qquad K'=\tfrac13\bigl(T\cdot(y-Y')\cdot\partial_x-SX'\cdot\partial_y\bigr).
\]
Indeed replacing \(e\) by \(e/729\) contributes \(729\) both to the field and to the reciprocal root derivative, and replacing \(F_5\) by \(F_5/3\) divides \(L\) by three. The coefficient is therefore \(729^2/18=648c_0\).

The key point is that the two quadrics differ, after scaling, by a polar of the cubic. Put
\[
 \lambda_0=-14/479,\quad a_0'=21548/1257375,\quad b_0'=-147/59875,
 \quad v=(a_0',b_0',-3\lambda_0,-\lambda_0),\quad
 \eta=(a_0'-3b_0')/20.
\]
Substitution of the four weights gives a polynomial identity before imposing any incidence conditions,
\[
 \widehat m-12m_{\rm con}
 =-\tfrac2{81}\partial_v e-\frac{\eta}{c_0}\cdot(U-1)\cdot\partial_o e,
 \qquad o=(3,1,0,0).
\]
Write \(L_*=L|_{U=V=1}\). Apply the [polar calculation of §3B.11](../../docs/03b-weighted-threefolds.md#the-three-singular-conics-of-a-pencil) with \(t=U-1\). We have \(f(1)=243H\), \([t^3]f=k\cdot(A_c+kB_c)\) and \([t^2]L=k\cdot L_{11}\). Thus
\[
 54c_0\cdot(\mathcal V_{\widehat m}-12\mathcal V_{m_{\rm con}})
 =\frac{L_*(v)}{4H}-54\eta\cdot\frac{L_{11}(o)}{A_c+kB_c}.
\]
The last term cancels \(-c_0 B_{\infty\infty}/H\) since \(\eta=30809/25147500\). Also \(M_Y(0,0)=-12RN\) gives \(-c_0\cdot(B_{00}-B_{00}^0)/H=\delta/(3(1-k))\).

For the marked term use \(v'=(a_0'+\lambda_0 S,b_0'+\lambda_0 Q,\lambda_0\cdot(T-3))\), the affine representative of \(v\). Then \(dH(v')=\partial_v H+3\lambda_0 H\). The displayed formula for \(L_*\) and the polar identity at \(U=V=1\) give, respectively,
\[
 \frac{L_*(v)}{4H}=-(K-K')-\frac{ST\cdot\partial_v H}{2H}\cdot\mathcal E,\qquad
 m_0+\tfrac43 X'Y'=\tfrac23\partial_v H.
\]
Thus \(L_*(v)/(4H)\) changes \(K+c_0 B_*^0/H\) into \(K'-STX'Y'\cdot\mathcal E/H\). This proves equality on the conic. In particular the sheetwise clearing applies to the three-conic field.

### Extension over the base

**Vertical valuations of the slope sum.** Work generically over a base prime. The slope \(k=-D_X/D_Y\) is transcendental on each generic fiber component by §6. The leading coefficient of \(f\) and the slope factors removed in §6 are therefore units. At \(W=0\) change direction frames to remove \(W^{18}\) from the norm. Away from \(UV=0\), clearing the norm by the adjugate suffices. Indeed up to a unit it is \(P\) after the base factors of §6 are removed. At \(H=0\) use the divided difference above. At all other primes \(H\) is a unit and the evaluation formula for \(B_G\) suffices.

At \(S,\chi,T,\psi\) one must first remove the known factors from the contribution of a small root. Such a root is simple. For instance at \(D=0\) the coefficient of \(U\) in \(f\) is \(B_c\cdot(1-k)^2+C\cdot(1-k)+E\), a unit. Similarly for \(E=0\). Thus over the completed local ring the cubic algebra splits as the product of this branch and the remaining quadratic algebra. The latter still admits adjugate clearing, even at a collision.

* At \(S=0\), \(U\) has order one in \(S\). In \(h\) the linear pivot in \(dS\) has order \(-1\) and the eliminated \(dS\) is \(O(S)\). The restricted quadratic and cubic have bounded coefficients because the singular term is \(-25S\chi^2/U\). At \(\chi=0\), \(U\) has order two in \(\chi\), the pivot in \(d\chi\) has order \(-1\) and \(d\chi=O(\chi)\). Again both restricted terms are bounded. The analogous statements hold at \(T=0,\psi=0\).
* In all four cases keep the resultant of the restricted quadratic and cubic in the denominator. In fact \(\mathscr R(e)=(UV)^{11}\mathscr R(h)\). Removing \(U^2V^5\) and counting the sixth power of the pivot gives orders at least \(3,12,0,6\) at \(S,\chi,T,\psi\), respectively. These are exactly the powers removed in §6. The residual denominator on the small branch times the norm on the remaining algebra therefore divides \(P\) locally. For the following bounds on a logarithmic variation we have already multiplied by that residual denominator.
* At \(\chi=0\), the quadric \(\widehat m\) restricts to \(O(\chi)\) along \(Z+d\) on the tangent plane, by the factors in the four weights. So does \(L\), since \(l=O(\chi)\) and \(dR=O(\chi)\). Their product gives the two orders needed to cancel \(1/U\). More explicitly the perturbation of the pivot divided by the pivot is \(O(\chi^2)\), the change of \(d\chi\) is \(O(\chi^3)\), and differentiating the restricted singular term costs at most one order. The same calculation with \(V\) applies at \(\psi=0\).
* At \(S=a^2=0\) one has \(x=O(a^{-1})\). On the small root \(U=O(a^2)\), \(l=O(1)\), \(c=O(a^3)\), and \(dS=O(a^2)\). Thus \(L_S=O(a^5)\), while \(L_Q,L_T,L_y=O(a^3)\), using \(b_c=O(a^2)\) and \(f=O(1)\) on the tangent plane. The quadric \(\widehat m\) is bounded. The same orders are retained by the logarithmic variation. Indeed a coefficient involving \(dS\) can cost two powers of \(a\), which the inverse pivot restores. The variation of the solved \(dS\) gains two powers before differentiation of the restricted terms costs them again. Even after \(1/U\) the respective orders suffice. At the other roots \(L_S=O(a^2)\) and \(L_Q,L_T,L_y=O(a)\) without restricting directions. In \(L_y\) the only potentially constant terms from \(3x^2dS\) and \(-T l n\,dS\) cancel because \(l-Ux\) is bounded. Exchange blocks at \(T=b^2=0\), using the \(x\)-entry there.

The same bounds hold for \(B_*^0,B_{\infty\infty}/H,(B_{00}-B_{00}^0)/H\) from their formulas, and for \(K\) termwise. Thus \(WPV_a,WPV_b,WPV_Q,WPV_s\) are regular at \(a=0\). For \(WPV_r\) use the normal equation \(V(F)=A\) in symmetric coordinates and the unit \(6r\). The other axis is symmetric. This handles every vertical prime, since over any base point the fiber has dimension one. For horizontal primes use the sheetwise clearing above. The missing component at a zero of \(x\) has the displayed polynomial contraction, so division by \(F_x\) creates no extra pole. The ring \(\mathcal R\) is normal by the equation \(uv=-H/3\) after a linear change of \(r,s\), with singular locus contained in \(u=v=H=0\). Hence the first condition follows.

**The Euler value.** At \(W=0\), \(K=-(14/479)ST z\). In a regular direction frame \(L=-cz\,dW\) there. All the residue operations are linear, and \(B_*^0\) and \(B_{00}\) vanish there. Thus \(p=\mu z\bmod W\) generically. Substitution in \(V\) gives the second condition with \(\lambda=P\mu/(2ab)\). The ring \(\mathcal R/(W)\) is normal by the same \(uv\) argument. The coordinate ratios defining \(\lambda\) extend because the coordinates have no common zero away from the vertex. We will eliminate this radial value after returning to the ordered coordinates.

### Returning to the sextic

Write \(v\) for the ordered velocity lifting \(V\). On either block of ordered coordinates \(Z_0,Z_1,Z_2\) the three moments
\[
 \sum_{j=0}^2 Z_j^k\cdot WP\cdot v_j,\qquad k=0,1,2,
\]
are the derivatives of the first three power sums divided by \(k+1\), scaled by \(WP\). Newton's identities express them in the polynomial symmetric velocities. Their degrees are \(345+k\), and modulo \(W\) they are the moments of a common radial vector.

Inverting the two moment matrices gives \(v=M/(WP\cdot\Delta_X\cdot\Delta_Y)\). Apply [ramification cancellation in §2.1](../../docs/02-explicit-constructions.md#cancelling-a-ramification-factor). The ordinary identity holds for this lift since on the cone it agrees with the Piola field. Each difference of two roots in a block remains prime there. Indeed the sextic is smooth projectively, and symmetry makes the normal derivative zero along the mirror, so the projective mirror section is smooth and hence irreducible by dimension. The six differences are pairwise nonassociate. Thus both Vandermondes cancel, leaving a homogeneous polynomial representative \(L=WP\cdot v\) of degree 345 on the cone.

The radial condition survives the same cancellation. Applying the adjugates modulo \(W\) shows that \(\Delta_X\cdot\Delta_Y\) annihilates every radial minor of \(L\) there. Each difference is prime on the cone and divides neither \(W\) nor another difference, so the product is a nonzerodivisor modulo \(W\).

### Lifting the Euler coefficient by elimination

It remains to remove \(W\) from the denominator of the ordered field. We have just proved
\[
 X_0 L_i-X_i L_0\in(F,W)\qquad(0\le i<6),
\]
where the six coordinates are numbered consecutively. In the quotient by \((W,F)\), the pair \(X_0,X_1\) is a regular sequence. Indeed after setting \(X_0=0\), or both \(X_0=X_1=0\), the specialized sextic is monic in \(X_2\), and \(W\) is independent of \(X_2\). Thus those two equations remain coprime, and specializing a relation and subtracting a multiple of the elementary syzygy proves cancellation of the coordinate. Reducing the first minor modulo \(X_0\) gives \(L_0=B X_0\) in the quotient. Cancelling \(X_0\) then gives \(L_i=B X_i\) for all entries. Taking the degree-345 parts of the six relations supplies a single degree-344 coefficient \(B\) and the required degree-343 vector \(M\). Then \(M/P\) differs on the cone from the normalized field by a degree-zero multiple of Euler. This preserves the ordinary identity, as does changing a lift by \(F\cdot u\).

## Module map and attribution

- [`PhysicalField.lean`](PhysicalField.lean), [`K5Field.lean`](K5Field.lean), [`SymmetricPiola.lean`](SymmetricPiola.lean): quotient field \(K_5\), radial normal-chart identity, and \(6 \times 6\) ambient Piola lift.
- [`VerticalData.lean`](VerticalData.lean), [`VerticalIdentity.lean`](VerticalIdentity.lean): \(7\)-term Poisson field \(w_V\) and its divergence identity with remainder \(P_{\mathrm{horiz}}\).
- [`SheetCalculus.lean`](SheetCalculus.lean), [`CoverAlgebra.lean`](CoverAlgebra.lean), [`CoverResidue.lean`](CoverResidue.lean): moving-line incidence calculus on \(H_{\mathrm{cub}} = 0\), quadratic elimination cover \(A_C\), splitting field \(\mathrm{CoverL}\), and the \(34\)-sheet residue sum.
- [`LocalResidueData.lean`](LocalResidueData.lean), [`Q5WeightsData.lean`](Q5WeightsData.lean), [`LocalResidueU0.lean`](LocalResidueU0.lean), [`LocalResidueInfAlg.lean`](LocalResidueInfAlg.lean), [`LocalResidueInf.lean`](LocalResidueInf.lean), [`LocalResidueQ5Alg.lean`](LocalResidueQ5Alg.lean), [`LocalResidueQ5Poly.lean`](LocalResidueQ5Poly.lean), [`LocalResidueQ5Bridge.lean`](LocalResidueQ5Bridge.lean), [`LocalResidueQ5Trace.lean`](LocalResidueQ5Trace.lean), [`LocalResidueQ5CheckA.lean`](LocalResidueQ5CheckA.lean), [`LocalResidueQ5CheckB.lean`](LocalResidueQ5CheckB.lean), [`LocalResidueQ5.lean`](LocalResidueQ5.lean): local residue evaluations at \(U = 0\), \(U = \infty\), and \(Q_5 = 0\), plus global residue cancellation.
- [`Certificate.lean`](Certificate.lean), [`Solution.lean`](Solution.lean): global residue assembly, normalized-trace descent, and final theorem `Submission.certificate`.

The degree-342 construction uses the following additional modules.

- [`Slope.lean`](Slope.lean) and [`Section.lean`](Section.lean) construct the section. [`Primitive.lean`](Primitive.lean), [`NormBound.lean`](NormBound.lean) and [`Grading.lean`](Grading.lean) give the frame division, the two double-root estimates and the reduction to a scalar of degree 318.
- [`SheetNorm.lean`](SheetNorm.lean) treats both pivots. [`Exceptional.lean`](Exceptional.lean) excludes the exceptional slopes. [`Cancel.lean`](Cancel.lean) and [`Ray.lean`](Ray.lean) specialize the quotient at each sheet.
- [`SheetValue.lean`](SheetValue.lean), [`Conic.lean`](Conic.lean), [`Descent.lean`](Descent.lean) and [`Base.lean`](Base.lean) treat the sheet values, generic conic, trace and base denominator. [`Horizontal.lean`](Horizontal.lean) and [`Multiplier.lean`](Multiplier.lean) apply these calculations to the integral multiplier and the descended solution.
- [`Transfer.lean`](Transfer.lean) and [`Boundary.lean`](Boundary.lean) verify local determinants, mixed-corner identities, cubic interpolation and the polynomial boundary cancellation.
- [`SlopeTransfer.lean`](SlopeTransfer.lean) proves the cubic evaluation, adjugate and rank-one variation formulas. [`Pivot.lean`](Pivot.lean) connects the marked contraction to the sheet field and proves the cancellation given its Taylor data.
- [`Prescribed.lean`](Prescribed.lean), [`Radial.lean`](Radial.lean) and [`Projective.lean`](Projective.lean) give the projective restriction argument and the conditional verification for the specified section. [`Ordering.lean`](Ordering.lean) proves the passage from symmetric moments to these hypotheses, including cancellation of both Vandermondes.

The mathematical existence background and moving-lines residue construction are developed in [Chapter 3](../../docs/03-geometric-support.md), [Chapter 3B, §3B.11](../../docs/03b-weighted-threefolds.md#3b11-moving-lines-on-a-cubic-threefold-and-global-residue-cancellation), and [Chapter 5, §5.8](../../docs/05-computation.md#58-factored-kronecker-grid-verification-and-algebraic-residue-evaluation). The formal proof builds on the shared library packages [`QuadraticCovers`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/README.md) ([`PairAlgebra.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/PairAlgebra.lean), [`LaurentJets.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/LaurentJets.lean), [`RationalCoverResidues.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/RationalCoverResidues.lean)), [`PolynomialEncoding`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/README.md) ([`BivariateExpressions.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/BivariateExpressions.lean), [`KroneckerCheck.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/KroneckerCheck.lean), [`PolyOps.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/PolyOps.lean)), [`Piola.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/Piola.lean), [`FiniteTrace.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/FiniteTrace.lean), and [`Residues.lean`](../../formal/lean/HodgeComputer/Constructions/EllipticCompanions/Residues.lean). Symbolic discovery, residue elimination, and Lean formalization were carried out with AI assistance under contributor supervision.
