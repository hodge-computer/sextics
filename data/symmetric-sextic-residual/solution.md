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

Each locus has class \(342\) times the hyperplane class. Comparing degrees on the sextic gives a lower bound of \(684\) for any legal homogeneous clearing of this ambient field. Both vanishings survive [homogeneous extraction](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean), since adding a multiple of \(F\), multiplying by a polar, taking homogeneous components on a cone and raising to a power all preserve them. This bound is specific to the chosen lift. Over \(K\), allowing the ambient denominator to depend on \(x\) avoids the second copy. One can lift the displayed sheet sum itself, whose common denominator on this chart is the product of the 34 linear combinations of discriminants. The remaining factors over the base and at chart boundaries still need to be determined.

## Module map and attribution

- [`PhysicalField.lean`](PhysicalField.lean), [`K5Field.lean`](K5Field.lean), [`SymmetricPiola.lean`](SymmetricPiola.lean): quotient field \(K_5\), radial normal-chart identity, and \(6 \times 6\) ambient Piola lift.
- [`VerticalData.lean`](VerticalData.lean), [`VerticalIdentity.lean`](VerticalIdentity.lean): \(7\)-term Poisson field \(w_V\) and its divergence identity with remainder \(P_{\mathrm{horiz}}\).
- [`SheetCalculus.lean`](SheetCalculus.lean), [`CoverAlgebra.lean`](CoverAlgebra.lean), [`CoverResidue.lean`](CoverResidue.lean): moving-line incidence calculus on \(H_{\mathrm{cub}} = 0\), quadratic elimination cover \(A_C\), splitting field \(\mathrm{CoverL}\), and the \(34\)-sheet residue sum.
- [`LocalResidueData.lean`](LocalResidueData.lean), [`Q5WeightsData.lean`](Q5WeightsData.lean), [`LocalResidueU0.lean`](LocalResidueU0.lean), [`LocalResidueInfAlg.lean`](LocalResidueInfAlg.lean), [`LocalResidueInf.lean`](LocalResidueInf.lean), [`LocalResidueQ5Alg.lean`](LocalResidueQ5Alg.lean), [`LocalResidueQ5Poly.lean`](LocalResidueQ5Poly.lean), [`LocalResidueQ5Bridge.lean`](LocalResidueQ5Bridge.lean), [`LocalResidueQ5Trace.lean`](LocalResidueQ5Trace.lean), [`LocalResidueQ5CheckA.lean`](LocalResidueQ5CheckA.lean), [`LocalResidueQ5CheckB.lean`](LocalResidueQ5CheckB.lean), [`LocalResidueQ5.lean`](LocalResidueQ5.lean): local residue evaluations at \(U = 0\), \(U = \infty\), and \(Q_5 = 0\), plus global residue cancellation.
- [`Certificate.lean`](Certificate.lean), [`Solution.lean`](Solution.lean): global residue assembly, normalized-trace descent, and final theorem `Submission.certificate`.

The mathematical existence background and moving-lines residue construction are developed in [Chapter 3](../../docs/03-geometric-support.md), [Chapter 3B, §3B.11](../../docs/03b-weighted-threefolds.md#3b11-moving-lines-on-a-cubic-threefold-and-global-residue-cancellation), and [Chapter 5, §5.8](../../docs/05-computation.md#58-factored-kronecker-grid-verification-and-algebraic-residue-evaluation). The formal proof builds on the shared library packages [`QuadraticCovers`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/README.md) ([`PairAlgebra.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/PairAlgebra.lean), [`LaurentJets.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/LaurentJets.lean), [`RationalCoverResidues.lean`](../../formal/lean/HodgeComputer/Constructions/QuadraticCovers/RationalCoverResidues.lean)), [`PolynomialEncoding`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/README.md) ([`BivariateExpressions.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/BivariateExpressions.lean), [`KroneckerCheck.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/KroneckerCheck.lean), [`PolyOps.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/PolyOps.lean)), [`Piola.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/Piola.lean), [`FiniteTrace.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/FiniteTrace.lean), and [`Residues.lean`](../../formal/lean/HodgeComputer/Constructions/EllipticCompanions/Residues.lean). Symbolic discovery, residue elimination, and Lean formalization were carried out with AI assistance under contributor supervision.
