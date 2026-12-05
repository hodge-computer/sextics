# Quadric-contact-residual: attempt to solve the rank-two current equation

Prepared for contributor `fqlx` with OpenAI ChatGPT assistance.

This is a research note about **quadric-contact-residual**, accompanying the
existing cycle-q2 research branch. It establishes neither a cycle-q2 certificate
nor a complete quadric-contact-residual certificate. The construction builds on
the universal cubic-current and relative-current methods developed by
`benediamond`; the supplied context notes record the exact source attribution.

The [reproduction appendix](quadric-contact-residual-rank2-sources.md) contains
the complete original 69-file calculation packet as readable source blocks,
with an extractor and byte-level checks. File paths below refer to that
extracted packet. The original snapshot records the mathematical work before
this publication; its receipts and hashes are preserved exactly.

December 5, 2026.

## Outcome

No completed Hodge Computer certificate has been constructed in this attempt. The protected polynomial, source, and pole parameter remain unchanged.

The attempt produced an explicit two-step rational partial current, an exact smaller residual, proofs excluding every rational lambda-only primitive for both the original source and the correction to this particular partial current, and exact exclusions of several finite spaces of four-direction currents. It also converts the remaining rank-two system into one scalar twisted-divergence equation on a specified quadratic cover.

The partial current has a checked nonzero defect. Neither it, the finite-space inconsistency witnesses, nor the curve-theoretic obstruction is a certificate for the protected Hodge problem.

## 1. Exact protected target

Use coordinates \((x,c,a,y,d,b)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\), and retain

\[
\begin{aligned}
F={}&x^6+c^6+a^6+y^6+d^6+b^6\\
&+5(x^2+y^2)(x^2y^2+c^2d^2+cdab+a^2b^2)
+\frac57xycd(a^2+2b^2),\\
A={}&x^3y^3,\qquad q=1.
\end{aligned}
\]

The requested certificate consists of a nonzero homogeneous polynomial \(D\), six polynomials \(N_i\) of degree \(\deg D+1\), and an unrestricted polynomial \(Q\), satisfying

\[
\gcd_{\mathbb C}(D,F)=1,\qquad
AD^2-DN(F)+F\bigl(D\operatorname{div}N-N(D)\bigr)=F^2Q.
\]

No such tuple is supplied here. All new calculations concern an exact current formulation for this same target. The accompanying context notes explain how a completed current would lift to this polynomial identity.

### The cubic chart

Use

\[
x=\frac{s(1+v)}2,\quad y=\frac{s(1-v)}2,\quad
c=\frac{s(p+\lambda v)}2,\quad d=\frac{s(p-\lambda v)}2,\quad
a=sr,\quad b=st,\quad u=v^2.
\]

With physical coordinate order \((x,c,a,y,d,b)\) and chart order \((s,\lambda,p,r,t,v)\),

\[
\det d\phi=\frac{s^5v}{4},\qquad
F=\frac{s^6f}{32},\qquad A=\frac{s^6(1-u)^3}{64}.
\]

The exact differential-form normalization is

\[
\frac{A\Omega}{F^2}
=\frac{P}{f^2}\,d\lambda\wedge dp\wedge dr\wedge dt\wedge du,
\qquad P=2(1-u)^3.
\]

Put \(m=p^2-\lambda^2u\). A compact complete specification of the cubic is

\[
\begin{aligned}
f={}&6u^3+10u^2+10u+6
+p^6+15p^4\lambda^2u+15p^2\lambda^4u^2+\lambda^6u^3
+32(r^6+t^6)\\
&+5(1+u)(m^2+4mrt+16r^2t^2)
+\frac{10}{7}(1-u)m(r^2+2t^2).
\end{aligned}
\]

Write \(f=\ell u^3+Bu^2+Cu+D_0\). In particular,

\[
\ell=\lambda^6+5\lambda^4+6.
\]

All four coefficients are expanded in context/QCR_CUBIC_TRANSFER.md and search/target_cubic.json. The physical substitution, orientation, coefficient formulas, and source normalization were replayed exactly.

## 2. The current equation actually attempted

Work in the cubic field over \(K=\mathbb C(\lambda,p,r,t)\), and let

\[
E_j=\partial_j-\frac{f_j}{f_u}\partial_u,
\qquad j\in\{\lambda,p,r,t\}.
\]

The goal is to find rational currents satisfying

\[
\boxed{\sum_j E_j(\phi_j)=S,\qquad
S=\frac{f_uP_u-f_{uu}P}{f_u^3}.}
\]

The source has trace zero. A current can be projected to trace zero without losing a solution, so two coefficients per current suffice.

Define

\[
z=u+\frac{B}{3\ell},\qquad
h=\frac C\ell-\frac{B^2}{3\ell^2},\qquad
k=\frac{D_0}{\ell}-\frac{BC}{3\ell^2}+\frac{2B^3}{27\ell^3},
\]

\[
\mu=1+\frac{B}{3\ell},\qquad
\Delta=4h^3+27k^2,\qquad z^3+hz+k=0.
\]

A trace-zero basis is

\[
e_1=z,\qquad e_2=z^2+\frac{2h}{3}.
\]

For coefficient columns \(\mathbf c_j\), the equation is

\[
\sum_j\left(\partial_j\mathbf c_j+
\bigl((\partial_jh)M_h+(\partial_jk)M_k\bigr)\mathbf c_j\right)
=\mathbf s,
\]

where

\[
M_h=\frac1\Delta
\begin{pmatrix}2h^2&-6hk\\9k&4h^2\end{pmatrix},\qquad
M_k=\frac1\Delta
\begin{pmatrix}9k&4h^2\\-6h&18k\end{pmatrix}.
\]

With \(a_0=2\mu^3-2\mu h-k\) and \(b_0=-6\mu^2\),

\[
s_1=\frac{6(2a_0h^3-27a_0k^2-9b_0h^2k)}{\ell^2\Delta^2},\qquad
s_2=\frac{3(54a_0hk+8b_0h^3-27b_0k^2)}{\ell^2\Delta^2}.
\]

The previous exact derivation and the independent quotient-field audit both support these formulas. All four directions remain available in the unrestricted problem.

## 3. An explicit partial current and the exact residual

At fixed \(\lambda\), define

\[
W=\nabla_{p,r,t}B\times\nabla_{p,r,t}C,\qquad
J=W(D_0).
\]

The exact polynomial identities are

\[
\operatorname{div}W=0,\quad W(B)=W(C)=W(\ell)=0.
\]

The nonzero coefficient Jacobian factors as

\[
J=\frac{3200}{49}\lambda^2p\,J_{\mathrm{red}},
\]

where the accompanying JSON records the full 38-term integer polynomial \(J_{\mathrm{red}}\). Its total degree is ten. Define

\[
v_\lambda=0,\qquad (v_p,v_r,v_t)=W/J.
\]

Then \(v(D_0)=1\), while \(v(\ell)=v(B)=v(C)=0\). The induced derivative on the cubic field is the coefficient-normal derivative \(\nabla_{D_0}\).

The base divergence is essential:

\[
a:=\operatorname{div}v=-\frac{J_1}{J^2},\qquad J_1=W(J).
\]

It is not zero. Omitting it would give a false certificate.

### Two exact primitives

The trace-free section

\[
\Theta_0=\frac P{f_u}-\frac{2\mu}{\ell}
\]

satisfies

\[
\nabla_{D_0}\Theta_0=-S.
\]

There is also a polynomial section

\[
T_0=\tau_1e_1+\tau_2e_2,\qquad
\tau_1=2\mu^3-2\mu h+\frac k2,\quad
\tau_2=\frac h2-3\mu^2.
\]

It is the trace-free part of \(-\tfrac12(1-u)^4\) in the cubic field, and

\[
\boxed{\nabla_{D_0}T_0=-\Theta_0,\qquad
\nabla_{D_0}^2T_0=S.}
\]

Both identities were checked symbolically, including a separate reconstruction using inversion of \(f_u\) in the original cubic quotient.

Consequently the explicit current

\[
\boxed{\phi_j^{\mathrm{partial}}=v_j(-\Theta_0-aT_0)}
\]

has covariant divergence

\[
\boxed{\sum_jE_j(\phi_j^{\mathrm{partial}})=S-bT_0,}
\]

where

\[
J_2=W(J_1),\qquad
\boxed{b=v(a)+a^2=\frac{3J_1^2-JJ_2}{J^4}.}
\]

The full task is therefore equivalent to finding a correction

\[
\boxed{\sum_jE_j(\psi_j)=bT_0.}
\]

The displayed residual has no cubic-discriminant factor \(\Delta\) in its denominator. Its poles instead come from the coefficient-map Jacobian \(J\) and the powers of \(\ell\) in the depressed coordinates. This is a genuine simplification of the source, but it does not establish rational exactness.

### The residual is provably nonzero

At \((\lambda,p,r,t)=(1,1,1,1)\),

\[
a=-\frac{213311}{102966},\qquad
b=\frac{2183231288765}{169631954496}\ne0,
\]

and

\[
(\tau_1,\tau_2)=
\left(-\frac{175199}{24696},\frac{37}{1176}\right).
\]

There is also a direct point of the cubic modulo 103:

\[
(\lambda,p,r,t,u)=(1,1,1,1,12),\qquad
f=0,\quad f_u=37,\quad J=48,
\]

\[
b=93,\quad T_0=101,\qquad
\boxed{bT_0=20\pmod{103}.}
\]

The relevant denominators are units there. Thus the displayed partial current fails the required equation on the hypersurface. Allowing an unrestricted quotient \(Q\) does not remove that defect.

Full derivation and checks: coefficient/COEFFICIENT_PARTIAL_CURRENT.md and its receipt.

## 4. A complete obstruction to the original lambda-only route

There is no rational \(H\) in the generic cubic-chart function field such that

\[
\boxed{E_\lambda H=S.}
\]

This result allows arbitrary numerator degree and arbitrary rational poles. It is stronger than the finite polynomial searches below.

It applies to the original source \(S\). It does not, by itself, exclude a lambda-only correction to the partial current already using \(p,r,t\). That separate possibility was subsequently tested and excluded by the complete pole-envelope argument in section 4.1.

### The geometry makes the primitive space finite

Treat \(p,r,t\) as independent parameters and set \(\nu=\lambda^2u\). Then \(f=G(\nu,u)\), where \(G\) is a plane cubic. Its generic smooth projective model is elliptic.

The relation \(\lambda^2=\nu/u\) gives a connected double cover with six simple branch points: three zeros of \(\nu/u\) and three poles. Riemann–Hurwitz gives genus four for the normalized curve \(C\) of \(f(\lambda,u)=0\).

The map \(\lambda:C\to\mathbb P^1\) has twelve simple finite ramification points, with reduced divisor \(R_{\mathrm{ram}}\). The differential \(S\,d\lambda\) has at most double poles there and is regular elsewhere.

Both types of infinity have been checked explicitly:

- At the three points above \(\lambda=\infty\), \(u=O(\lambda^{-2})\), \(f_u\) has pole order two, and \(S=O(\lambda^{-2})\). Hence \(S\,d\lambda\) is regular.
- At each of the six points with \(u=\infty\), lying above a simple zero of \(\ell\), the limit is \(S\to2/B^2\), also regular.

Therefore a rational primitive has at most simple poles on \(R_{\mathrm{ram}}\), and no others. It belongs to \(L(R_{\mathrm{ram}})\). Since the genus is four and the divisor degree is twelve,

\[
\dim L(R_{\mathrm{ram}})=12-4+1=9.
\]

A complete basis is

\[
\frac{
1,\lambda,\lambda^2,u,\lambda u,\lambda^2u,\lambda^3u,\lambda^4u,\ell u^2
}{f_u}.
\]

The source differential is odd under \(\lambda\mapsto-\lambda\). Taking the odd part of any primitive therefore reduces the entire problem to

\[
H=\frac{\lambda(\alpha+\beta u+\gamma\lambda^2u)}{f_u},
\qquad \alpha,\beta,\gamma\in\mathbb C(p,r,t).
\]

This three-parameter form follows from the complete pole analysis, rather than an imposed degree cutoff.

### Four exact coefficient rows are inconsistent

For \(H=N/f_u\), multiply \(E_\lambda H=S\) by \(f_u^3\), reduce modulo \(f\), and clear the remainder denominator using \(\ell^3\).

At \(p=r=t=1\), the coefficient rows of \(1,u,\lambda^2,\lambda^2u\), reduced modulo 109, give the augmented matrix

\[
\begin{pmatrix}
87&5&0&25\\
19&62&0&108\\
44&76&15&13\\
10&47&77&38
\end{pmatrix}.
\]

Its determinant is

\[
\boxed{89\pmod{109}\ne0.}
\]

Thus the three unknowns cannot satisfy the equations. This is a specialization of a rational coefficient minor, proving that the generic augmented minor is nonzero. Possible poles of hypothetical \(\alpha,\beta,\gamma\) at this specialization do not evade the generic rank argument.

The smoothness, branch separation, squarefree discriminant, coefficient operator, exact ranks, and rational determinant were checked. The geometric proof received a separate review. The Riemann–Roch and Riemann–Hurwitz argument is explained in the notes; it has not been formalized in Lean.

A normalized field trace also excludes a primitive on any finite algebraic cover: a primitive there would descend to one in the original field.

Full proof: lambda_only/LAMBDA_ONLY_OBSTRUCTION.md. Independent review: geometry/LAMBDA_ONLY_REVIEW.md.

## 4.1. The partial current cannot be finished by a lambda-only correction

The separate completion equation

\[
\boxed{E_\lambda H=bT_0}
\]

also has no rational solution in the generic cubic-chart function field. Consequently the displayed partial current cannot be completed by modifying its lambda component alone.

This is not a consequence of the preceding obstruction: the source here is \(bT_0\), and the starting partial current already uses three other directions. A new pole argument and a new exact linear calculation are needed.

### A complete envelope for every possible correction

As a polynomial in lambda over \(\mathbb C(p,r,t)\), \(J_{\mathrm{red}}\) has degree four. Generically it is squarefree, coprime to \(\ell\), and disjoint from the cubic discriminant. At the verified specialization \(p=r=t=1\),

\[
J_{\mathrm{red}}=462\lambda^4+1233\lambda^2-123.
\]

All required squarefreeness and coprimality conditions hold there, hence on a nonempty open parameter set.

The only possible finite poles of \(\rho=bT_0\) lie above \(\ell J_{\mathrm{red}}=0\), with order at most four:

- The factors \(\lambda^2\) in \(J\) do not create poles of \(b\) at zero. All components of \(W\) are divisible by \(\lambda^2\), so \(J_1\) is divisible by \(\lambda^4\) and \(J_2\) by \(\lambda^6\). These cancel the \(\lambda^8\) in \(J^4\).
- At a root of \(J_{\mathrm{red}}\), the denominator of \(b\) has order at most four, and \(T_0\) is regular.
- At a root of \(\ell\), one root \(u\) has a simple pole and the other two remain finite. Since \(T_0\) is the trace-free part of a degree-four polynomial in \(u\), it has pole order at most four on all three sheets. This includes the trace contribution on the finite sheets.
- There are no poles at the remaining finite ramification points: the expression for \(T_0\) has no \(f_u\) denominator.

At lambda infinity, \(b=O(1)\) and \(T_0=O(\lambda^{-2})\), so \(\rho\,d\lambda\) is regular. No stronger decay of \(b\) is assumed.

Therefore a rational primitive \(H\) has poles of order at most three above \(\ell J_{\mathrm{red}}=0\), and is regular elsewhere, including infinity.

Write

\[
H=\frac{N_0(\lambda)+N_1(\lambda)u+N_2(\lambda)u^2}
{\ell^3J_{\mathrm{red}}^3}.
\]

This representation covers every such primitive. Away from \(\ell=0\), the smooth monic cubic order is normal, so bounded functions introduce no additional discriminant denominator. Near an \(\ell\) root, multiply \(H\) by \(\ell^3\). Its values on the three unramified branches are bounded. Interpolating in \(1,u,u^2\), with one \(u\)-root tending to infinity and two distinct finite roots, gives bounded coefficients as well.

The denominator has lambda degree thirty. At infinity the three values of \(\lambda^2u\) tend to distinct finite roots. A nonzero polynomial of degree at most two cannot vanish at all three. Thus regularity forces

\[
\deg_\lambda N_j\le30+2j,\qquad j=0,1,2.
\]

The source is even in lambda, so its differential is odd. Taking the odd part of a primitive loses no solution. The complete possible odd primitive space is therefore contained in the forty-eight-parameter envelope

\[
\boxed{
H=\frac{\sum_{j=0}^2\sum_{\substack{1\le m\le30+2j\\m\ {\rm odd}}}
c_{jm}\lambda^m u^j}{\ell^3J_{\mathrm{red}}^3},
\qquad c_{jm}\in\mathbb C(p,r,t).
}
\]

The full cubic basis is retained, including its trace component. The envelope may include functions whose extra poles cancel only after imposing equations; that does not weaken its completeness as a space containing every possible primitive.

### A nonzero 49-by-49 augmented minor

The actual residual coefficient \(b\) was computed using the full four-variable derivatives before imposing \(p=r=t=1\).

At thirty-six regular integer lambda values, the three cubic coefficients give 108 scalar equations for the forty-eight unknowns. Exact arithmetic modulo 109 gives

\[
\operatorname{rank}A=48,\qquad
\operatorname{rank}[A\mid r]=49.
\]

The saved \(49\times49\) augmented minor has

\[
\boxed{\det=55\pmod{109}\ne0.}
\]

A separate determinant routine and an independent reviewer verified this minor. Direct quotient differentiation was also compared with the rank-two connection at every sample.

The minor specializes from a rational function of \(p,r,t\). Its nonzero specialization proves generic inconsistency, even allowing the unknown \(c_{jm}\) to have poles on that slice. Combining this exact rank witness with the complete envelope proves the claimed all-rational obstruction.

The conclusion still concerns a specific family of full currents: the displayed \(p,r,t\) partial current plus an arbitrary lambda component. It does not exclude changing the other components too. A successful correction must alter at least one of the \(p,r,t\) components.

The search and saved minor are in search/lambda_correction/LAMBDA_CORRECTION_SEARCH.md and lambda_correction_p109_receipt.json. The complete pole argument and its independent exact checks are in geometry/LAMBDA_CORRECTION_REVIEW.md. The normalized-trace argument also excludes such a correction after any finite algebraic extension.

## 5. Four-direction searches and exact finite-space exclusions

Several rational-current spaces were tested with all four base directions and both trace-zero components.

The three sign symmetries permit averaging to odd lambda parity for the lambda component, odd p parity for the p component, and odd combined r,t parity for the r and t components. The tested denominators and degree bounds are invariant under these signs. Therefore these symmetry reductions do not discard a solution in any stated polynomial space.

Here \(d_f=\operatorname{disc}_u(f)\). The normalization is

\[
\boxed{\Delta=-d_f/\ell^4.}
\]

In particular, \(\ell^4\Delta\) is the ordinary cubic discriminant up to sign.

| Denominator or structured space | Numerator restriction | Unknowns | Coefficient rank | Augmented rank |
| --- | --- | ---: | ---: | ---: |
| \(\ell^2\Delta\) | Total degree at most 7 | 480 | 480 | 481 |
| \(\ell^a\Delta,\ a=0,1,2,4,5,6\), separately | Total degree at most 9 | 980 each | 980 each | 981 each |
| \(\ell^2\Delta\) | Total degree at most 11 | 1,792 | 1,792 | 1,793 |
| \(d_f\) | Separated envelope below | 1,828 | 1,828 | 1,829 |
| \(d_fJ_{\mathrm{red}}\) | Total degree at most 9 | 980 | 980 | 981 |
| \(d_fJ_{\mathrm{red}}^2\) | Total degree at most 9 | 980 | 980 | 981 |
| Coefficient-coordinate primitive space | 72 constants, described below | 72 | 72 | 73 |

All ranks in this table are exact modulo 109.

The 1,828-variable space permits lambda degree at most 16. Its bounds in \((p,r,t)\) are 6 and 4 for the first and second lambda-current components, and 7 and 5 for the first and second components in each other direction. It includes total degrees above eleven.

These degree bounds refer to rational coefficient numerators in the rank-two chart. They are not degree bounds on the original homogeneous certificate.

### Why these are characteristic-zero exclusions

For \(N\) coefficient columns, each calculation gives rank \(N+1\) for the augmented matrix modulo 109. The entries are reductions of rational evaluations at explicit integer points where all denominators are units.

A nonzero augmented \((N+1)\)-minor modulo 109 is therefore a nonzero rational minor. The augmented matrix has rank greater than the number of coefficient columns over \(\mathbb Q\) and over \(\mathbb C\). No identity in that finite space can solve the equation.

A failed modular solve with deficient coefficient rank would not justify this conclusion. The full-rank condition was checked for every reported exclusion.

### The adaptive space includes the partial current exactly

Let \(q=(\ell,B,C,D_0)\), and let \(v^\alpha\) be the four fields dual to these coefficient coordinates. Write \(a_\alpha=\operatorname{div}v^\alpha\).

The adaptive search tested

\[
\mathbf c_j=\sum_\alpha v^\alpha_j
(A_\alpha T_0+B_\alpha\Theta_0),
\]

where each of the eight scalar functions \(A_\alpha,B_\alpha\) lies in the constant span of

\[
\{1,\lambda,p^2,rt,r^2+2t^2,
a_\ell,a_B,a_C,a_{D_0}\}.
\]

This uses the full inverse-Jacobian poles and contains the displayed partial current with \(A_{D_0}=-a_{D_0}\), \(B_{D_0}=-1\).

The exact matrix has rank 72 and augmented rank 73. A separate scalar elimination audit reproduced both ranks and supplied a saved \(73\times73\) minor with determinant 101 modulo 109. Thus combining the two known primitives in this specific natural space does not cancel the residual.

This excludes 72 constant coefficients, not arbitrary rational functions multiplying those sections.

The full space definitions, points, scripts, matrix hashes, receipts, and independent audit are in search/SEARCH_REPORT.md and search/structured/STRUCTURED_SEARCH.md.

## 6. One scalar equation remains on an explicit quadratic cover

The trace-zero rank-two connection can be diagonalized after adjoining

\[
w^2=\Delta/27,\qquad R_c=(w-k)/2.
\]

The exact basis transformation is

\[
T=
\begin{pmatrix}
1&h^2/(9R_c)\\
-h/3&R_c
\end{pmatrix},
\qquad \det T=w.
\]

It satisfies

\[
dT+
\operatorname{diag}\!\left(\tfrac13d\log R_c,-\tfrac13d\log R_c\right)T
=TM.
\]

The quadratic involution exchanges the two scalar characters, so one equation suffices. Applied to the residual found above, the unresolved task is to find four functions \(a_j\in K(w)\) with

\[
\boxed{
\sum_j\left(\partial_j a_j+
\frac13\frac{\partial_jR_c}{R_c}a_j\right)
=
b\left(\tau_1+\frac{h^2}{9R_c}\tau_2\right).
}
\]

If \(a_j=A_j+B_jw\), the corresponding correction over the original base is

\[
\boxed{\mathbf c_j=
\begin{pmatrix}
A_j-kB_j\\
2hB_j/3
\end{pmatrix}.}
\]

Adding this correction to the explicit partial current would complete the current equation and allow the physical certificate construction.

This is an equivalent remaining problem, not a solved scalar integration. The cover, source, twist, and descent are specified explicitly. The gauge and descent identities were checked exactly.

The quadratic cover is genuinely nontrivial: a specialization of the cubic discriminant is a nonzero squarefree degree-twelve polynomial. There is no square-discriminant shortcut over the original rational base.

Detailed algebra: geometry/CARDANO_SCALAR_CURRENT.md.

## 7. A limitation of integrating along coefficient fibers

At fixed \(\lambda,B,C\), the coefficient fiber has an exact conic model after introducing \(x=p^2,\ y=rt,\ z=r^2+2t^2\). Restoring the relevant square roots gives a degree-four quotient cover of this conic with eight simple branch points. Its generic genus is five.

The relative density

\[
\frac{dD_0}{J}
=
\frac{7\,dx}{1600\lambda^2p\,w_0(4y-\lambda^2)},
\qquad w_0=r^2-2t^2,
\]

is a nonzero holomorphic differential on that genus-five curve. It has no rational primitive.

This is an obstruction to treating the coefficient Jacobian density as an automatically integrable rational one-form. It does not prove that the weighted source \(S\,dD_0/J\) is nonexact, and does not obstruct the full multidirectional current. The distinction is essential.

The conic, branch configuration, and density identities are checked in the coefficient note and receipt.

## 8. Verification, reproducibility, and limits

The initial consolidated replay ran nine bounded jobs successfully:

1. The exact physical target, chart Jacobian, orientation, and source binding.
2. The trace-zero basis, connection, and source formulas.
3. The two coefficient primitives, partial current, and nonzero residual.
4. The Cardano gauge, scalarization, and descent.
5. The exact algebra supporting the complete lambda-only obstruction.
6. An independent evaluator using inversion in the original cubic quotient.
7. The structured 72-variable current search.
8. Independent scalar elimination and square-minor verification for that search.
9. The largest 1,828-variable discriminant-denominator search.

The initial replay took 18.13 seconds in total; its longest child process took 10.77 seconds wall time. Each child had limits of 44 CPU seconds, 4 GiB address space, and 50 seconds wall time.

The final lambda-correction attempt adds two bounded jobs: reconstruction of the 48-column correction system, and the independent pole-envelope open-condition and 49-by-49 determinant checks. Both passed in a further 1.22 seconds. The eleven jobs across both batches took 19.34 seconds in total. Their separate replay is recorded in REPLAY_ADDENDUM_RECEIPT.json.

The earlier finite searches are also retained with their receipts. One initial symbolic audit reached its 44-second CPU cap and yielded no result; the subsequent coefficient-local audit passed and is the one used here.

Run the portable packet's runner with Python, SymPy, and NumPy:

    python3 run_checks.py

The runner now includes all eleven jobs. It writes individual logs and REPLAY_RECEIPT.json; selecting individual jobs with its optional --only arguments writes REPLAY_ADDENDUM_RECEIPT.json. Re-running it changes elapsed-time receipts, so the initial hash manifests describe the delivered snapshot.

During the mathematical attempt, no full Lean build, full kernel replay, repository commit, push, or external post was performed. Symbolic algebra and exact finite-field calculations support the stated identities and ranks. The geometric arguments are written proofs with independent review, not kernel-checked Lean proofs.

## 9. Evidence map

| Result | Proof or script | Recorded evidence |
| --- | --- | --- |
| Target and cubic normalization | context/QCR_CUBIC_TRANSFER.md; context/verify_qcr_cubic_transfer.py | context/qcr_cubic_transfer_receipt.json |
| Rank-two connection | context/RANK_TWO_CUBIC_CONNECTION.md; context/verify_rank_two_trace_connection.py | context/rank_two_trace_connection_receipt.json |
| Explicit partial current | coefficient/COEFFICIENT_PARTIAL_CURRENT.md; coefficient/verify_coefficient_partial.py | coefficient/coefficient_partial_receipt.json |
| Original-source lambda-only obstruction | lambda_only/LAMBDA_ONLY_OBSTRUCTION.md; lambda_only/verify_lambda_obstruction.py | lambda_only/lambda_only_obstruction_receipt.json |
| Independent geometric review | geometry/LAMBDA_ONLY_REVIEW.md | Reviewed proof, not a Lean certificate |
| Complete obstruction to a lambda-only correction | geometry/LAMBDA_CORRECTION_REVIEW.md; search/lambda_correction/search_lambda_correction.py | lambda_correction_p109_receipt.json; geometry/lambda_correction_envelope_receipt.json |
| Finite polynomial spaces | search/search_discriminant_currents.py | Individual rank receipts and sample points |
| Structured primitive space | search/structured/search_structured.py; search/structured/audit_structured.py | structured_p109_receipt.json; structured_rank_witness.json |
| Scalarization and descent | geometry/CARDANO_SCALAR_CURRENT.md; geometry/verify_cardano_gauge.py | geometry/cardano_gauge_receipt.json |
| Consolidated replay and final addendum | run_checks.py | REPLAY_RECEIPT.json; REPLAY_ADDENDUM_RECEIPT.json; replay/ logs |

The context derivation records the pinned PR #295 source from which the universal cubic identity was transferred. The target-specific source and exact checks are included, so this packet does not depend on current PR state.

The complete Hodge certificate remains unresolved. A successful continuation must construct and verify a correction for \(bT_0\), or solve the equivalent scalar equation, and then clear legal homogeneous denominators in the protected identity.

