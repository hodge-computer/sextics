# Cycle-q2: third certificate research pass

**Result: no protected certificate was obtained.** This pass proves a new
unrestricted denominator bound, constructs additional exact global residue
data, identifies the original marked test with a specific global frame
class, and narrows several explicit current searches. It does not complete
`Submission.certificate`, eliminate the existing admission, or prove
nonexistence of the certificate.

Requested research window: **December 5, 2026, 6:43–8:43 p.m. Eastern**
(`2026-12-05 23:43:20` to `2026-12-06 01:43:20 UTC`). The work continues
the two previously published packets. The accompanying archive contains
the mathematical notes, exact witnesses, generators, replay scripts,
source provenance, and eight uncompiled Lean comparison candidates.

Repository download: [third-pass research packet](../research/cycle-q2-third-pass-2026-12-05.zip).

## 1. Main findings and their verification levels

| Finding | Result | Verification and limit |
|---|---|---|
| Legal denominator degree | **Every certificate has `degree(D) >= 7`.** | This packet proves the degree-five exclusion. The previously published degree-six calculation handles arbitrary mixed characters and shifts by the defining sextic. [Discussion #61](https://github.com/hodge-computer/sextics/discussions/61#discussioncomment-19866071) |
| Degree-six character families | All nonzero combinations in **19 specified families** are excluded. | Exact particular currents, 23 integer Jacobian functionals and 19 nonzero minors. Mixing different families is not excluded. |
| Complex polar | The algebraic polar passes both Jacobian tests. Its divisor cannot support the protected residue at any multiplicity. | The smoothness calculation and Gysin argument below also exclude products of its four conjugates. |
| Coordinate-supported denominators | All degrees excluded for the stated coordinate-boundary support condition. | A mathematical supported-cohomology argument, backed by the exact non-Jacobian source witness and an explicit smoothness proof. |
| Global residue frame | All **66** native classes have explicit global Čech representatives; they span the generic invariant proper de Rham group. | Universal symbolic identities, concrete coefficient data, and a mathematical weighted-residue argument. Not elaborated in Lean. |
| Original marked test | The actual full test equals **`-sigma(inl 0)`**. | An explicit Čech gauge with both vertex and ordered-edge signs checked. This supplies the actual invariant family test mathematically. |
| Fixed coherent Gysin map | Its marked comparison with the nested residue extension is constructed up to a universal sign. | A mathematical supported-module and adjunction argument, independently reviewed. It does not identify the full global de Rham graph cup. |
| Compact-current equation | A complete scalar presentation of all six rational compact components is available. | Exact source binding and universal operator identities. Completeness is inside the compact rank-two module. |
| Moving sections | The entire family **`q=cU`, `c != 0`**, fails its specified scalar construction. | A characteristic-zero relative-residue obstruction with a nonzero resultant; not a general obstruction to all moving sections. |
| New source-adapted section | `q=K/14` remains an explicit open rational equation. | Two bounded correction spaces and short Euler-weight decompositions were excluded. Arbitrary rational solutions remain open. |
| Formal integration | Eight specific Lean comparison candidates were written and source-reviewed. | No Lean executable was available; none is represented as compiled or kernel-replayed. |

The strongest completed statement about the original polynomial target is
the degree bound. The strongest geometric identification added in this
pass is the full marked-test gauge. The actual supported-graph-to-global-
trace comparison remains unfinished.

## 2. The protected equation was retained literally

In the original coordinate order
`z=(X0,X1,X2,Y0,Y1,Y2)`, the polynomials are

\[
F=\sum_{i=0}^{2}(X_i^6+Y_i^6)
+\frac12\left(X_0^3X_1Y_0Y_1+
X_1^3X_2Y_1Y_2+X_2^3X_0Y_2Y_0\right),
\]

\[
A=X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2.
\]

The certificate still requires a nonzero homogeneous `D`, coprime to
`F`, homogeneous `N_i` of degree `degree(D)+7`, and a polynomial `Q`
satisfying

\[
AD^2-2D\sum_iN_iF_i+
F\left(D\sum_i\partial_iN_i-\sum_iN_i\partial_iD\right)
=F^3Q.\qquad (1)
\]

The remainder was not set to zero. The coefficient field was not
restricted to real coefficients. On the elliptic-chart route, coefficient
motion, the original physical character, the coordinate density,
moving-section terms, and the finite-cover information were retained.
Every lambda derivative needed by the supplied source reduction was
taken before specializing lambda to one.

No tuple `(D,N,Q)` satisfying (1) was found. An obstruction to one
subspace of possible currents is never used as a replacement for that
tuple or for a proof about all rational primitives.

## 3. Why every legal denominator has degree at least six

This is a uniform result, rather than a scan through selected low-degree
polynomials. Its proof has three pieces that can be checked separately.

### 3.1 An exact normalization of the full equation

Set `G=2F`, `J=(G_0,...,G_5)`, and

\[
T(N)=\sum_iN_iG_i,
\qquad L_D(N)=D\operatorname{div}N-N(D).
\]

Equation (1) becomes

\[
2D(AD-T(N))+G L_D(N)=G^3R,\qquad Q=4R.
\]

Coprimality permits cancellation modulo `G`, giving
`AD-T(N)=GB`. The Euler correction

\[
N'=N+\frac B6z
\]

then gives the equivalent normalized system

\[
\boxed{T(N')=AD,\qquad L_D(N')=G^2R.}\qquad (2)
\]

The correction preserves the required degrees and introduces no rational
denominator. In particular, every certificate must have `AD in J`.

### 3.2 Exact multiplication witnesses in degrees four and five

The first portable witness proves injectivity of

\[
S_4\xrightarrow{\times A}(S/J)_{16}.
\]

It supplies 126 integer functionals, one for every quartic monomial.
The root's independent checker reconstructs the literal polynomial and
verifies all **3,302,208** gradient-column/functional pairings and
**15,876** source pairings. It does not import the character decomposition
or the linear algebra used to discover the witness. This excludes every
nonzero denominator of degree four. Multiplication by an appropriate
monomial extends the exclusion to every smaller degree.

The second witness proves

\[
\ker\left(S_5\xrightarrow{\times A}(S/J)_{17}\right)=J_5
=\langle G_0,\ldots,G_5\rangle.
\]

Each gradient has its own pure fifth power with coefficient 12. Removing
those six monomials leaves 246 quotient directions. The root checker
verifies all **9,133,488** gradient-column/functional pairings,
**60,516** source pairings, and the six explicit elimination relations.
The witness uses 86,722 exact integer coefficients. Consequently every
degree-five candidate must be a constant linear combination of the six
gradients, even when its coefficients are arbitrary complex numbers.

These rational dual identities remain identities after extension of the
coefficient field. Their discovery through symmetry blocks places no
symmetry restriction on the conclusion.

### 3.3 The second obstruction excludes every degree-five polar

The literal sextic is smooth projectively: at a coordinate of maximal
absolute value, the pure gradient term has magnitude `12 M^5`, while
the sum of the possible coupling contributions is at most `4 M^5`.
The same estimate works on every coordinate subspace. Thus the six
partial derivatives have only the cone vertex as a common zero and form
a regular sequence.

Every polynomial syzygy of the gradients is therefore a sum of Koszul
syzygies. For

\[
K=h(G_j e_i-G_i e_j),
\]

direct differentiation gives

\[
L_D(K)=G_j(D\partial_i h-h\partial_iD)
-G_i(D\partial_jh-h\partial_jD)\in J.
\]

It follows that the necessary class

\[
\mathcal O_m(D)=[L_D(N^0)]\in(S/J)_{2m+6},
\qquad T(N^0)=AD,
\]

does not depend on the chosen particular solution `N^0`.

At degree five, write `D=sum c_i G_i` and take `N_i^0=A c_i`.
Then

\[
\mathcal O_5(D)=-\left[A\sum_{i,j}c_ic_jG_{ij}\right].
\]

The quartic multiplication witness forces the Hessian expression
`sum c_i c_j G_ij` to vanish as a polynomial. Its coefficient of
`z_i^4` is exactly `60 c_i^2`; none of the coupling monomials can
produce a pure fourth power after two differentiations. Hence every
`c_i` is zero. This contradicts `D != 0` and proves the bound.

The full proof and standard commutative-algebra references are in
`root_work/NORMAL_OBSTRUCTION_AND_DEGREE_FIVE.md`. The universal Euler,
Koszul, and Hessian identities have a separate symbolic verifier.

## 4. What the new obstruction says at degree six

The map `O_m` is quadratic on the finite-dimensional space of leading
candidates `AD in J`. It is much cheaper to evaluate than the entire
current equation and gives a useful first filter for degree-six work.

The exact source-adapted calculation at degree six finds a 62-dimensional
leading annihilator, including the 36-dimensional space `J_6`. The new
quotient directions occur in 19 specified character families. For each
of these families, all quadratic coefficients of `O_6` are independent
modulo `J`: nine families have dimension one, nine have dimension two,
and one has dimension three. Thus their required quadratic monomials
include every squared parameter, and the only solution is the zero
denominator.

This conclusion has a portable witness independent of the search
engine's rank output. The replay checks 23 shared integer functionals
against every one of the 51,408 unfiltered Jacobian columns, verifies
30 exact particular-current identities, recomputes 42 polarized
obstruction polynomials, and checks 19 nonzero exact minors. The
19 source-data files are bound by hashes to the shared witness.

The conclusion is restricted to the specified families. Cross terms
between different character components can interact, so these results
do not exclude an arbitrary mixed-character sextic.

### The cyclic polar passes the Jacobian tests

There is also an explicit legal polar family that passes both necessary
conditions. Let

\[
\zeta^2+\zeta+1=0,
\qquad 7\zeta r^2+(4+6\zeta)r-4+11\zeta=0,
\]

and put

\[
V=\sum_{i=0}^2\zeta^i
(X_i\partial_{X_i}+rY_i\partial_{Y_i}),\qquad D=V(G).
\]

The number `r` satisfies the irreducible quartic

\[
49r^4+56r^3+210r^2+80r+181=0.
\]

The polynomial `D` is not proportional to the smooth irreducible `G`,
so it is legal. With `w=(1,zeta,zeta^2,r,r zeta,r zeta^2)`, the exact
identity

\[
V^2G=6\sum_iw_i^2z_iG_i
\]

shows `O_6(D)=0`. A separate root checker verifies every coefficient
over the stated algebraic coefficient field. The support calculation below
decides whether any pole multiplicity on this divisor can serve the source.

A final bounded run also completed the squared-divisor case for one
split branch modulo 1021. It processed the full 10,500-by-3,580 matrix
and all 90 source columns, obtaining rank 3,026 and served-source
dimension 58; the protected source remained obstructed. This replaces
the earlier timeout for that specific diagnostic. Without a matching
characteristic-zero rank bound, it does not exclude the algebraic
squared denominator over the complex numbers.

**Every multiplicity on this divisor is excluded in characteristic zero.**
Write \(X=\{G=0\}\) and \(Y=X\cap\{D=0\}\) in \(\mathbb P^5\).
The quadratic defining \(r\) over \(\mathbb Q(\zeta)\) has discriminant
\(144(2+3\zeta)\) of norm \(144^2\cdot7\). This nonsquare norm proves
irreducibility. After inverting 7 the coefficient ring is a domain.
Over its point \((p,\zeta,r)=(1021,368,595)\), the ideal generated by
\(G,D\) and all fifteen two-by-two Jacobian minors has zero-dimensional
affine cone. This can be checked in Singular.

```text
ring k=1021,(x,y,z,a,b,c),dp;
poly G=2*(x6+y6+z6+a6+b6+c6)+x3*y*a*b+y3*z*b*c+z3*x*c*a;
intvec weights=1,368,652,595,466,981;
poly D;
for (int i=1;i<=6;i++) { D=D+weights[i]*var(i)*diff(G,var(i)); }
ideal C=G,D;
ideal S=C,minor(jacob(C),2);
ideal T=std(S);
dim(T);
vdim(T);
```

The outputs are \(0\) and \(96{,}875\). The relative projective rank-drop
locus has closed image by properness. Its image misses this point of the
coefficient ring and therefore misses the generic point. Thus \(Y\) is a
smooth ample divisor of the smooth sextic fourfold \(X\) under every
complex embedding. Griffiths' residue description and the nonzero
degree-twelve Jacobian class of the protected numerator give a nonzero
primitive class \(\rho\in H^4(X)\). For example, in characteristic
zero the following Singular check returns 1. [Griffiths, On the periods of certain rational integrals](https://publications.ias.edu/pg/papers)

```text
ring q=0,(x,y,z,a,b,c),dp;
poly G=2*(x6+y6+z6+a6+b6+c6)+x3*y*a*b+y3*z*b*c+z3*x*c*a;
poly A=x2*y2*z3*a2*b2*c;
reduce(A,std(jacob(G)))!=0;
```

Weak Lefschetz gives \(H^2(Y)=\mathbb Q h|_Y\) for the hyperplane
class \(h\). In the Gysin sequence the kernel of restriction from
\(H^4(X)\) to \(H^4(X\setminus Y)\) is generated by \(6h^2\).
The primitive class survives that restriction. A certificate supported
on \(Y\) would make its restriction vanish. This excludes \(D^n\) for
every positive \(n\), including homogeneous changes by multiples of \(G\).

The same obstruction applies to the rational norm and to any product
of the conjugate polars. Remove the smooth divisors one at a time. On
each intermediate open \(U\), the restriction of a global degree-four
class has weight four. If the next removal kills it, strictness of the
Gysin map supplies a preimage in \(W_2H^2(Y\cap U)\). This lowest-weight
space is the image of \(H^2(Y)\). Naturality identifies its Gysin image
with the restriction of a multiple of \(h^2\) on \(X\). Subtract that
multiple and apply induction to the previous divisors. [Deligne, Théorie de Hodge II, Theorem 2.3.5(iii) and Corollary 3.2.17](https://www.numdam.org/item/PMIHES_1971__40__5_0/) · [Théorie de Hodge III, Corollary 8.2.8](https://www.numdam.org/item/PMIHES_1974__44__5_0/)

The same explicit-search packet includes a uniform obstruction to a
single rational scalar times a constant diagonal vector field. That
obstruction covers arbitrary rational scalars within its ansatz. It
does not cover general six-component rational currents.

## 5. The global weighted frame is now explicit mathematically

The geometric route needs actual global classes whose rational
restrictions are the native 66 residue symbols. Merely identifying
Jacobian monomial lists does not construct those classes.

This pass writes all their Čech components on the five gradient opens
of the original smooth weighted sextic in `P(1,1,1,1,2)`. If
`Omega=i_E(dz0 wedge ... wedge dz4)`,
`Omega_ij=i_j i_i Omega`, and `T_i(B)=partial_i(B/F_i)`, the normalized
double-pole representative has

\[
\eta_i=T_i(B)\frac{\Omega_i}{F_i},\qquad
\eta_{ij}=\frac{B\Omega_{ij}}{F_iF_j}.
\]

The normalized triple-pole representative, including its native `2!`
normalization, has

\[
\eta_i=T_i^2(B)\frac{\Omega_i}{F_i},
\]

\[
\eta_{ij}=\left(T_iB+T_jB-\frac{BF_{ij}}{F_iF_j}\right)
\frac{\Omega_{ij}}{F_iF_j},\qquad
\eta_{ijk}=\frac{B\Omega_{ijk}}{F_iF_jF_k}.
\]

The full note proves their overlap identities, weighted horizontality,
descent, character, orientation, and equality with the native normal
residue formulas. The data artifact gives all 1,320 components in the
original 33-plus-33 order as a 5,849-node arithmetic DAG over the actual
44-parameter monic coefficient ring. No matrix solve is hidden inside
that artifact.

Universal symbolic identities establish the finite algebra. Independent
evaluation of the complete DAG at three good finite-field points checks
its assembly; those finite-point checks are explicitly distinguished
from the universal argument.

The companion spanning proof gives, mathematically,

\[
\sigma:K^{66}\xrightarrow{\sim}H^3_{\mathrm{dR}}(T/K)^{\mu_3}
\]

over the unchanged generic coefficient field. It combines the
characteristic-zero weighted residue theorem with concrete Jacobian
matrices whose Fermat specialization is exactly the identity. The
four relevant row counts are 0, 42, 343, and 1,335, with respectively
0, 33, 33, and 0 standard character-one columns. The complete matrices
contain 42,325 sparse coefficient terms.

The generic Jacobian determinant method and all-pole polynomial
spanning were already in the upstream source. They are credited as
reused results. The new work here is the explicit exported data,
independent replay, and the mathematical connection to the global
cochains. Likewise, the live PR acquired its own global double-pole
construction during this pass; this report does not claim authorship
of that concurrent work.

The determinants are known to be nonzero at Fermat. They are not
automatically units at the distinct retained marked point. The
cochains themselves do not need those determinant inverses, so their
specialization remains available without making that unjustified
localization.

The standard global comparison used here is documented in Dolgachev's
[*Weighted projective varieties*](https://sites.lsa.umich.edu/idolga-new/wp-content/uploads/sites/1467/2024/08/weighted82.pdf),
sections 4.2–4.3, and Batyrev–Cox's
[*On the Hodge Structure of Projective Hypersurfaces in Toric Varieties*](https://arxiv.org/pdf/alg-geom/9306011),
Theorems 10.6 and 10.13 and Remark 10.14. The applicability and ambient
correction are explained in `root_work/GLOBAL_INVARIANT_SPANNING.md`.
These are mathematical dependencies, not theorems established by running
the Python generators.

## 6. The full original marked test has a concrete family lift

The original source's test polynomial is exactly

\[
B_*=x_2x_3^3w,
\]

the first upper frame monomial, native label `inl 0`. Its full test is
`tau=(-vertexThree, edges, 0, 0)`, with the source-minus-target edge
convention.

On the common coordinate/gradient refinement, let `V_a` be an original
lift and `V_i*=B*/F_i partial_i` the explicit gradient lift. Their
difference is tangent to the hypersurface. With the actual residue
volume `omega`, set

\[
c_{(a,i)}=\iota_{V_a-V_i^*}\omega.
\]

The exact total-complex identity is

\[
\boxed{\tau+\sigma(B_*)=-Dc.}
\]

Both signs matter. The original vertex is the negative of the volume
variation. The contraction of the gradient source-minus-target lift is
the negative of the positive `Omega_ij` edge. Weighted anchor
normalization subtracts an Euler multiple; its divergence and equation
multiplier change by the same amount, leaving the volume-variation
coefficient unchanged.

This proves the equality of full de Rham classes, not just one Hodge
projection. It supplies the explicit invariant family class

\[
\beta=-\sigma(\mathrm{inl}\ 0),
\]

whose form degrees are three and two, so it already lies in `F^2`.
The symbolic verifier checks all 20 ordered weighted edge contractions,
four general affine volume-variation identities, the actual native
frame label, and the byte-preserved source definitions. Two independent
reviews of the signs and Euler normalization found no mismatch.

This removes the need to assume an abstract family extension of the
fixed test. It does not construct the graph class's required filtered
representative or identify its global cup product with the marked trace.
The ordinary graph class itself already exists upstream.

## 7. Compact currents: complete reduction, bounded searches, and a new open section

The compact route begins with the exact supplied source
`k0*(r0,rH)`, where `k0=P^2 Z U^4/24`. Replaying the known partial
current in both rational components leaves exactly `(R2,0)`. That
source binding was recomputed from the lambda-dependent input.

For the actual row connection `D_i(h)=partial_i h+h M_i`, the full
six-current equation has an exact scalar presentation

\[
L_P(f)+L_U(g)+\mathcal P_Z(v)=R_2.
\]

The packet provides both the construction of all three current rows
from a scalar solution and the converse reduction from arbitrary
rational compact rows. Flatness justifies the converse. A polynomial
frame with rows `(36B,A)` and `(16A^2,-3B)` has determinant
`-4(4A^3+27B^2)` and makes the differential-operator coefficients
polynomial in the physical coefficient functions and their derivatives.
The unknown current coefficients remain arbitrary rational functions.

This is complete within the compact rank-two connection. A general
protected rational primitive can introduce additional elliptic fiber
punctures, so compact completeness is not global completeness.

The enlarged finite current searches all remained inconsistent. For
the original direct basis, the base space and the three separate
one-axis pole enlargements give:

| Current space | Coefficients | Exact independent gauges | Rank | Augmented rank |
|---|---:|---:|---:|---:|
| Base direct space | 5,670 | 8 | 5,662 | 5,663 |
| Additional P pole | 5,945 | 10 | 5,935 | 5,936 |
| Additional Z pole | 5,957 | 12 | 5,945 | 5,946 |
| Additional U pole | 6,047 | 11 | 6,036 | 6,037 |

The modular minors give lower bounds, and the exact rational gauges
give matching characteristic-zero rank upper bounds. This is why
these particular rank gaps are genuine finite-space exclusions. Other
diagnostic searches that lack a matching upper bound remain labeled
as finite-field diagnostics.

For the unchanged small `R2` source, the scalar moving-section equation
has a nonzero relative residue for `q=U`. Two algebraic residue
witnesses extend this to every nonzero complex scale `q=cU`:
the two residue polynomials in `1/c` have resultant 22 modulo 101,
a unit at the chosen good reduction. The proof retains the actual
density and covers the potential exceptional section values discussed
in the note. It is a uniform obstruction to this construction, not
just a scan through several choices of `c`.

A different positive attempt takes `q=S=K/14`, or `q=US`. Its Euler
field is tangent to `S=0`, so the preceding transverse-residue
argument does not apply. With the actual density

\[
\rho_q=\left(\det\frac{\partial(A,B,q)}
{\partial(P,U,Z)}\right)^{-1},\qquad w=\rho_qR_2,
\]

the open equation is

\[
\boxed{(E+9)F=-(H+10q)w,}
\]

where the packet gives the full physical pullbacks of `E` and `H`.
Each of two 1,029-coefficient Laurent correction spaces is inconsistent
by a nonzero augmented minor. For `q=S`, exact 48-jet algebraic-orbit
calculations also rule out Euler annihilators of degree at most 16
with E-constant coefficients for both the source density and the full
right side. This prevents a
short constant-weight inversion from closing the equation. It leaves
the unrestricted rational equation open. In the invariants
`a=A/S^2` and `b=B/S^3`, this becomes rational integration on the
actual algebraic curve over `Q(a,b)`. After adjoining `u^2=S`, the
exact equation is `d(u^9 F)=u^8 g du`; the odd part of a primitive
descends back to the original physical field. The Euler operator is
semilinear over `Q(A,B,S)`, so an ordinary matrix characteristic
polynomial cannot replace that integration step.

## 8. Formal comparison work and the remaining global identity

The eight Lean candidates address actual native maps, rather than
declaring a replacement comparison as an assumption:

1. Normal-open residue forms to the original native realization,
   including all 66 labels and the protected factor two.
2. Independent native degree-two cup products on intrinsic sheaves.
3. The corresponding common-cover Alexander–Whitney cup comparison.
4. The original ordered local double-Gysin projection with its actual
   support maps.
5. The native monic-cubic functional as `Algebra.trace`.
6. The actual marked-curve-to-top-de-Rham composite.
7. Its trace normalization, including the source's negative sign.
8. An adapter to the concurrent live PR's ordinary comparison and
   filtered full cup.

The first seven target baseline commit
`1718dbc70e1d5388b0cef9c0b46bf190dc48ce91`. The eighth targets reviewed
live commit `8a1c11b779062689ae62df398a397e474fa2d472`. The strict
source review is recorded, but none of these candidates was elaborated
with Lean or checked by its kernel. They are not imported into the
protected entry point by this research publication.

Several candidates depend on modules from the preceding research
packets. The geometric README gives the integration order and the
temporary `Proposal.<name>` imports. The current archive is a research
deliverable, not a standalone elaborated proposal checkout.

The fixed marked target is the actual Yoneda product of two nested
residue short exact sequences. A final supplement constructs the
coherent coefficient-level supported Gysin map and identifies its
marked comparison with that extension, up to a universal convention
sign. The essential quotient step is explicit: for the actual
first-minus-second differential, the positive pole satisfies
`f nu/(fg)=delta(0,-nu/g)` and
`g nu/(fg)=delta(nu/f,0)`. These homotopies make the class factor
through the actual graph ideal. Regular-sequence local cohomology,
ordered Koszul determinant changes, and the retained supported lift
then glue a genuine coherent derived map.

The baseline's whole marked-fiber and first-order pullback isomorphisms
provide the correct embedded curve for base change. Contraction and
restriction to that fiber give the ordered adjunction formula for
arbitrary local one-forms, retaining the derivatives of the moving
normal equations. Coherent Ext-squared adjunction identifies the
resulting global coherent map with the nested residue map. The local
Koszul-to-Čech sign and the surface/ambient orientation ratio are
universal signs, so the fixed coherent detector has nonzero trace.
The construction and its precise scope were independently challenged
before being included in `COHERENT_GRAPH_LIFT_AND_MARKED_FIBER.md`.

This is a mathematical identification of the fixed coherent detector.
It does **not** yet identify that detector with the full global de Rham
cup of the original closure class constructed by `glue_four`. That
comparison, its required filtered representative, and the actual
relative top-trace input remain to be constructed and formally bound.
The
baseline already has fixed, generic, and coefficient-natural top-trace machinery;
the missing step is the source-specific class binding. Ordinary
purity of a boundary also does not by itself construct the required
filtered supported class. A separate note supplies an explicit
counterexample to that unsupported filtered inference.

The full 66-coordinate criterion remains the safe target. A detector
of an `H^{1,0}(C) tensor H^{1,2}(T)` component need not produce an
upper-frame class, so the 33-coordinate upper-rank shortcut requires
an additional argument that has not been supplied.

## 9. Reuse, concurrent changes, and publication

The cycle-q2 proposal remained incomplete during this pass. [Proof and verification status](../data/cycle-q2/solution.md)
Its contributing branch is `fqlx/sextics:fqlx/cycle-q2-modular`.

While this work ran, the branch received 14 commits after the preceding
packet's publication. The reviewed head was `8a1c11b...`; 16 targeted
source files were read and hash-recorded. The new report credits that
work, including its filtered-cup theorem, actual global double-pole
class, ordinary de Rham comparison, and marked Cartier-residue maps.
Previously existing all-pole Jacobian frames and trace derivatives
are likewise credited rather than duplicated as new results.

Publication appends the report and archive to a freshly inspected branch
head with a checked expected-head update. It preserves concurrent work
and does not merge the PR, rewrite its history, or claim that the
protected solve gate passes. The publication receipt records the actual
parent, commit, tree, and archive hash separately from this report.

The archive's replay instructions distinguish exact standard-library
witness verification, symbolic algebra, finite-space searches, source
review, mathematical arguments, and uncompiled Lean code. The root's
14 finite checks and artifact generators passed together. A clean staged
copy also passed the complete bounded five-group replay in 22.4 seconds,
using only the packaged sources/data and the declared installed Python
dependencies. This did not invoke Lean. The packet
does not include dependency installations, native binaries, abandoned
large checkpoints, or recursive copies of earlier archives.

## 10. The next concrete targets

Three useful paths remain, with enough information to continue each
without restarting the source reconstruction:

- A polynomial certificate requires a denominator of degree at least seven
  whose support can carry the primitive residue. Both Jacobian conditions
  and the full correction equation must hold.
- **Compact/moving-section construction:** solve the exact `q=K/14`
  scalar equation with its retained physical density, then perform the
  moving-pair, fiber, and normal-current reconstruction. The bounded
  spaces tested here give useful exclusions but no completeness bound
  for arbitrary rational coefficients.
- **Geometric formal certificate:** bind the full global de Rham graph
  cup to the constructed fixed coherent detector and the relative
  trace, construct the supported nonzero tensor, and integrate
  the global 66-frame comparison into the actual Lean objects. The
  concrete test `beta=-sigma(inl 0)` and the native cup adapter remove
  two ambiguities from that task.

The work has materially sharpened the problem, but the status remains
**incomplete** until either a literal protected polynomial certificate
or the complete admitted-free formal construction is produced and
verified.
