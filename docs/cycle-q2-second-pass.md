# Cycle-q2: a concrete geometric bridge and a full source audit

Prepared for fqlx with OpenAI ChatGPT assistance.

## Outcome and scope

This second pass develops a concrete mathematical route through the remaining
geometric obligation in the cycle-q2 proposal. It constructs the generic test
from its actual rational pole, identifies a filtered cycle lift of the same
supported class, derives a regular nonzero detector on the original proper
time curve, and constructs the global weighted residue map needed to lift the
invariant mixed tensor into the original 66-symbol frame.

The protected theorem is still open in Lean. The baseline `Solution.lean`
retains its geometric-existence `sorry`. No Lean executable or Lake executable
was available, so none of the new Lean drafts has been elaborated or replayed.
No explicit protected polynomial certificate was produced. The mathematical
arguments below use the actual source geometry together with the cited
cycle-class and duality results; their scheme and complex bindings remain
substantial formalization work.

The source baseline is `fqlx/sextics` commit
`1718dbc70e1d5388b0cef9c0b46bf190dc48ce91`, with Lean `v4.36.0` and mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The requested second research window
is 2026-12-05 18:22:03–20:22:03 UTC. The first research checkpoint remains
unchanged; its exact ZIP SHA-256 is
`f7ca9712b4e9e7a9e04b1b0478810c677e2982cf645212f210bf1c6b6381da83`.

The new packet contains **13 uncompiled Lean candidates, 2,496 lines**, a
source-pinned dependency plan, exact local verification scripts and results,
and independent mathematical and source-scope reviews. The arithmetic
development belongs to the existing fqlx proposal; the shared Čech de Rham
infrastructure is the existing Hodge Computer library. This checkpoint
builds on those sources and does not attribute them to this research pass.

The work uses the algebraic geometry already present in cycle-q2. It does not
depend on any claim about exotic smooth structures on the four-sphere.

## The protected target and the actual missing theorem

In the fixed coordinate order \((X_0,X_1,X_2,Y_0,Y_1,Y_2)\), the target remains

\[
F=\sum_{i=0}^{2}(X_i^6+Y_i^6)
+\frac12(X_0^3X_1Y_0Y_1+X_1^3X_2Y_1Y_2+X_2^3X_0Y_2Y_0),
\]

\[
A=X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2,\qquad q=2.
\]

A certificate must supply a nonzero homogeneous denominator \(D\), relatively
prime to \(F\), homogeneous numerators \(N_i\) of degree \(\deg D+7\), and an
unrestricted polynomial \(Q\), satisfying

\[
AD^2-2D\sum_iN_iF_i
+F\left(D\sum_i\partial_iN_i-\sum_iN_i\partial_iD\right)=F^3Q.
\tag{1}
\]

There is no added denominator-degree bound or condition \(Q=0\). The repository
also permits a proved nonconstructive existence theorem for this same target.

The existing source reduces (1) to a nonzero vector in
`CycleQ2WeightedPoleJets.genericFrameKernel`. Its arithmetic argument proves a
zero-or-whole dichotomy for that kernel by retaining a finite coefficient
model, a common rank profile, and suitable split and inert primes outside the
finite bad-prime set. It does not supply the nonzero vector. The remaining
`sorry` occurs where `Solution.lean` asks geometry to produce a detected
supported class with the required frame comparison.

The new route uses the first packet's tensor-only extraction at that point.
It does not require the entire unaveraged mixed component to lie in the
physical-invariant frame. After the actual detector is constructed, only its
averaged mixed tensor needs a finite symbol lift.

## What the software evidence now establishes

The source audit is complete for all 905 baseline Lean modules: 19,947,689
bytes, each checked against its exact Git blob hash. There are no missing
local `Proposal` imports and no cycles in that import graph. The pinned solve
parser finds one admission token after masking comments and strings:
`Solution.lean`, line 109. These are source-level findings, not kernel results.

The audit also found 3,200 local option settings in 766 baseline files that
conflict with the current documented submission rule. These include local
heartbeat, recursion-depth, and `backward` transparency settings. The exact
first research ZIP has 59 such settings in 29 of its 71 drafts. That earlier
scan checked admissions and imports; this expanded audit checks a further
documented requirement. Both archives and the baseline remain unchanged.

The observed green repository workflow did not compile this proposal. At the
baseline and at the observed documentation head, its shared-library and
instance Lean jobs were explicitly skipped. The successful job ran repository
maintenance checks, formatting, finite algebraic witness checks, and release
building. The workflow planner selects changed shared modules and affected
accepted applications. It does not compile research ZIP contents.

| Evidence | Result | What remains outside its scope |
|---|---|---|
| Exact source inventory | All 905 Git blob hashes matched | Correctness of the proof terms |
| Pinned parser and imports | One known admission; acyclic complete local graph | Elaboration and transitive axiom replay |
| Documented option rule | Baseline and earlier-draft conflicts recorded | Elaboration-backed cleanup |
| Exact symbolic checks | Local signs, pole identities, and normalization checks pass in their stated finite ranges | The global geometric comparison |
| New Lean drafts | Concrete local constructions, without added admissions or forbidden options | Successful compilation on the pinned toolchain |
| Protected certificate | None produced | Closing the actual final theorem |

The detailed audit and reproduction command are in `software-validation.md`.
The complete findings are in `upstream-source-audit.json` and
`first-pass-style-audit.json`; `audit_sources.py` reproduces the baseline scan
from a checkout with the pinned bytes. The option scan is explicitly a check
against the documented rule, separate from the pinned parser's banned-token
check. It does not claim an observed validator rejection for every option.

The new candidates' combined dependency closure has 898 existing proposal
modules and 13 new modules. It excludes `Solution.lean` and requires none of
the first packet's drafts merely for local compilation. The normal-pole
reduction candidate has a much smaller eight-module upstream closure and is
the best first build target. `INTEGRATION_GUIDE.md` records the exact local
contributions, dependency sizes, and later global integration boundaries.

## 1. The generic test is the residue of a fixed rational form

Let \(R_0\) be the actual monic coefficient ring and \(K=\operatorname{Frac}R_0\).
The family parametrizes all physical-character-zero weighted sextics, rather
than arbitrary sextics: the raw ring is
`MvPolynomial (FullInvariantIndex 6) ℂ`. Its equation includes the allowed
\(w\) and \(w^2\) terms. The monic equation has the shape

\[
F_K=w^3+a_2(x)w^2+a_4(x)w+a_6(x),
\qquad \operatorname{wt}(x_i)=1,\quad\operatorname{wt}(w)=2.
\]

Write \(T=\{F_K=0\}\) in the weighted ambient open
\(W=\mathbb P(1,1,1,1,2)\setminus\{[0:0:0:0:1]\}\).
The monic coefficient excludes the vertex from \(T\). The source's
`genericHodgeIso` identifies this hypersurface with the original generic
ambient scheme of the marked correspondence.

With the actual coordinate order, define

\[
\Omega=\iota_E(dx_0\wedge dx_1\wedge dx_2\wedge dx_3\wedge dw),
\qquad E=\sum_{i<4}x_i\partial_{x_i}+2w\partial_w.
\]

The literal detector numerator is

\[
B_*=x_2x_3^3w,
\qquad \alpha=\frac{B_*\Omega}{F_K^2}.
\tag{2}
\]

This double-pole form is an auxiliary detector. The protected source in (1)
and its pole-order parameter remain unchanged.

### A coefficient model before the incidence time is introduced

The marked Jacobian-open argument gives one raw coefficient denominator \(s\)
whose value at the marked point is one. After inverting it, all four shifted
affine hypersurface charts admit actual polynomial velocities \(V_i\) and
normal multipliers \(H_i\) satisfying

\[
V_i(f_i)-B_i=f_iH_i.
\tag{3}
\]

These lifts are constructed over the independent coefficient ring before
adjoining the moving incidence time. Their classes therefore descend to the
coefficient family and then to \(T/K\). They are not classes defined only
after an uncontrolled time-dependent extension.

The image of \(s\) in the monic ring is nonzero because its marked value is
one. Thus the same localized ring
\(R=R_0[\operatorname{rawToMonic}(s)^{-1}]\) maps both to \(K\) and to the
marked complex fiber. The constructions commute with those actual maps.
There is no specialization homomorphism from \(K\) to \(\mathbb C\).

### The complete vertex-and-edge correction

Put \(\theta=\Omega/F_K\) and \(C_i=-\iota_{V_i}\theta\). The actual exterior
identity on each chart is

\[
\alpha=dC_i+(\operatorname{div}V_i-H_i)\theta.
\tag{4}
\]

For \(D=d+(-1)^p\delta\) and positive residue
\(\operatorname{Res}((df/f)\wedge\eta)=\eta\), the cocycle is

\[
r_i=\operatorname{Res}(\alpha-dC_i),\qquad
q_{ij}=\operatorname{Res}(C_j-C_i),
\qquad \delta r=dq,\quad\delta q=0.
\tag{5}
\]

Only bidegrees \((3,0)\) and \((2,1)\) occur, so this is an actual \(F^2\)
test. The shifted native chart places the normal coordinate first, whereas
\(\Omega\) places \(w\) last. The three transpositions contribute a minus.
The actual marked velocity and dual-number jet identities then identify (5)
with the unchanged native `(-vertexThree,+edge)` cocycle, including its vertex.
This is the mathematical comparison; the new Lean files supply its local
ingredients and do not yet assemble the full marked Čech equality.

The physical action is
\[
g(x_0,x_1,x_2,x_3,w)
=(\zeta^2x_0,\zeta^2x_1,\zeta x_2,x_3,w).
\]
The equation has character zero, \(B_*\) character one, and \(\Omega\)
character two. Hence \(g^*\alpha=\alpha\). For the actual corrections,
\(\Delta C=g^*C-C\) is logarithmic and

\[
g^*y-y=D\operatorname{Res}(\Delta C).
\tag{6}
\]

This proves full cohomological invariance of the corrected test. It does not
assume that a chosen vertex representative is invariant.

## 2. The same supported class has the required filtered cycle lift

Use the original witness from `exists_full_product_class`: a proper smooth
integral time curve \(C/K\), its original dense open \(D\), the actual smooth
surface family \(M\to D\), and its scheme-theoretic closure
\(Z\subset X=C\times_K T\). The source proves that this closure is reduced
and that its boundary has dimension at most one. Its two-dimensional
components are closures of components of \(M\), all dominating \(C\).

El Zein's supported algebraic fundamental class supplies a lift

\[
\widetilde c_Z\in\mathbb H_Z^4(X,\Omega^{\ge2}_{X/K}),
\]

whose Cousin representative has bidegree \((2,2)\), with both differentials
zero. On a smooth equation chart it is the actual normal symbol
\([df\wedge dg/(fg)]\). The construction and closedness are in
El Zein, *La classe fondamentale d'un cycle*, Proposition 5.1.2,
printed pp. 30–31 of the [author's PDF](https://webusers.imj-prg.fr/~fouad.elzein/fondamentale.pdf).

The original local normalization identifies the native supported class with
this cycle class on the good open. The existing unfiltered uniqueness of
extension across the codimension-at-least-three boundary then identifies

\[
\Gamma=\varepsilon c_Z.
\tag{7}
\]

In the explicit augmented Čech convention used in this packet,
\(\varepsilon=-1\). The local cone/shift sign is checked by a finite chain
model; a formal implementation of that comparison is still needed. Only its
nonzero value is needed for nonvanishing.

Equation (7) uses unfiltered uniqueness after constructing a filtered cycle
lift independently. It does not infer filtered purity from unfiltered purity.
That inference was identified as invalid in the first pass.

The fourfold \(X\) has no forms above degree four. Multiplying the chosen
cycle lift by the test in (5), every term except the \((2,2)\)-by-\((2,1)\)
product vanishes for dimensional reasons. Thus the actual cup is represented
by

\[
\zeta=\varepsilon c_Z^{2,2}\smile\eta^{2,1}
\in H^3(X,\Omega^4_{X/K}).
\tag{8}
\]

Any filtered Čech correction to the cycle has form degree three or four;
its product with either test component also has form degree above four.
The shared coefficient maps must preserve the actual wedge product. An
arbitrary additive comparison alone would not justify this cup computation.

The final source audit found that the first packet's
`coefficientEquiv_wedge` proves preservation of a product defined by
transport. It does not bind an independently constructed intrinsic sheaf
product. The pinned source has the actual ordinary exterior product
`cup22`, but no binary product on arbitrary generic intrinsic sheaf sections.
The new `GeometricCanonicalCupGenerators` binds native `cup22` to the
canonical sheafification unit on generators and proves restriction
compatibility for arbitrary ordinary two-forms. The remaining construction
glues that native product on the framed affine basis using a presheaf of
types of pairs, then proves canonical `toSheaf` compatibility on refinements.
The exact construction in `cup_binding/CANONICAL_CUP_BINDING.md` supplies the
needed common-Čech 2-by-2 comparison without assuming multiplicativity of
the existing additive derived equivalence.

## 3. The detector is a regular one-form on the original proper curve

For \(p:X=C\times T\to C\), base-first wedge gives
\(\Omega^4_{X/K}\simeq p^*\Omega^1_{C/K}\otimes\Omega^3_{X/C}\).
The relative top-form trace of (8) defines

\[
\beta_C=\operatorname{Tr}^{\mathrm{Hdg}}_p(\zeta)
\in H^0(C,\Omega^1_{C/K}).
\tag{9}
\]

It is therefore regular even at the added time points. Its de Rham class is
the cup detector of the ordinary class of the same \(\Gamma\). The needed
projection and trace compatibility are standard algebraic Gysin/duality
results applied to these actual maps; see
[Stacks, Hodge Gysin maps](https://stacks.math.columbia.edu/tag/0G82),
[relative Poincaré duality](https://stacks.math.columbia.edu/tag/0G8F), and
Hartshorne, *On the de Rham cohomology of algebraic varieties*,
[§II.7](https://www.numdam.org/article/PMIHES_1975__45__5_0.pdf).

The source's exact boundary equation is
\(Z\setminus M=p_Z^{-1}(C\setminus D)\). Since \(M\to Z\) is an open
immersion, \(Z_D=M\) scheme-theoretically, and the whole \(D\times T\)
lies in the good open. Hodge Gysin projection and trace transitivity give

\[
\beta_C|_D
=\varepsilon\kappa\operatorname{Tr}^{\mathrm{Hdg}}_{M/D}(q_M^*[\eta])
\quad\text{as regular one-forms.}
\tag{10}
\]

Here \(\kappa\in\{1,-1\}\) is the universal comparison sign between the
normal-first Hodge Gysin map and the chosen relative dualizing traces,
including the derived shifts and Čech convention. It is separate from the
local supported-class sign \(\varepsilon\). This pass identifies it as a
fixed nonzero sign but does not compute its value in the native complexes.
No trace is rescaled to hide this remaining normalization. Nonvanishing uses
only \(\varepsilon\kappa\ne0\).

The trace here is the proper-duality counit with compatible smooth and
Koszul identifications, rather than an arbitrary perfect-pairing trace
specified only up to a unit. A precise reference for the normal-first
identification is Nayak–Sastry,
[Theorem 13.2.6](https://www.cmi.ac.in/~pramath/mypapers/res_dual.pdf).
Conrad's [*More Examples*, Theorem 1.1](https://math.stanford.edu/~conrad/papers/moreexample.pdf)
gives the corresponding Cartier boundary/trace compatibility and explicitly
records its convention-dependent sign. The targeted trace review in the
packet separates that convention issue from the nonzero detector argument.

The strength of this equality matters. A nonzero regular form on an affine
curve may be exact, as \(dt\) is on the affine line. Equality only in ordinary
\(H^1_{\mathrm{dR}}(D)\) would not transfer marked nonvanishing. Equation (10)
is an equality in \(H^0(D,\Omega^1)\).

### The marked trace is the actual Cartier–Serre trace

The original `differentialTrace` is defined using the fixed seed surface's
top trace, its genuine Cartier residue connecting map, and the actual
adjunction map. The coefficient sheaf is literally \(\Omega^2_S\), and the
local adjunction numerator is \(de\wedge\xi\), with normal first. The source
identifies the marked curve with the actual marked fiber, including its
target projection and first-order thickening.

The existing trace equivalence gives a nonzero normalization on
\(H^2(S,\Omega^2_S)\). Smoothness is an exact source theorem; a new small
properness wrapper supplies the exact literal projective structure map.
Cartier adjunction and transitivity of proper trace yield

\[
\operatorname{Tr}_{E}(u_{\rm num})
=\sigma\lambda\,\operatorname{differentialTrace}(u_{\rm num}),
\qquad \lambda\in\mathbb C^\times.
\tag{11}
\]

The scalar belongs to the fixed seed surface, independently of the moving
curve parameter. It can be taken as canonical surface trace of the source's
normalized generator. Its value is nonzero because that generator spans
\(H^2(S,\Omega^2_S)\). This does not assume that the moving curve has a
one-dimensional \(H^1\omega\).

The actual numerator class and its nonzero `differentialTrace` are supplied by
`GeometricMarkedGysinNumerator.lean`. The comparison in (11) therefore tests
the same marked class, with the recorded exterior-order signs.

### Coefficient descent and the moving time differential are retained

The old ambient lifts themselves descend from the raw sextic coefficients.
The new `GeometricExistingAmbientLiftDescent` constructs the actual
denominator-localization map and proves equality of the four old velocity
coefficients before quotienting by or inverting the equation. These ambient
coefficients have no independent incidence-time dependence. Time terms arise
when spatial forms are pulled back along the moving curve family. The
differential base remains the monic coefficient ring, so
\(q^*(dx)=d(q^*x)\) retains those terms. The strengthened arbitrary-velocity
identity also retains every \(d(v_j)\).

Both old and new corrections cancel the same double-pole part. On their
actual regular denominator opens their difference is simple-pole and its
differential is simple-pole, hence logarithmic. Its residue is a genuine
regular two-form and gives the Čech coboundary identifying the two edge
classes in \(H^1\Omega^2\).

The old denominator opens contain the whole marked ambient hypersurface.
The same monic hypersurface family is proper over the integral coefficient
base. The closed image of the bad ambient complement therefore misses the
marked coefficient point. A principal coefficient neighborhood inside its
complement contains both the mark and the generic coefficient point. Thus
the old opens cover the whole original \(T_K\), and the comparison leaves
the entire original generic time open \(D\) unchanged. Shrinking the marked
time neighborhood by this coefficient open preserves its tangent.

There is also a valid weaker argument using properness of the original curve
family: remove the closed image of its bad complement and compare on the
resulting common dense time open. Neither version changes \(C\), \(Z\), or
\(\Gamma\).

## 4. Marked nonvanishing survives generic coefficients

Let \(U=\operatorname{Spec}A\) be the original integral affine time
neighborhood after the necessary shrink. The source proves that \(U/R\) is
smooth of relative dimension one, contains the marked tangent, and has the
actual integral generic fiber. For the original proper smooth curve family
\(\pi:S_U\to U\), projection and relative dualizing trace send the pulled
back edge class to

\[
\beta_U\in\Gamma(U,\Omega^1_{U/R}).
\]

At the marked point, first retain the time covector in
\(\Omega^2_{S_U/R}|_E\simeq(\Omega^1_{U/R}|_u)\otimes\Omega^1_E\), then
evaluate it on the marked tangent. Pulling directly to \(\Omega^2_E=0\)
would erase the detector. The source's contraction has the required order.
Equations (11) and the actual numerator theorem give a nonzero marked value.

Smoothness makes \(A\) flat over the coefficient domain, and
\(\Omega^1_{A/R}\) is finite projective over the domain \(A\). It is therefore
torsion free over both \(A\) and \(R\). Localization at every nonzero
coefficient polynomial is injective:

\[
\Omega^1_{A/R}\hookrightarrow
\Omega^1_{A\otimes_R K\,/K}.
\tag{12}
\]

Consequently the nonzero marked section remains nonzero on the generic
coefficient fiber and on its common dense open with \(C\). Base change of
the Hodge trace and the form-level equality (10) give \(\beta_C\ne0\).
On the proper smooth curve, regular one-forms inject into first de Rham
cohomology. This supplies the actual nonzero detector.

The seed scalar in (11) lies in \(\mathbb C\); the generic argument lies over
\(K\). No identification of these fields by a generic specialization is used.

## 5. The global weighted residue map is constructed explicitly

For the positive logarithmic residue convention,
\(\operatorname{Res}d=-d\operatorname{Res}\), and likewise
\(\operatorname{Res}D=-D\operatorname{Res}\). On actual normal-coordinate
opens the logarithmic complex is

\[
L^p=\Omega^p_W+(df/f)\wedge\Omega^{p-1}_W,
\]

with its genuine quotient residue to \(\Omega_T^{p-1}\). Unit changes of
the local equation add a regular \(du/u\) term, so these maps glue.
Pole lowering reduces both cocycles and primitives, proving that inclusion
in meromorphic forms is a quasi-isomorphism. A finite Čech correction then
defines the actual global map

\[
\rho:H^4_{\mathrm{dR}}(W\setminus T)\longrightarrow H^3_{\mathrm{dR}}(T).
\]

For weighted-homogeneous \(P\) of weight \(6k\), put

\[
\omega_k(P)=k!\,\frac{P\Omega}{F_K^{k+1}}.
\]

The source quotient's relation
\([k+1,G\partial_iF_K]-[k,\partial_iG]\) is the exact boundary of the
horizontal, weight-zero projective primitive
\(-k!G\,\iota_{\partial_i}\Omega/F_K^{k+1}\). The Euler correction in its
derivative cancels by the precise weight \(6k+w_i\). Weighted projection
handles inhomogeneous \(G\). Hence these actual forms define

\[
\Phi:\mathrm{Symbols}_K(F_K)\longrightarrow H^3_{\mathrm{dR}}(T).
\tag{13}
\]

### Exact rational-chart normalization

On \(x_0=1\), the affine order is \((x_1,x_2,x_3,w)\) and
\(\Omega\) is the positive standard four-volume. Let
\(n=\partial_0f\) and \(N=n^{-1}\partial_0\). The actual recurrence

\[
P_0=P,\qquad P_{j+1}=n\partial_0P_j-(2j+1)P_j\partial_0n
\]

gives \(N^j(P/n)=P_j/n^{2j+1}\). The new localized module constructs the
primitive in \(K[X][(fn)^{-1}]\) and its simple coefficient in the separate
ring \(K[X][n^{-1}]\). Its exterior identity is

\[
k!\frac{P}{f^{k+1}}\,dX_0\wedge\eta
=d(C_k\eta)+\frac{P_k}{n^{2k+1}}\frac{df}{f}\wedge\eta.
\tag{14}
\]

The hypersurface coefficient is taken in \(K[X][n^{-1}]/(f)\); quotienting
the ring where \(f\) is already invertible would give the zero ring. Equation
(14) agrees exactly with the native `normalizedFiberResidue` convention.
Thus

\[
\operatorname{rat}\circ\Phi
=\operatorname{genericResidueRealization}.
\tag{15}
\]

The local identities do not assume an injection into a function field, and
the strengthened version works over arbitrary commutative coefficient rings.
The new Lean module supplies the local primitive and the matching recurrence;
the map to the native residue field and the global equality (15) still require
implementation.

### Why the map spans global cohomology

The ambient \(W\) is the total space of \(\mathcal O_{\mathbb P^3}(2)\).
The first packet gives an explicit mathematical cochain proof of
\(H^5_{\mathrm{dR}}(W)=0\); its shared-complex Lean bindings remain pending.
Lifting a Čech cocycle through the logarithmic residue sequence and killing
its ordinary degree-five differential therefore proves that \(\rho\) is onto.

For polynomial representatives, use the actual Milnor fiber \(M_F=\{F_K=1\}\).
It is smooth by Euler's identity. Its equation is monic cubic in \(w\), so its
coordinate ring is free of rank three over the four \(x\) variables. The
removed locus where all four \(x_i\) vanish consists of three reduced points;
the coordinate sequence is regular. The unfiltered support comparison
therefore leaves \(H^4\) unchanged when those points are removed.

The resulting open is a genuine sixfold étale Kummer cover of
\(W\setminus T\). Fixed forms descend termwise, and averaging also descends
primitives. Every affine Milnor top form is polynomial times \(\Omega/6\).
Averaging its finite weighted expansion gives forms of the kind
\(P_{6k}\Omega/(6F_K^{k+1})\), hence finite sums of the normalized symbols.
This proves surjectivity of (13).

The physical symbol action is twisted by the character of \(\Omega\):
\(g\cdot[k,P]=\zeta^2[k,gP]\). Therefore invariant cohomology is spanned by
character-one numerators. The existing all-pole frame theorem puts every
such symbol in the actual 66-symbol frame, giving a surjection
\(\sigma:K^{66}\to H^3_{\mathrm{dR}}(T)^g\), with the rational realization
fixed by (15). Injectivity is not needed.

## 6. Extracting the kernel vector without changing the correspondence

Let \(z\) be the ordinary class of the original \(\Gamma\), and let
\(t\in H^1_{\mathrm{dR}}(C)\otimes H^3_{\mathrm{dR}}(T)\) be its actual
mixed Künneth component. Support on the original off-graph open implies
\((1\otimes\operatorname{rat})t=0\).

Set \(P_g=(1+g^*+(g^*)^2)/3\) and
\(t^+=(1\otimes P_g)t\). Rational equivariance preserves this zero image.
The canonical top trace is automorphism-invariant, and the test is invariant
by (6). Thus averaging preserves the same nonzero detector.

The extraction theorem permits any \(K\)-linear top trace, so canonical
integration can be used directly. The separate native Laurent trace can
also be compared by one nonzero scalar: the actual cubic projection gives
\(\pi_*\mathcal O_T=\mathcal O\oplus\mathcal O(-2)\oplus\mathcal O(-4)\),
hence \(H^0(\mathcal O_T)=K\) and \(\dim H^6_{\mathrm{dR}}(T)=1\). This
normalization comparison is optional for the minimal kernel proof.

Surjectivity of \(\sigma\) supplies a finite tensor
\(v\in H^1_{\mathrm{dR}}(C)\otimes K^{66}\) lifting \(t^+\). Its rational
image is zero by (15), while its contraction by the actual test-and-trace
functional is the nonzero class of \(\beta_C\). Applying a linear functional
on the first tensor factor produces a nonzero vector in the original
`genericFrameKernel`.

This step neither assumes invariance of \(\Gamma\) nor that the chosen
off-graph affine patch is fixed by the physical action. Restriction to the
function field is equivariant; alternatively one may use the finite
intersection of the orbit opens. No injectivity of rational restriction is
asserted.

The implementation edit is the body of
`Submission.genericFrameKernel_ne_bot`, not a direct replacement of its
current `hclass` subgoal. That subgoal asks for an unaveraged `DetectedClass`
frame lift. The tensor-only argument instead preserves the same witness and
supported class, proves the rational and trace identities for the averaged
finite tensor, and obtains the same kernel conclusion. The downstream
`missing_geometric_existence` and `certificate` statements remain unchanged.

Once formally implemented and verified, this nonzero kernel theorem is the
input expected by the existing arithmetic dichotomy and the protected
certificate closure. The packet does not replace that final implementation
with an assumed comparison identity.

## Concrete implementation priorities

The new local modules make several previously unspecified inputs concrete:
the raw normal lifts, actual common monic model, genuine generic chart
isomorphisms, exact marked jets and orientation, full exterior pole identity,
normal-localization primitive, actual generic equation, time-open inclusion,
and literal surface properness. Each remains an uncompiled candidate.

The next work should bind the constructions at the following boundaries:

1. Realize the global logarithmic residue roof and its actual affine Čech
   maps, then bind the canonical test and symbol realization to shared `H_dR`.
2. Construct the supported algebraic cycle lift on the original closure and
   identify its unfiltered class with the native \(\Gamma\) using the existing
   normalization and uniqueness theorems.
3. Implement the needed Hodge trace, its base change and Gysin projection,
   and the common-Čech wedge comparison for this actual product. A general
   ring-isomorphism theorem for every derived comparison is unnecessary.
4. Bind the averaged finite tensor and use tensor-only extraction in the
   final kernel theorem. Preserve all original equation and normalization
   identities on the way back to the protected certificate.
5. Run the documented source checks, pinned elaboration, independent
   `leanchecker` replay, and final transitive-axiom audit. The source settings
   identified by the expanded audit must be handled with that elaboration.

The detailed mathematical proofs, source pins, exact checker outputs, and
review notes are included in the packet. The independent reviews identify
which points were challenged and how they were resolved. They are evidence
for the research argument, not a substitute for the final Lean validation.
