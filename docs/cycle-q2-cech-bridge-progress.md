# Cycle-q2: ordinary Čech comparison, native trace, and residue work

## Research checkpoint publication

This is a partial cycle-q2 research checkpoint. The protected goal remains
open. The complete packet contains 71 uncompiled Lean candidates, exact
algebra checks, proof notes, source pins, and a dependency/integration guide.
No Lean elaboration or kernel replay of these new candidates is claimed.

Download the [complete work packet](../research/cycle-q2-cech-bridge-2026-12-05.zip)
(302,670 bytes). Its SHA-256 is
`f7ca9712b4e9e7a9e04b1b0478810c677e2982cf645212f210bf1c6b6381da83`.
The archive contains 99 tracked files plus their manifest; it is unchanged
from the completed two-hour work session.

This commit publishes a research artifact on the existing draft branch.
It does not promote the candidates into the verifier's flat Proposal layout,
change the protected source or certificate theorem, or claim final-solve
layout compliance or acceptance. The existing proof entry point is unchanged.
The report's no-push statement records the research session before this
subsequently authorized publication.

To inspect the packet, unzip it and start with `README.md`,
`INTEGRATION_GUIDE.md`, and `validation-summary.json`. The included
`prepare_overlay.py` selects hash-verified dependency closures for later
integration in the pinned project environment. It does not invoke Lean.

The constructions build on the existing cycle-q2 work of `fqlx` and the
shared Cech-de Rham machinery of `benediamond`. The new drafts and audits
were prepared with AI assistance for Alexander Burns.

---

**Two-hour work pass completed. The original protected certificate remains open.**

Work ran on 5 December 2026 from 11:06:57 a.m. New York time
(16:06:57 UTC) through 1:06:57 PM New York time (2026-12-05 18:06:57 UTC).
The elapsed work window was 7200 seconds, completing the requested
two-hour pass. The packet contains 71 new Lean source candidates and
nine passing exact-algebra check groups. This environment has no Lean
or Lake executable, so none of the new Lean files has been elaborated
or replayed by the kernel.

The source baseline is the draft [cycle-q2 PR 245](https://github.com/hodge-computer/sextics/pull/245),
pinned to `fqlx/sextics@1718dbc70e1d5388b0cef9c0b46bf190dc48ce91`.
The intended toolchain is Lean `v4.36.0`, with mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The last successful PR metadata refresh was at 17:20:02 UTC on the same
date and retained that head. Two final read-only refresh attempts at
17:55 UTC failed because the GitHub connector transport closed.
`source-state.json` preserves both the verified snapshot and that limit;
the packet makes no claim about subsequent remote changes.

## 1. Outcome and validation levels

The work develops concrete comparisons needed by the current geometric
route to `Submission.genericFrameKernel_ne_bot`. It retains the actual
moving marked correspondence, the original corrected test class, and the
native weighted residue normalization. It does not introduce an assumption
that a comparison exists and then use that assumption as a solution.

Three different levels of evidence are kept separate:

| Level | What is available | What it establishes |
|---|---|---|
| Exact executed algebra | `verify_bridge_identities.py` and its JSON output | Rational exterior identities, finite sign identities, complete finite Čech normalization cases, and literal grading calculations |
| Mathematical and source review | The new `.lean` candidates and accompanying notes | Explicit constructions and proof arguments that can be reviewed against pinned APIs |
| Lean elaboration and kernel replay | Not available in this environment | No new formal theorem or protected certificate has been certified |

The most consequential negative finding is precise: ordinary de Rham
purity does **not** automatically extend a class inside the Hodge
filtration needed by a sparse cup-product shortcut. A concrete local
counterexample is included. It invalidates that shortcut, not cycle-q2.

The main positive additions are an actual ordinary/derived Čech comparison
candidate with genuine off-support restriction zero, a native trace on
the shared cohomology object, and all-degree local pole reduction with a
genuine hypersurface residue differential. Further work supplies explicit
Milnor-fiber top forms, literal Kummer-chart descent, and a mathematical
Čech proof of the ambient degree-five vanishing. The generic test, the
source-specific nonzero cup trace, and the weighted realization of the
mixed component remain the critical requirements for the protected endpoint.

## 2. The protected target was retained

In the coordinate order `(X0,X1,X2,Y0,Y1,Y2)`, the fixed target is

\[
\begin{aligned}
F={}&X_0^6+X_1^6+X_2^6+Y_0^6+Y_1^6+Y_2^6\\
&+\tfrac12\bigl(X_0^3X_1Y_0Y_1+X_1^3X_2Y_1Y_2
  +X_2^3X_0Y_2Y_0\bigr),\\
A={}&X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2,\qquad q=2.
\end{aligned}
\]

A certificate still requires a nonzero homogeneous polynomial D with
`gcd(D,F)=1`, homogeneous polynomials Nᵢ of degree `deg D+7`, and a
polynomial Q satisfying the exact identity

\[
AD^2-2D\sum_iN_iF_i+
F\left(D\sum_i\partial_iN_i-\sum_iN_i\partial_iD\right)=F^3Q.
\]

There is no added denominator-degree bound, parity restriction, or
requirement that Q be zero. No witness `(D,N,Q)` is produced here. The
original polynomial target and its verification contract remain intact.

The weighted model obtained by `Y2=λX2`, `w=X2²` has equation

\[
X_0^6+X_1^6+Y_0^6+Y_1^6+(1+\lambda^6)w^3+
\tfrac12\bigl(X_0^3X_1Y_0Y_1+\lambda X_1^3Y_1w
 +\lambda X_0Y_0w^2\bigr)=0.
\]

Its linear and quadratic terms in w are present throughout the trace
calculation. A cyclic-cover formula for `w³+H` cannot be substituted for
this equation without an additional coordinate and normalization argument.

## 3. The exact shared endpoint

The existing `SupportedFrame.lean` uses a proper parameter curve C, a
proper threefold T, an affine open U in T, and a correspondence class

\[
\gamma\in H^4_{\mathrm{dR}}(C\times T/K).
\]

Its `DetectedClass` interface asks for zero restriction to `C×U`, a test
class `ω∈H³_dR(T)`, a K-linear trace `τ:H⁶_dR(T)→K`, a nonzero pushforward

\[
\alpha=\operatorname{pr}_{C*}
  (\gamma\smile\operatorname{pr}_T^*\omega)
  \in H^1_{\mathrm{dR}}(C/K),
\]

and a lift of the actual `(1,3)` Künneth component of γ to the weighted
residue symbol space. Its existing extraction theorem then gives a
nonzero kernel vector.

This is why changing cohomology models casually is dangerous. The old
marked class is a supported morphism in a derived category of additive
sheaves. The endpoint uses the shared, cover-independent, K-linear
`H_dR`. Both the object and its restriction map must be identified.
The new comparison files address those actual definitions.

## 4. Coefficients, totalization signs, and the derived comparison

### 4.1 The canonical affine coefficient map

The pinned source already proves that the ordinary-to-intrinsic section
map `toSheaf` is bijective on every affine open. It also proves the
exterior differential formula on exact symbols

\[
d(a\,db_1\wedge\cdots\wedge db_p)
 =da\wedge db_1\wedge\cdots\wedge db_p.
\]

The new comparison uses those facts directly. Exact symbols with arbitrary
coefficients span the ordinary exterior module. This is enough to compare
the differentials as additive maps; the exterior derivative is not linear
over the section ring, so an ordinary section-ring-linear extensionality
argument would be inappropriate.

The result is a candidate identification on every affine intersection,
without choosing a cotangent frame there. It commutes with the actual
restriction maps and the actual exterior derivatives. It also identifies
the ordinary exterior product with the product transported through that
canonical coefficient map. It does not declare equality with an unspecified
pre-existing sheaf cup product.

### 4.2 Two independent signs

Write p for form degree and q for Čech degree. The old finite complex uses

\[
D_{\mathrm{old}}=\delta+(-1)^q d,
\]

whereas the shared totalization uses

\[
D_{\mathrm{shared}}=d+(-1)^p\delta.
\]

They are conjugate by multiplication by `(-1)^(pq)` on each bidegree.
This also transforms the old product sign into the shared
Alexander–Whitney sign `(-1)^(q₁p₂)`.

The actual Mathlib Hom complex of the free-open Čech resolution introduces
a second sign:

\[
t_q=(-1)^{q(q+1)/2},\qquad
(t_0,t_1,t_2,t_3,t_4,t_5)=(1,-1,-1,1,1,-1).
\]

The relevant recurrence is `t_(q+1)=(-1)^(q+1)t_q`. The verifier checks
the identities over their complete parity periods. The candidate Lean
bridge uses the actual free-open resolution, including all tuples and
repeated indices, rather than an abstract bicomplex with a presumed
comparison property.

There is also a native top-connecting sign in the existing four-open
code: the ordered degree-three Čech class is the negative of the native
iterated Mayer–Vietoris connecting class. This is tracked separately;
the coefficient trace comparison alone does not justify ignoring it.

### 4.3 The ordinary/derived comparison

The candidate construction takes one bounded-below injective resolution
of the actual intrinsic de Rham complex. Existing affine Ext-acyclicity
then makes the section comparison a quasi-isomorphism on all affine
intersections simultaneously. Finite tuple coproducts reduce to these
same affine statements.

A separate explicit null-homotopy argument treats Hom complexes from the
bounded-above free-open resolution. This supplies the global Leray step.
The original augmentation is retained, and naturality is expressed using
its actual derived roof. The new cochain and quotient comparisons then
connect shared `H_dR` to this native derived group.

`GeometricMarkedOrdinarySharedClass.lean` defines the ordinary class by
applying the inverse comparison to the **forgotten image of the same
original supported Γ**. It does not substitute the seed curve or the
affine pair example. Its theorem `globalClass_toDerived` records that
identity exactly. The completed source candidate
`globalClass_restrict_eq_zero` transports the original `forget_off`
statement to the actual shared pullback. Its open comparison uses the
same free-open resolution on an arbitrary ambient open, not only on the
whole space. The product restriction in `KProdHom.ofRestrictRight` is
literally the inclusion of the preimage open, so its support condition
needs no additional product isomorphism.

`GeometricOriginalSharedClassWitness.lean` unpacks the original moving
witness once, retains the same parameter curve, maps, marked support,
and Γ, and chooses the existing native weighted frame patch inside the
original avoidance neighborhood. It constructs exactly the ordinary
class and vanishing fields required by `SupportedFrame`. Supported
nonvanishing is retained as source data, but is not used to infer
ordinary nonvanishing.

The ordinary/derived comparison is an additive equivalence. No scalar or
cup-product compatibility in the old derived target is silently assumed.
The new trace below is independently K-linear on the shared ordinary model.

### 4.4 The fixed test and the generic family are distinct

`GeometricOriginalTestShared.lean` transports the unchanged corrected
test on `IncidenceFiber 57` over ℂ into the actual shared `H_dR³`.
It retains both the negative vertex three-form and the original two-form
edges. A putative shared primitive is transported back and evaluated on
increasing faces, where it would contradict the existing finite
nonboundary theorem. This yields a source candidate for nonvanishing
in the fixed fibre's shared cohomology.

That result does not supply a class on `genericAmbient` over the generic
coefficient field K. The scheme isomorphism `genericHodgeIso` identifies
two models of that generic fibre; it is not a map from the fixed fibre.

The source already spreads the relevant local vertices, edges, and
derivations over a coefficient neighborhood. The new
`GeometricFamilyTriangleContraction.lean` derives the actual moving
`familyEdge_triangle` identity from the source's normalized velocity
triangle and Bézout residue change. It introduces no triangle-cocycle
premise. The subsequent `sexticEdge_triangle` retains the time
differential by working over `SexticRing`, instead of differentiating
relative to the larger incidence `ParameterAlgebra`. Its conormal
relation is proved from the actual moving equation.
`GeometricRelativeCoefficientBaseChange.lean` now supplies the ordinary
form map across a change of coefficient rings, its compatibility with
the actual exterior differential, and its composition law. It transports
the triangle identity after an explicit compatible ring square is supplied.
It also identifies the original ordinary `cup22` with the shared exterior
product and proves its compatibility with that coefficient map. This
local product identity does not identify the old derived global cup.
Realization of these local rings and coefficient maps on the actual
generic cover, a global generic cocycle, and a class-level specialization
or direct pole comparison are still needed before this becomes the
generic test required by `DetectedClass`.

## 5. A supported class can have zero ordinary image

The new local pair construction uses the genuine affine opens `D(r)`,
`D(s)`, and X. Its increasing triple component is

\[
A_{013}=\frac{dr}{r}\wedge\frac{ds}{s}.
\]

This defines a supported cocycle. Its ordinary Čech class is
zero: an explicit degree-three primitive has its only increasing pair
component

\[
\beta_{01}=\frac{dr}{r}\wedge\frac{ds}{s}.
\]

The verifier checks every one of the 27 triple identities and 81
quadruple identities in this three-open model. It also retains the
nonzero primitive on the support complement. Nonzero as a differential
form is not a proof of nonzero support cohomology; the executable check
makes no such inference.

For the shared mapping-fiber convention

\[
d(a,b)=(da,\varphi(a)-db),
\]

the supported class `(dβ,0)` equals **minus** the connecting class of
`φβ`. This sign is recorded in `MappingFiberPrimitive.lean`.

This example rules out another shortcut: nonzero supported local data
does not by itself prove that the ordinary global class, its mixed
component, or its cup trace is nonzero.

The old local supported Γ is defined using two Ext connecting maps.
Their identification with this explicit shared pair also has a sign to
check: pinned Mathlib defines the mapping-cone triangle boundary using
the negative of its first projection, and the original Mayer–Vietoris
map uses `(left,−right)`. The separate `LOCAL_GYSIN_SIGN_AUDIT.md` tracks
these conventions. The actual supported comparison is not yet constructed,
so the packet does not assert a final sign equality for old Γ. Its ordinary
class is transported by the exact additive equivalence and is unaffected
by that unresolved local representative calculation.

## 6. The native trace on the actual shared group

The existing native trace is a concrete coefficient functional. In the
finite cubic basis `1,w,w²`, it extracts the coefficient of w², maps that
coefficient to the Laurent ring, and reads the Laurent coefficient
`(-1,-1,-1)`.

The new files retain this formula and prove a source-level construction
of its K-linearity on ordinary shared forms. The actual canonical volume
is used: multiplication by that volume is a linear equivalence before
the intrinsic sheaf map is applied. Bijectivity follows from the two
existing affine coefficient equivalences, not from an arbitrarily
chosen generator of top cohomology.

The candidate `nativeSectionTraceLinear_apply` identifies this shared
functional with the old native `sectionTrace` after the exact `toSheaf`
map. This transports the existing proof that the trace kills exterior
derivatives. The four native face-cancellation theorems transport too,
including the face using chart one and its orientation sign.

Reading the ordered 0123 component therefore gives a functional on the
actual full tuple Čech complex that kills both incoming differentials
to bidegree `(3,3)`. It descends to a K-linear trace on the actual
cover-independent `H_dR T 6` required by `DetectedClass`.

The normalization candidate starts with the original native normalized
top form. It places `4!` times that form on the identity tuple and applies
the existing alternating projector, which divides by `4!`. The resulting
cochain's ordered 0123 value is the original normalized top form with
trace a. Its closure follows because on a
threefold with a four-open cover the alternating total degree-seven
complex is zero. This gives a candidate class satisfying

\[
\tau(\mathrm{normalizedClass}(a))=a.
\]

The exact verifier independently checks all 256 four-tuples and all
1,024 five-tuple coboundary equations for this normalization. Finally,
the candidate is transported to the original generic ambient using the
actual coefficient-preserving `genericHodgeIso` and shared pullback
functoriality.

### The cubic coefficients cannot be dropped

For

\[
f(w)=w^3+c_2w^2+c_1w+c_0,\qquad
p(w)=a_0+a_1w+a_2w^2,
\]

write `top` for the coefficient of w² after reduction modulo f. The
verified horizontal identity is

\[
\operatorname{top}\bigl(f' Dp-(Df)\partial_wp\bigr)
=D\bigl(3a_0-c_2a_1+(c_2^2-2c_1)a_2\bigr),
\]

where D differentiates the coefficient functions while w is the formal
polynomial variable. The root-motion correction is explicit in the
left side. On the generic separable cubic field the companion-matrix
calculation also verifies

\[
\operatorname{Tr}\bigl(p(w)/f'(w)\bigr)=a_2.
\]

The native trace construction itself uses the globally regular residue
volume and does not divide by f′ everywhere on the threefold. The finite
étale formula is an independent normalization check on the locus where
that division makes sense.

## 7. The filtered-purity obstruction

Take `R=K[t,x,y,z]` and support `Z=(x,y,z)`. In top local cohomology,
Laurent monomials strictly negative in all three normal variables form
the surviving quotient basis. Put

\[
\eta=\frac{dx}{xyz},\qquad
\omega=d\eta=
\frac{dx\wedge dy}{xy^2z}+\frac{dx\wedge dz}{xyz^2}.
\]

Both terms of ω survive in `H³_Z(Ω²)`, so ω is nonzero there. Its
differential is zero. In the stupid filtration `F²Ω•`, however, the
degree-one primitive η is absent. The remaining incoming Čech boundary
cannot produce these strictly negative monomials. Thus

\[
H^5_Z(F^2\Omega^\bullet)\ne0.
\]

In full de Rham cohomology the same element is exact, so this is fully
consistent with ordinary purity below degree six. The mistake would be
to use ordinary purity to assert filtered extension across a
codimension-three residual set.

The original test has both a `(2,1)` edge and a `(3,0)` correction. With
arbitrary degree-four γ, the top component of its cup is

\[
(\gamma\smile\omega)_{4,3}
=\gamma_{2,2}\wedge\omega_{2,1}
 -\gamma_{1,3}\wedge\omega_{3,0}.
\]

There can also be lower-form-degree components. The new unfiltered cup
formulas display all five possible summands on the smooth four-dimensional
product, in `(4,3)`, `(3,4)`, and `(2,5)`. They impose a filtration
hypothesis only on the test; the ambient dimension removes form degrees
above four. Only after
an actual `F²` representative of γ is available does the sparse product
reduce to the single `(2,2)×(2,1)` term. The sparse-cup theorem is therefore
explicitly conditional on that filtration hypothesis.

There is a legitimate alternative to filtered purity. The original
`unique_extension` and `exists_unique_normalized` theorems give uniqueness
of the **unfiltered** supported extension across the boundary.
`GeometricMarkedExtensionUniqueness.lean` exposes their exact equality
corollaries. A genuine proper-cycle/Gysin construction whose restriction
agrees with Γ in the same native supported derived group on the original
smooth open would equal Γ globally. Agreement only after forgetting
support would not suffice. If that construction
has a filtered representative, it would establish the needed filtration
property by a different argument. No such proper-cycle construction is
claimed here.

## 8. The remaining global cup-trace theorem

The note `gysin-trace-route.md` spells out a route that does not assume
filtered extension for free. First use a genuine Gysin projection
formula for the actual moving surface correspondence. On the surface,
the three-form correction pulls back to zero by dimension. The marked
specialization of the remaining two-form edge has the ordered contraction
already computed in the project. The local source theorem uses a cleared
Gysin numerator on those specialized charts; identifying it with the
normalized generic family residue remains part of the comparison.

This needs a global family trace, compatible with the marked specialization
and with the shared Künneth pushforward. It must yield a regular one-form
β on the actual complete parameter curve C, together with

\[
\operatorname{pr}_{C*}
 (\gamma\smile\operatorname{pr}_T^*\omega)
 =\operatorname{class}_{\mathrm{dR}}(\beta).
\]

The nonzero marked seed trace would then show β is nonzero, and the
existing injectivity theorem for regular one-forms on a smooth proper
curve would show the de Rham class is nonzero.

A nonzero form on an affine overlap is insufficient: `dt` on an affine
line is nonzero but exact. Likewise, a form on an open part of C needs
an extension/regularity argument before that proper-curve injectivity
can be applied. This global comparison, including the singular boundary
of the closed correspondence if necessary, is not proved in this packet.

## 9. Local poles and the actual residue module

The all-degree pole-reduction candidate extends the existing Cartan
argument to every form degree. At positive pole order, the relevant
Euler eigenvalue is invertible in characteristic zero; the restriction
to form degrees below codimension is not needed for the reduction step
itself. Closed classes can therefore be reduced to simultaneous simple
normal poles, and a relative primitive version handles boundaries.

The packet then distinguishes two objects that are easy to conflate:
the support-local quotient of forms with simultaneous simple poles, and
the usual logarithmic forms before taking that support quotient. Its
`localLogarithmicSubmodule` is the former. Its coefficients are in the
actual quotient ring `A/(t₁,…,t_c)`.

The normal Koszul kernel forces every surviving exterior wedge to contain
all ordered normal differentials. Deleting those normal factors leaves
the tangent factors. The tangent derivations descend to the actual
quotient ring, and their dual maps establish a genuine Kähler basis
there. This produces an actual module comparison with

\[
\Omega^{p}_{(A/(t))/K},
\]

not a formally named substitute. For a hypersurface, the candidate also
proves the differential identity

\[
\operatorname{Res}(dx)=-d\operatorname{Res}(x),\qquad
\operatorname{Res}(dt/t\wedge\eta)=\eta\bmod t.
\]

These are local, unfiltered constructions. Their primitive reduction may
use lower form degrees, so they do not repair the filtered-purity shortcut.
Globalizing the residue map and proving its surjectivity on the actual
weighted projective geometry remain separate obligations.

The unit-transition work is now concrete at the local quotient level.
`HypersurfaceUnitChange.lean` proves that replacing t by u·t, for a unit
u, changes `dlog(t)` only by the regular form `dlog(u)`, which is zero
in the actual support quotient. `NormalUnitLocalizationTransport.lean`
constructs the canonical maps between the separately presented
localizations, proves overlap naturality, descends them to support-local
forms, and compares their differentials. For a hypersurface it transports
the actual logarithmic generator exactly. The passage from these maps to
the global shared support complex remains to be assembled.

`AllOrderWeightedSharedPoleReduction.lean` also promotes the source's
all-order scalar correction to an actual shared exterior boundary.
The normalized pole is the derivative of an explicit three-form plus a
simple normal-pole term. The latter's hypersurface coefficient is exactly
the source's `normalizedFiberResidue`. This supplies the local
normalization comparison for all pole orders; it does not assert the
global residue map.

The final note `localized-pole-primitive.md` gives an explicit mathematical
localization of that primitive. If `n=∂₀f`, `N=n⁻¹∂₀`, and
`P₀=P`, `P_(j+1)=n∂₀P_j−(2j+1)P_j∂₀n`, then for k≥1 the same source
correction is

\[
C_k=-\frac{\sum_{j=0}^{k-1}(k-1-j)!\,f^j n^{2(k-1-j)}P_j}
 {f^k n^{2k-1}}.
\]

Consequently the actual primitive `C_k dx₁∧dx₂∧dx₃` belongs to
`A[(fn)⁻¹]`. The all-k telescoping proof gives the exterior-boundary
identity there, without passing to the function field. Its Lean
localization/derivation binding is not supplied. The simple residue
coefficient remains in `A[n⁻¹]`, where reduction modulo f makes sense;
one must not reduce the ring already inverting f modulo f.

## 10. A concrete global residue route and its normalization

### 10.1 The ambient vanishing has an explicit cochain proof

The weighted vertex must be treated explicitly. Removing it from
`P(1,1,1,1,2)` gives the total space of `O(2)` over `P³`, which is smooth.
The sextic T avoids the vertex because the coefficient of w³ is a unit.
A global residue route combines the residue exact sequence on this
smooth ambient space with its degree-five de Rham vanishing.

`projective-ambient-vanishing.md` now supplies a direct mathematical
proof of that vanishing. A global vertical Euler contraction kills every
positive fiber weight on `Tot O(2)`. Weight zero is the ordinary Čech
complex of `P³`. Coordinate Euler contractions then kill every nonzero
torus character there. On an intersection of q+1 standard opens, the
remaining zero-character p-forms are the exterior powers of q logarithmic
coordinate differentials, so `p≤q≤3`.

Total degree five has only the `(2,3)` component. In the ordered logarithmic
basis its incoming differential and an explicit right inverse are

\[
\delta=\begin{pmatrix}-1&0&0&1\\0&1&0&-1\\0&0&-1&1\end{pmatrix},
\qquad
R=\begin{pmatrix}-1&0&0\\0&1&0\\0&0&-1\\0&0&0\end{pmatrix},
\qquad \delta R=I_3.
\]

The verifier constructs all these restriction matrices from the actual
log-coordinate transition formula and checks the identity exactly. Thus
the ambient vanishing has a complete mathematical cochain argument and
an executed finite coefficient calculation. Its scheme/chart/weight
bindings to shared Lean `H_dR` remain unimplemented.

### 10.2 The Milnor slice and its vertex preimage

For the complement, the affine slice `M={F=1}` supplies a sixfold cover
after deleting the finite étale degree-three subscheme over the weighted
vertex. These are three geometric points, not necessarily three K-rational
points. The action is free on the complement because a weight-one
coordinate is nonzero. Its projective
descent group `μ6` is separate from the physical order-three symmetry;
neither averaging nor trace is allowed to erase the physical character.

The data for low-purity removal are concrete. With
`J=(x₀,x₁,x₂,x₃)` on M, the weighted Euler identity gives

\[
1=\frac{w}{3}F_w+\frac16\sum_{i=0}^3x_iF_{x_i}.
\]

Thus `F_w` is a unit modulo J, so the whole vertex preimage lies in
`D(F_w)`. On that open the four `dx_i` give the actual implicit-function
Kähler basis. The monic cubic presentation in w is free over
`K[x₀,x₁,x₂,x₃]`, so these four coordinates form a regular sequence;
localization preserves it. The existing low-purity engine would give
the vanishing of support groups in degrees four and five, hence the
required `H⁴(M)≃H⁴(M\Z)`, after these specific hypotheses are bound.
The packet identifies these bindings but does not present a compiled
removal theorem.

The new affine Milnor-fiber candidate proves that ordinary top forms on
M are polynomial multiples of the actual normalized Euler-contracted
volume. If

\[
\Omega=\iota_E(dz_0\wedge\cdots\wedge dz_4),\qquad E(F)=6F,
\]

then the chosen slice volume is `Ω|M/6`. A homogeneous numerator P of
weight `6k` descends as

\[
\frac{P\Omega}{6F^{k+1}}.
\]

The existing normalized pole symbols multiply their unnormalized residue
by `k!`. Hence the corresponding symbol numerator is

\[
\frac{P}{6k!}.
\]

This scalar is nonzero, but it matters for an exact scalar-trace comparison.
The physical volume character is 2 modulo 3, so invariant forms require
numerator character 1. This character projection requires that the physical
action preserve F; weighted homogeneity alone does not imply that
invariance. The literal protected equation passes the separate character
check. The complete Fermat Jacobian monomial enumeration
gives character counts `(35,33,35)` at weights 6 and 12, hence the familiar
`33+33=66` invariant symbols. That finite enumeration does not establish
the missing generic global residue theorem.

### 10.3 Literal Kummer-chart descent

On the weight-one chart `x_i≠0`, write the projective complement ring as
`R_i=K[y_1,y_2,y_3,v_i][1/f_i]`. The corresponding Milnor chart is

\[
S_i=R_i[s_i]/(s_i^6-f_i^{-1}).
\]

The new Kummer candidates prove étaleness of this actual algebra using
an explicit Bézout identity, construct its power basis, and define the
actual deck action `s_i↦ζ₆s_i`. Étale differential base change then
identifies the invariant **ordinary forms** with `Ωᵖ(R_i)`, commuting
with the actual de Rham differential. Root-rescaling maps on overlaps
are constructed and compared on actual differential forms.

The accompanying `KUMMER_CECH_DESCENT.md` describes the inverse geometric
chart maps, their overlaps, the invariant Čech cochain inverse, and the
averaging argument on cohomology. The literal algebra and termwise maps
are source candidates; their identification with the actual scheme
section rings and the assembled shared cohomology comparison are not
yet Lean theorems.

The route still needs actual global residue/excision maps, formal
bindings for the ambient vanishing and vertex removal, assembled finite
étale cohomological descent, and compatibility with the project's actual
pole realization. The detailed audit distinguishes these requirements
from the completed mathematical and local coefficient arguments.

### 10.4 The normalization factors belong to different maps

The source audit `weighted_frame/SOURCE_NORMALIZATION_AUDIT.md` reads the
actual definitions and transfer theorems at the pinned revision. It keeps
the following factors distinct:

| Map or convention | Exact factor and meaning |
|---|---|
| Literal numerator substitution | `A(Y₂=λX₂)=λB`, where `B=x₀²x₁²y₀²y₁²w²`; the fixed weighted frame numerator is B |
| Normalized pole symbol | The index-k symbol has residue `k!` times the unnormalized pole residue; the protected index is k=2 |
| Monic equation | For `F_actual=L F_monic`, the source proves `monic density=L³·actual weighted density`; primitives transfer back with `L⁻³` |
| Original-to-weighted density | The source proves `protected density=λ·weighted density`, including both normal jets |
| Square-coordinate transfer | With `u=X₂`, the vector transfer is `(λa₂/(2u), λa₀, λa₁, λ²a₂/(2u))`; its divergence is λ times the relative divergence |
| Milnor slice volume | `ω_M=Ω/6`, so a weight-6k polynomial piece corresponds to normalized symbol numerator `P/(6k!)` |

For the literal pencil, `L=1+λ⁶`. The existing source proves that the
relative spatial derivations kill L, which justifies the primitive
rescaling. Its divergence identity includes derivatives of λ and `1/(2u)`;
those terms cancel in the transfer. An independent form comparison must
also fix its wedge order: for the displayed affine coordinates,
`du∧dy₀∧dy₁∧dv = -(1/2)dλ∧dy₀∧dy₁∧dw`.
The executed polynomial substitution check does not by itself prove this
differential-form normalization or identify the global residue map.

### 10.5 Physical averaging needs less than total test invariance

A final source audit found actual physical invariance of the fixed test
in `H¹(Ω²)`, with a two-form vertex correction v satisfying
`g*η−η=δv`. It did not find invariance of the full corrected test
`y=(−V,η)`. The distinction is concrete:

\[
g^*y-y-Dv=(V-g^*V-dv,0).
\]

Closedness makes the remaining vertex three-forms glue to a global closed
three-form θ. For an order-three generator, the exact averaging formula is

\[
\operatorname{Av}(y)-y
=D\left(\frac{2v+g^*v}{3}\right)
 +\frac{2\theta+g^*\theta}{3}.
\]

Pullback of the last term to a smooth surface over the same field is zero.
Thus a genuine global Gysin projection formula for the same original Γ
would preserve its cup detector when the test is averaged, without proving
total invariance of the original test. No invariance of Γ is needed for
this step. Averaging γ or its mixed tensor additionally requires the
actual equivariance of the trace/pushforward.

`cech_transport/PhysicalAverageDetectorNote.md` proves this argument and
identifies the exact pinned edge-gauge theorem. Its available source is
still the fixed fibre over ℂ; the generic edge-gauge identity remains to
be established. A singular surface need not have vanishing Ω³, and
vanishing only on the smooth marked open does not treat the boundary.
A suitable smooth proper model must be compared with the original Γ,
or a global projection theorem must already handle that boundary.

## 11. The weaker tensor extraction target

The new extraction theorem reduces the amount of global residue theory
logically required. Let E be the 66-symbol space, let R be the actual
rational de Rham quotient, and let `realize:E→R`. It is sufficient to
construct one tensor

\[
v\in H^1_{\mathrm{dR}}(C)\otimes E
\]

with two exact comparisons. Its rational realization must equal the
realized mixed `(1,3)` component of γ, and its scalar contraction must
equal the same nonzero geometric cup trace α. Support then forces
`(id⊗realize)v=0`, while the scalar contraction proves `v≠0`.
The existing tensor-kernel extraction yields `ker(realize)≠0`.

This uses no injectivity of restriction to the function field. It also
does not identify arbitrary polynomial pole symbols with global
cohomology automatically. The two comparison equations are stated openly
in `SupportedTensorExtraction.lean` and have not been supplied as axioms.
`MarkedSupportedTensorExtraction.lean` binds that criterion directly to
the ordinary class constructed from the original Γ and its actual support
vanishing. It removes the need to supply those two facts again; it does
not remove the remaining tensor-realization or detector equations.

## 12. Reproduction and source references

The independently executable work is:

```sh
python verify_bridge_identities.py --output bridge-verification.json
python audit_and_package.py --audit-only
```

The exact verifier completed successfully with nine check groups. The
source handoff contains 71 new Lean candidates, an acyclic new-module
import graph, and 14 pinned direct upstream Proposal imports. There are
no basename collisions with the 905 Lean modules in the pinned cycle-q2
source inventory. `validation-summary.json` records the scope and exact
script/result hashes. The script was unchanged after the successful run.

The first command uses SymPy with exact rational arithmetic. The second checks
new source for admissions, explicit disabling of automatic implicit
variables, duplicate module basenames, import cycles,
and unpinned direct upstream imports, and generates the dependency order.
Neither command invokes Lean. The archive manifest records exact bytes
and SHA-256 for every delivered file.

`INTEGRATION_GUIDE.md` gives the small replay entry points and their actual
dependency-closure sizes. The helper successfully prepared the seven
new modules needed for `SupportedTensorExtraction` together with
`GeometricSharedTraceNormalization`, verifying their manifest hashes.
This was selection preparation only, with no invocation of Lean.

To elaborate the candidates, use the pinned project and mathlib versions,
place selected files under their `Proposal.<filename-stem>` paths, and
check their new dependencies in the topological order. Provide the actual
upstream `FptGysinAlg` module; only its generic algebra is used. Preserve
the cycle-q2 equation and its original target. No whole-project build,
repository push, or external publication was performed during this work.

Primary pinned sources for the claims about the project:

- [Protected solution endpoint](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/Solution.lean).
- [Shared detected-class extraction](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/SupportedFrame.lean).
- [Original marked numerator and seed trace](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricMarkedGysinNumerator.lean).
- [Actual affine coefficient and torus computations](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricAffineExteriorAcyclicity.lean).
- [Original local Gysin and canonical trace](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricLocalGysinProjection.lean).
- [Original corrected test class](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricLiteralThreefoldUnfilteredCech.lean).
- [Generic monic cubic trace](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricHodgeTwistTorus.lean).
- [Protected weighted numerator and grading](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricUniversalJacobianFrames.lean).
- [Original-to-weighted density identity](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricGenericWeightedSource.lean).
- [Actual divergence transfer](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricGenericWeightedDivergence.lean).
- [Monic-density and primitive normalization](https://github.com/fqlx/sextics/blob/1718dbc70e1d5388b0cef9c0b46bf190dc48ce91/data/cycle-q2/GeometricUniversalWeightedClosure.lean).

The candidate files, exact checks, and explicit counterexample are the new
deliverables. The source references identify the existing inputs; they
are not a claim that the new candidates have passed the kernel.
