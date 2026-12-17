# A guide to the certificate library

Start with the [formal contract](README.md), then choose the construction whose hypotheses match your `(F, q, A)`. The library supplies reusable theorems; the accepted applications show how to discharge their geometric, algebraic and target-specific hypotheses. A similar-looking equation alone does not establish those hypotheses.

This is the current account of the available techniques. Each instance’s `why.md` retains the perspective just before its solution; its `solution.md` explains the proof and credits its sources.

## Assemble and transport certificates

| Task | Import and entry point | Obligations retained |
| --- | --- | --- |
| Check an explicit tuple | [`Constructions.Explicit.Basic`](lean/HodgeComputer/Constructions/Explicit/Basic.lean): `Verify.of_normalized` | Both normalized differential identities, exact integer degree balance, nonzero homogeneous `F` and `D`, source homogeneity, and coprimality. `Q` may be nonzero. |
| Prove denominator legality on a fiber | The same module: `relPrime_of_chart_specialization`, `relPrime_of_line_specialization` | A chart (or affine line specialization `lineEval`) with a left inverse, unit leading coefficient of the hypersurface **before** specialization, and a coprime specialized pair. |
| Add certificates | [`CertificateOperations`](lean/HodgeComputer/CertificateOperations.lean): `Verify.add`, `HasCertificate.add` | The same hypersurface and pole parameter. Denominators and quotient remainders may differ; the theorem constructs their product denominator. |
| Apply a sign involution | [`CoordinateChanges`](lean/HodgeComputer/CoordinateChanges.lean): `Verify.sign_change` | Each coordinate multiplier squares to one. The theorem transforms the field components as well as `F`, `A`, `D` and `Q`. |
| Reorder coordinates | The same module: `HasCertificate.rename` | An equivalence of the variable indices. This works in every ambient dimension. |
| Rescale a denominator and its numerator together | [`HodgeTestbed.Algebra`](lean/HodgeTestbed/Algebra.lean): `Equations.scale` | The quotient scales by the square of the multiplier. Legality and grading of the new denominator are separate obligations. |
| Clear a rational substitution homogeneously | [`RationalFields.CommonDenominatorSubstitution`](lean/HodgeComputer/Constructions/RationalFields/CommonDenominatorSubstitution.lean): `cleared_homogeneous`, `map_cleared`, `not_dvd_cleared` | A total-degree bound and equally homogeneous coordinate numerators and common denominator. Legality follows from the displayed prime pullback test, without assuming rational denominators are nonzero beforehand. |
| Transport contraction with the Piola current | [`ResidueCalculus.Piola`](lean/HodgeComputer/Constructions/ResidueCalculus/Piola.lean): `ResidueCalculus.piola_contraction` | An inverse coordinate matrix and its chain rule, for an arbitrary finite coordinate set. Together with `piola_divergence`, this transports both normalized current equations; the application supplies its chart and source. |

The accepted [`holdout-q2`](../data/holdout-q2/solution.md) and [`quadric-contact-broken`](../data/quadric-contact-broken/solution.md) proofs use the bounded homogeneous-clearing constructor for their parameter substitutions. Their specialized evaluation and good-specialization interfaces remain in the application files. The Piola contraction identity supplies the normal term of [`residue_piola_pullback`](lean/HodgeComputer/Constructions/ResidueCalculus/ResiduePiolaPullback.lean), used by the accepted residue-transport constructions.

The 41 displayed strict witnesses use [`Verify.of_sextic_evaluation`](lean/HodgeComputer/Constructions/Explicit/Sextic.lean). Supply a point where the denominator is nonzero, a line with a surviving leading term and coprime restrictions, the scaling identities, and the two differential identities at arbitrary points. Each application still proves `Submission.witness` for the exact displayed tuple. See [`block-q2`](../data/block-q2/solution.md) ([`Solution.lean`](../data/block-q2/Solution.lean)) for direct evaluation and [`m3-coupled`](../data/m3-coupled/solution.md) ([`Solution.lean`](../data/m3-coupled/Solution.lean)) for a tangency argument that avoids expanding the full divergence identity. Their contact, cofactor and norm interpretations are developed in [Chapter 2](../docs/02-explicit-constructions.md); a checked individual tuple is not a general existence theorem for that interpretation.

## Construct primitives and clear them

| Construction | Library | What remains with an application |
| --- | --- | --- |
| Residue calculus, polynomial normals, finite trace, and homogeneous clearing | [ResidueCalculus](lean/HodgeComputer/Constructions/ResidueCalculus/README.md) | Hypersurface-independent differential calculus, Piola pullback, finite-extension trace descent, legal denominator clearing, and homogeneous certificate extraction (`hasCertificate_of_normalized`). |
| Fermat cover and moving conic (split & paired couplings) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md), especially `FermatCover.certificate_of_source_pair` | A `ConicSeed c`, the quotient-source identity, its normal derivative identity, and a trace-zero correction. Supports both `Coupling.split` and `Coupling.paired`. |
| Lift an incidence seed and integrate on a polynomial curve | [PolynomialCurves](lean/HodgeComputer/Constructions/PolynomialCurves/README.md) | A nonsingular incidence seed, finite extension, dominance, polynomial normal and exact source transport. |
| Contract two supplied elliptic companion primitives | [EllipticCompanions](lean/HodgeComputer/Constructions/EllipticCompanions/README.md), `CrossedElliptic.product_divergence` | The companion equations and scalar primitives, independence, embeddings and physical closure. The elliptic curve here is the Fermat cubic. |
| Integrate a third-order pole along a polynomial family | [HigherResidues](lean/HodgeComputer/Constructions/HigherResidues/README.md) | The polynomial family, actual numerator/determinant jets, finite descent and certificate closure. |
| Construct a contact field over a finite algebra | [FiniteAlgebra](lean/HodgeComputer/Constructions/FiniteAlgebra/README.md) | The contact line, finite algebra, source-span calculation, specialization and denominator checks. |
| Correct a cubic-surface field from pole one to pole two | [CubicSurfaces](lean/HodgeComputer/Constructions/CubicSurfaces/README.md), `Q2Reduction.q2_equations` | A homogeneous cubic, a Jacobian representation of the source and a strict primitive for the resulting divergence. |
| Correct and homogenize a rational field | [RationalFields](lean/HodgeComputer/Constructions/RationalFields/README.md) | Commuting derivations, a normal field and primitive, actual chart rules, and the Euler degree condition. |
| Analyze rational 1-form traces from a quadratic cover | [QuadraticCovers](lean/HodgeComputer/Constructions/QuadraticCovers/README.md) | Cover polynomial, nondegeneracy coprimalities, local residue evaluations, and target transport. Supplies `PairAlg` / `syl5` Euler traces, Hensel `quadRootSeries` and Laurent jet calculus (`HasValGe`, `ValLead`, `ValDual`), 4×4 Schur complement, `remDeg4`/`interp4`, and functorial `mapRatFunc` residues. |
| Prove cohomological nonvanishing via algebraic Čech–de Rham cohomology | [CechDeRham](lean/HodgeComputer/Constructions/CechDeRham/README.md) | Separated schemes over a characteristic-zero field admitting finite affine covers, permutable regular sequences for purity loci, explicit supported cocycles, and application-specific residue/Griffiths binding. Supplies `H_dR`, `H_dR_cup`, `H_dR_support`, local and product purity (`H_dR_support_vanish_prod`), scheme Künneth (`H_dR_kunnethEquiv`), and dual-functional extraction (`exists_ker_ne_zero_of_tensor_vanish`). |
| Solve twisted divergence on even double octics and pull back via squared Jacobians | [DoubleOctic](lean/HodgeComputer/Constructions/DoubleOctic/README.md), especially `DoubleOctic.Octic.first`, `DoubleOctic.Lift.of_chart`, and `DoubleOctic.Tower.embed` | A prime homogeneous sextic \(F\), a regular chart \(U=(F,\lambda,p_0,\ldots,p_3)\) at \((F)\) with invertible Jacobian \(j\) satisfying \(j^2=H+Fr_0\) and \(Ar_0+2G=Fs_0\) for a \(\beta\)-even octic \(H\) and \(\beta\)-odd octic \(G\) over \(\mathbb C(\lambda)\), and an open-set test point. |
| Separate six-factor Koszul supertraces from exact parameter derivatives | [KoszulTrace](lean/HodgeComputer/Constructions/KoszulTrace/README.md), especially `KoszulTrace.KoszulMatrix.supertrace_six` and `KoszulTrace.GradedNonexact.separate6` | A five-variable polynomial \(f\), an ideal \(I\) containing \(\partial_i f\) with radical equal to the origin, a transcendence-degree-one derivation \(d\) on \(L/K\), and a six-entry split-quadratic presentation \(q(Y)=f\) whose \(6\times 6\) Jacobian determinant lies outside \(I\cdot L[x_0,\ldots,x_4]\). |

General-purpose residue calculus, polynomial normals (`PolynomialNormal`), finite-extension trace descent (`FiniteTrace`), legal denominator clearing (`ResidueClearing`, `FiniteResidueClearing`), and homogeneous extraction (`HomogeneousField`, `HomogeneousCertificate`) live in [`ResidueCalculus`](lean/HodgeComputer/Constructions/ResidueCalculus/README.md) with explicit hypotheses and no fixed hypersurface. The sixth-root Fermat cover and moving-conic family live separately in [`FermatCover`](lean/HodgeComputer/Constructions/FermatCover/README.md), parameterized over `Coupling.split` and `Coupling.paired`.

## Cartier–Trace and supported Gysin classes

The [`CechDeRham`](lean/HodgeComputer/Constructions/CechDeRham/README.md) extensions used by [`quadric-contact-residual`](../data/quadric-contact-residual/solution.md) supply ten shared modules independently replayed with `leanchecker`:

| Construction | Import and entry point | Obligations retained |
| --- | --- | --- |
| Čech cohomology and Cartier lifts | `CechHodge` (`H_cech`), `CartierPolynomial`, `CartierEtale`, `CechCartier` | Prime characteristic, compatible étale Frobenius-square charts and restrictions. The all-degree polynomial homotopy gives the Cartier equivalence; Čech lifts give primitive-independent action on \(H^1\). |
| Differential trace and Cartier–Trace \((\mathrm{CT})\) | `FiniteTraceResidue` (`finiteDiffTrace`), `CurveTrace` (`TwoOpenResidue`, `curveTrace`), `CartierTrace` | Actual finite separable extensions, Laurent expansions and regularity on both opens, compatible Frobenius base change, and the relation-space hypotheses for invertible-matrix non-exactness. |
| Artinian projective trace | `ProjectiveResidue` (`ProjectiveRegularPair`) | Two homogeneous parameters with the stated nonzerodivisor conditions, finite graded pieces, a normalized top functional, and an exact step-down identity establishing nonvanishing. |
| Glued codimension-\(c\) fundamental class | `RegularImmersionClass` (`RegularImmersionTransitionData`, `gluedFundamentalClass_of_transitionMatrices`) | Characteristic zero, local regular generators, invertible transition matrices, excision and support purity. The local logarithmic class is invariant under \(\mathrm{GL}_c\) and glues in supported degree \(2c\). |
| Künneth trace–residue binding \((\mathrm{BT})\) and supported eigenvectors | `ResidueTraceBinding` (`TraceResidueCompatibility`, `exists_nonzero_supported_eigenvector_of_traceResidueCompatibility`) | The actual immersion and residue comparison, compatible top trace, nonzero trace pairing, and a character idempotent preserving support and the pairing. |

The shared results perform Cartier descent, trace comparison, Gysin gluing, and tensor extraction. The application supplies its Pfaffian incidence family, arithmetic seed, support divisor, and hypersurface Poincaré residue bridge; these inputs are not consequences of an abstract invertible matrix alone.

### Supported classes and regularity of the curve trace

For an explicit supported cocycle, choose a subordinate cover of the complement along with the ambient cover. [SupportPairGlobal](lean/HodgeComputer/Constructions/CechDeRham/SupportPairGlobal.lean) identifies a map of such pairs with canonical restriction. This lets the local normalization be checked on the principal opens of the chosen equations. The Čech Leibniz rule `cechDiff_cechCupTerm_of_closed_left` in [Operations](lean/HodgeComputer/Constructions/CechDeRham/Operations.lean) handles changes of representative in the second factor of a coherent cup.

For a pencil over a discrete valuation ring, a Čech one-class of two-forms can be split over the two affine charts before passing to the generic fiber. Compute the trace on their overlap using [LaurentRationalCurve](lean/HodgeComputer/Constructions/CechDeRham/LaurentRationalCurve.lean). [IntegralTrace](lean/HodgeComputer/Constructions/CechDeRham/IntegralTrace.lean) controls denominators and [LaurentResidueBasis](lean/HodgeComputer/Constructions/CechDeRham/LaurentResidueBasis.lean) permits a different basis of differentials at each valuation. The pencil must be finite over each local model where this argument is used.

## Exact polynomial verification

Large exact polynomial identities are verified without expanding symbolic normal forms by encoding them through [PolynomialEncoding](lean/HodgeComputer/Constructions/PolynomialEncoding/README.md):

- `SignedExpressions`, `BivariateExpressions`, `BivariateDifferentiation`, and `PolynomialDigitCheck` split ring expressions into nonnegative parts, differentiate sparse bivariate expressions, and prove positional evaluation injectivity under a coefficient sum bound.
- `KroneckerCheck` generalizes positional encoding to arbitrary arity (`identity_of_kronecker`, `identity_of_kronecker2`, `identity_of_kronecker3`, `biv_denote_eq_of_kronecker3`) and introduces the polymorphic backend abstraction `PolyOps` / `PolyOpsRel` / `letB` together with certified 3-variable hybrid Kronecker × grid vanishing theorems (`mvPoly3_eq_zero_of_kronecker_grid`, `mvPoly3_eq_zero_of_kronecker2D_gridT`).
- `PolyOps` provides dense univariate (`UPoly`), bivariate (`BivL`), and trivariate (`UBivL`) list-polynomial arithmetic over any `PolyOps` backend, with relational lifts, synthetic division by `X - 1`, quadratic-relation reduction (`bivRedOnce`), bilinear weight contraction (`dotW` / `combineBivDot`), and ring-evaluation homomorphisms.

## Cubic covariants and moving maps

The library holds two coefficient families:

- [BinaryCubic](lean/HodgeComputer/Constructions/BinaryCubic/README.md) supplies four-coefficient Hessian/discriminant identities and the radial cancellation used by the dense two-ternary witness.
- [TransitiveCubic](lean/HodgeComputer/Constructions/TransitiveCubic/README.md) treats `a x³ + b y³ + c z³ + d x²y + e y²z + f x²z`.

A further six-coefficient family is proved beside its one application: the cyclic family, with last monomial `f z²x`, in [`cycle-three`](../data/cycle-three/solution.md). Both six-coefficient families check their coefficient identities with the shared [PolynomialEncoding](lean/HodgeComputer/Constructions/PolynomialEncoding/README.md) modules. The [`mixed-polar`](../data/mixed-polar/solution.md) application needs no family of its own: a determinant-one quadratic shear, over a quadratic extension, carries its cubic to the transitive family. All four cubic-Jacobian applications (`cycle-three`, `mixed-biweight`, `holdout-moving-branch`, and `mixed-polar`) share the conic shape [`WeierstrassConic`](lean/HodgeComputer/Constructions/PolynomialCurves/README.md), the Weierstrass Jacobian lifting/normal/trace/embedding pipeline [`WeierstrassJacobian`](lean/HodgeComputer/Constructions/PolynomialCurves/WeierstrassJacobian.lean), and, from [ResidueTransport](lean/HodgeComputer/Constructions/ResidueTransport/README.md), the first-jet calculus, the normal changes and the chart determinant.

The cubic applications import their coefficient identities directly. These families have different covariants; substituting one family’s tables into another would change the mathematics.

These three Jacobian applications use the common dual-number chain rule and first variations in [`ResidueTransport.FirstJets`](lean/HodgeComputer/Constructions/ResidueTransport/FirstJets.lean). Their remaining `CubicJetCalculus.lean` files prove the family-specific cleared differential and cubic variation. [ResidueTransport](lean/HodgeComputer/Constructions/ResidueTransport/README.md) also supplies density changes, moving-map corrections, normal changes and the coordinate-independence criterion. Constructing the Jacobian primitive and checking the physical source remain application obligations.

## Accepted applications

The following index covers every accepted solve. The construction column describes the argument in its linked explanation; the shared entry column identifies the reusable code it uses. “Explicit witness” means shared checking and assembly, with the particular construction still established by its exact tuple.

| Application and explanation | Construction | Shared entry |
| --- | --- | --- |
| [`block-q2`](../data/block-q2/solution.md) | A binary block and its compatible degree-twelve bundle | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`cofactor-eight`](../data/cofactor-eight/solution.md) | Work in a quadratic–cubic coordinate map | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`cofactor-mixed`](../data/cofactor-mixed/solution.md) | Move the passive variables inside the quadratic map | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`collision-h3`](../data/collision-h3/solution.md) | A line with triple contact | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`completed-square-nambu-holdout`](../data/completed-square-nambu-holdout/solution.md) | Complete the square before constructing the field | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`cone-ladder-linear`](../data/cone-ladder-linear/solution.md) | A hyperplane certificate from the contact ladder | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`contact46006`](../data/contact46006/solution.md) | Start with a plane contact presentation | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`coupled-pair-rational-d4-strict`](../data/coupled-pair-rational-d4-strict/solution.md) | Deform the sextic while retaining a logarithmic field | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`crossed-ternary-asymmetric`](../data/crossed-ternary-asymmetric/solution.md) | A moving conic companion and algebraic elliptic contraction | [EllipticCompanions](lean/HodgeComputer/Constructions/EllipticCompanions/README.md) |
| [`cycle-three`](../data/cycle-three/solution.md) | A paired-sign cubic and its Jacobian residue primitive | [ResidueTransport](lean/HodgeComputer/Constructions/ResidueTransport/README.md) |
| [`cyclic-triple-fano`](../data/cyclic-triple-fano/solution.md) | A free weighted line and cubic pullback | [PolynomialCurves and coordinate changes](lean/HodgeComputer/CoordinateChanges.lean) |
| [`f3-block-x0-quartic-strict`](../data/f3-block-x0-quartic-strict/solution.md) | A contact conic in the square-coordinate plane | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`family-block-cube`](../data/family-block-cube/solution.md) | An osculating cube for a binary cubic | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`family-hesse-web`](../data/family-hesse-web/solution.md) | Three contact channels over a cubic algebra | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`family-passive-contact`](../data/family-passive-contact/solution.md) | A linear-contact constituent of a larger family | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`family-root-cube`](../data/family-root-cube/solution.md) | A weighted split rather than a separated sum | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`family-shear`](../data/family-shear/solution.md) | Expose a product with opposite weights | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`family-sylvester-norm`](../data/family-sylvester-norm/solution.md) | Diagonalize the binary cubic over its Hessian field | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`family-trace-zero`](../data/family-trace-zero/solution.md) | A trace-zero rotation inside a cubic complement | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`fermat-pair-rational-d4-strict`](../data/fermat-pair-rational-d4-strict/solution.md) | A quartic cofactor of two sixth powers | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`fermat-q2`](../data/fermat-q2/solution.md) | A subset Euler field at pole order two | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`fixed-witness-hesse-cofactor-d4-rational`](../data/fixed-witness-hesse-cofactor-d4-rational/solution.md) | Reveal a hidden cubic identity | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`four-plus-two-residual`](../data/four-plus-two-residual/solution.md) | Two-prime \(p\)-curvature simplicity, norm-contact cubic cover, six-factor Koszul supertrace obstruction, and constant-equation homotopy | [KoszulTrace and DoubleOctic](lean/HodgeComputer/Constructions/KoszulTrace/README.md) |
| [`hesse-radial-hesse-cofactor-d4-rational`](../data/hesse-radial-hesse-cofactor-d4-rational/solution.md) | Pull back the Hesse cofactor | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`hesse-triangle`](../data/hesse-triangle/solution.md) | Split the sextic into a Hesse triangle and a radial part | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`holdout`](../data/holdout/solution.md) | The holdout certificate from a Fermat cover and a moving conic | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-all-six`](../data/holdout-all-six/solution.md) | A Fermat-cover certificate for \(X_{0} X_{1} X_{2} Y_{0} Y_{1} Y_{2}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-bundle`](../data/holdout-bundle/solution.md) | Complementary diagonal quotient and moving-conic certificate | [ResidueCalculus and FermatCover](lean/HodgeComputer/Constructions/ResidueCalculus/README.md) |
| [`holdout-moving-branch`](../data/holdout-moving-branch/solution.md) | A transitive Jacobian primitive for the moving branch | [TransitiveCubic and ResidueTransport](lean/HodgeComputer/Constructions/TransitiveCubic/README.md) |
| [`holdout-p-y14`](../data/holdout-p-y14/solution.md) | A Fermat-cover certificate for \(X_{2} Y_{1}^{4} Y_{2}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-p3`](../data/holdout-p3/solution.md) | A Fermat-cover certificate for \(X_{2}^{3} Y_{2}^{3}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-q2`](../data/holdout-q2/solution.md) | A finite-algebra certificate for `holdout-q2` | [FiniteAlgebra and CubicSurfaces](lean/HodgeComputer/Constructions/CubicSurfaces/README.md) |
| [`holdout-ternary-deformation`](../data/holdout-ternary-deformation/solution.md) | A replacement conic for the ternary deformation | [PolynomialCurves and FermatCover](lean/HodgeComputer/Constructions/PolynomialCurves/README.md) |
| [`holdout-x0-x14-y0`](../data/holdout-x0-x14-y0/solution.md) | A Fermat-cover certificate for \(X_{0} X_{1}^{4} Y_{0}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-x0-y03-y12`](../data/holdout-x0-y03-y12/solution.md) | A Fermat-cover certificate for \(X_{0} Y_{0}^{3} Y_{1}^{2}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-x04-p`](../data/holdout-x04-p/solution.md) | A Fermat-cover certificate for \(X_{0}^{4} X_{2} Y_{2}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-x1-y04-y1`](../data/holdout-x1-y04-y1/solution.md) | A Fermat-cover certificate for \(X_{1} Y_{0}^{4} Y_{1}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-x12-p-y02`](../data/holdout-x12-p-y02/solution.md) | A Fermat-cover certificate for \(X_{1}^{2} X_{2} Y_{0}^{2} Y_{2}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`holdout-x13-y13`](../data/holdout-x13-y13/solution.md) | A Fermat-cover certificate for \(X_{1}^{3} Y_{1}^{3}\) | [FermatCover](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`klein-conjugate-invariant`](../data/klein-conjugate-invariant/solution.md) | Dihedral \(D_4\) and deck-involution chart over \(\mathbb Q(\zeta_7)^+\), double-octic \(4\times4\) scalar-square matrix factorization, and mod-\(8\) two-prime propagation | [DoubleOctic](lean/HodgeComputer/Constructions/DoubleOctic/README.md) |
| [`klein-hesse`](../data/klein-hesse/solution.md) | Move from Klein monomials to Hesse coordinates | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`klein-rational`](../data/klein-rational/solution.md) | Use the cyclic monomial map | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`m3-coupled`](../data/m3-coupled/solution.md) | A conic hidden in quadratic coordinates | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`mixed-biweight`](../data/mixed-biweight/solution.md) | A Jacobian primitive for the asymmetric mixed biweights | [TransitiveCubic and ResidueTransport](lean/HodgeComputer/Constructions/TransitiveCubic/README.md) |
| [`mixed-polar`](../data/mixed-polar/solution.md) | A quadratic shear to the transitive cubic and a balanced first variation | [TransitiveCubic](lean/HodgeComputer/Constructions/TransitiveCubic/README.md) |
| [`one-reflection`](../data/one-reflection/solution.md) | A strict certificate from a binary-cubic Hessian construction | [Coordinate changes and certificate addition](lean/HodgeComputer/CoordinateChanges.lean) |
| [`one-reflection-y2-sector`](../data/one-reflection-y2-sector/solution.md) | A certificate for `one-reflection-y2-sector` from a Fermat cover and a moving conic | [FermatCover (`Coupling.paired`)](lean/HodgeComputer/Constructions/FermatCover/README.md) |
| [`passive-quadratic-d4-strict-rational`](../data/passive-quadratic-d4-strict-rational/solution.md) | A rational norm of two contact factors | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`polarized-contact-coupled-d2`](../data/polarized-contact-coupled-d2/solution.md) | A contact field with two first integrals | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`polarized-contact-deformation-d2`](../data/polarized-contact-deformation-d2/solution.md) | Deform by a multiple of the preserved divisor | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`quadric-contact-broken`](../data/quadric-contact-broken/solution.md) | A finite-algebra contact certificate for `quadric-contact-broken` | [FiniteAlgebra](lean/HodgeComputer/Constructions/FiniteAlgebra/README.md) |
| [`quadric-contact-residual`](../data/quadric-contact-residual/solution.md) | Three-layer \(p\)-curvature simplicity, Pfaffian curve Cartier–Trace non-exactness, and algebraic Bott–Tu Gysin trace–residue binding | [CechDeRham and ResidueCalculus](lean/HodgeComputer/Constructions/CechDeRham/README.md) |
| [`reflection-coupled-fano`](../data/reflection-coupled-fano/solution.md) | A modular conic, finite trace, and the reflection certificate | [PolynomialCurves](lean/HodgeComputer/Constructions/PolynomialCurves/README.md) |
| [`split-ternary-q2`](../data/split-ternary-q2/solution.md) | Polynomial companions and higher residues for split ternaries | [HigherResidues and EllipticCompanions](lean/HodgeComputer/Constructions/HigherResidues/README.md) |
| [`symmetric-sextic-residual`](../data/symmetric-sextic-residual/solution.md) | Moving lines on an auxiliary cubic threefold, quadratic cover trace, and global residue cancellation | [QuadraticCovers and PolynomialEncoding](lean/HodgeComputer/Constructions/QuadraticCovers/README.md) |
| [`ternary-collision-cb-d2`](../data/ternary-collision-cb-d2/solution.md) | The first collision character | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`ternary-collision-cbp-d2`](../data/ternary-collision-cbp-d2/solution.md) | The second character of a contact collision | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`ternary-tangent-residual-h2-d2`](../data/ternary-tangent-residual-h2-d2/solution.md) | Contact geometry supplies a quadric | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`three-block-rational-d4-strict`](../data/three-block-rational-d4-strict/solution.md) | A cyclotomic cofactor across blocks | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`tie-offblock-ytype-d4-strict-rational`](../data/tie-offblock-ytype-d4-strict-rational/solution.md) | A Hesse cofactor with a passive multiplier | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`tie-singleton-3odd-strict`](../data/tie-singleton-3odd-strict/solution.md) | Combine an active correction with passive radial motion | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`two-reflection-cubic-surface-d2`](../data/two-reflection-cubic-surface-d2/solution.md) | A rotation field with a radial denominator | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`two-ternary-dense-two-odd-hessian-d48`](../data/two-ternary-dense-two-odd-hessian-d48/solution.md) | A rational certificate from ternary cubic covariants | [BinaryCubic and RationalFields](lean/HodgeComputer/Constructions/BinaryCubic/README.md) |
| [`twoblock-cubic`](../data/twoblock-cubic/solution.md) | A fixed denominator serving a companion bundle | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`twoties-crossblock-hesse-cofactor-d4-rational`](../data/twoties-crossblock-hesse-cofactor-d4-rational/solution.md) | Use the second tie and keep the multiplier passive | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`twoties-tie2-x2-quartic-strict`](../data/twoties-tie2-x2-quartic-strict/solution.md) | Localize the contact construction to the second block | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`xtype-sparse-rational-1m142`](../data/xtype-sparse-rational-1m142/solution.md) | A compatible target bundle | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`xtype-strict-rational-113`](../data/xtype-strict-rational-113/solution.md) | Interpolating along a binary-cubic pencil | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`ytype-companion-231-d4-strict-rational`](../data/ytype-companion-231-d4-strict-rational/solution.md) | A second rational companion | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |
| [`ytype-companion-fiberA-d4-strict-rational`](../data/ytype-companion-fiberA-d4-strict-rational/solution.md) | A quadratic norm in squared coordinates | [Explicit witness](lean/HodgeComputer/Constructions/Explicit/Sextic.lean) |

## Reading and extending the library

Read a module’s hypotheses before adapting its worked application. Keep a new target’s constants, incidence seeds and final protected binding together in its instance folder. The shared implementation under `formal/lean/HodgeComputer/Constructions/` is the place for parameterized identities and established constructions, with attribution to the proofs from which they came; new shared modules and book updates may accompany a solve PR directly or be consolidated in a maintenance PR. [MAINTAINING.md](../MAINTAINING.md) describes sandboxed verification, shared-module kernel replay, and rechecking of dependent applications.
