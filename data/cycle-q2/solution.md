# A supported-correspondence approach to cycle-q2

Chapter 3D.5 proves certificate existence for this target on paper. The Lean proof still has one admission in `Submission.genericFrameKernel_ne_bot`. [Target and symmetry calculation](why.md) · [Chapter 3D.5](../../docs/03d-hodge-loci.md#3d5-sextic-fourfolds-with-a-paired-sign-and-an-order-three-symmetry) · [Entry point](Solution.lean)

## From the weighted frame to the certificate

On the generic weighted threefold \(T\), the two-prime argument of `fqlx` shows that the kernel of the 66-dimensional residue frame is either zero or the whole frame. One nonzero kernel vector therefore suffices. Specialization gives exactness of the protected affine residue, and clearing denominators produces the certificate. [Arithmetic dichotomy and specialization](GeometricWeightedPoleThree.lean) · [Affine residue to certificate](AffineChartResiduePrimitive.lean)

## Reduction at every polynomial pole order

The homogeneous character-one part of the polynomial-pole quotient is spanned by the same 33 degree-six and 33 degree-twelve symbols at every finite pole order. Each Jacobian frame determinant specializes to one at Fermat, so it is nonzero over the generic coefficient field in every degree. Iterating the existing pole-lowering relation therefore reduces an arbitrary numerator to standard monomials. Their weighted degree is at most eighteen; the unique degree-eighteen monomial has character two, and degree zero has character zero. In degrees divisible by six, only the degree-six and degree-twelve character-one pieces remain. [All-order polynomial reduction](GeometricAllPoleFrame.lean)

The resulting coordinates are unique in the polynomial-symbol quotient. Transport through `genericFrameEquationEquiv` and `genericResidueRealization` shows that every such homogeneous rational residue belongs to the image of `genericFrameRealization`. This does not assert injectivity after rational residue realization, or construct the comparison with global de Rham cohomology. [Native symbol and residue realization](GeometricWeightedPoleThree.lean)

The local normalization now has a finite rational correction at every order. If \(Df=1\) and \(fs=1\), define
\[
Q_0(\phi)=0,\qquad Q_{k+1}(\phi)=Q_k(D\phi)-k!\phi s^{k+1}.
\]
Then
\[
k!\phi s^{k+1}=D Q_k(\phi)+D^k(\phi)s.
\]
This identity holds in a commutative ring with the specified inverse, before passage to a function field. For the weighted normal chart the scalar substitution is \(\phi=P/n\), \(D=n^{-1}\partial_0\), and \(n=\partial_0 f\). The unnormalized triple-pole case gives the existing source correction exactly and is used by `CycleQ2WeightedPoleThree.reduce`. [Normal primitive and triple-pole specialization](GeometricNormalPolePrimitive.lean)

## The geometric construction that remains

On the smooth proper parameter curve \(C\), `exists_full_product_class` gives a normalized degree-four class supported on the full graph closure in \(C\times T\). Its ordinary image vanishes over a neighborhood of the function point of \(T\). The same curve construction retains the seed data for the nonzero marked numerator trace. [Full product class](GeometricMarkedFundamentalClass.lean) · [Marked trace](GeometricMarkedGysinNumerator.lean)

Inside that neighborhood, `exists_frame_patch` finds a nonempty principal open \(U\) carrying all 66 residue forms. The equivalence `cechPatchEquiv` identifies its Čech de Rham cohomology in degree three with the native quotient of ordinary three-forms. The cotangent basis consists of three exact differentials, so every three-form is closed and the two definitions of the derivative agree on generators \(a\,db\wedge dc\). [Native patch](GeometricMonicGenericSupport.lean) · [Affine comparison](SupportedFrame.lean) · [Identification of derivatives](Solution.lean)

The ordinary comparison sends the graph class to a degree-four Čech class and carries its vanishing to opens disjoint from the graph. The specialization to this product was checked in a Lean 4.33.1 compatibility build. Its full pinned imports remain to be checked. The proof still needs a nonzero generic cup trace for this ordinary class and a comparison that places a supported class in the prescribed residue frame. [Ordinary class and restriction](GeometricIntrinsicOrdinaryComparison.lean) · [Remaining Lean obligation](Solution.lean)

Given these inputs, `DetectedClass.ker_ne_bot` detects the \((1,3)\) component using the cup trace. Support makes the class vanish on \(C\times U\), and Künneth naturality gives vanishing on that component separately. Applying a linear functional on \(H^1_{\mathrm{dR}}(C)\) then gives a nonzero frame vector with zero patch class. This step also applies when the invariant even cohomology of \(T\) is nonzero. [Frame extraction](SupportedFrame.lean) · [Shared Künneth machinery](../../formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPushforward.lean)

The final passage from a nonzero regular time form to a nonzero class is also available in the shared Čech model. A compatible closed family of regular one-forms on a proper integral scheme in characteristic zero is a total boundary only if it is zero: the degree-zero local primitives glue to a global function, and the finite separable field of global functions has zero relative differential. The remaining task is to construct the actual regular time form and prove its equality with the cup trace; nonzero overlap coefficients alone do not establish that equality. [Regular one-form nonvanishing](GeometricCechRegularOneForms.lean)

## Restriction of one column and the marked pairing

The first double-pole label has numerator \(P=x_2x_3^3w\). On \(x_0=1\), write \(f=F(1,x_1,x_2,x_3,w)\), \(n=\partial_{x_1}f\), and \(\nu=dx_2\wedge dx_3\wedge dw\). Its three-form in the function field is
\[
\frac{1}{n}\partial_{x_1}\!\left(\frac{P}{n}\right)\nu
=-\frac{P\,\partial_{x_1}^2f}{n^3}\nu .
\]
One can compare a global class with this residue on a single normal chart. If that class vanishes away from a divisor, the function point factors through the complement. Functoriality sends the class to zero there. The affine comparison identifies this pullback with evaluation of the chart form modulo boundaries. The chart used to identify the residue can therefore be chosen independently of the open witnessing support. This gives a checked implication from these geometric hypotheses to an ordinary de Rham boundary for the displayed form. [Marked numerator and coefficient](GeometricMarkedDoublePole.lean) · [Affine comparison and support](SupportedFrame.lean) · [Marked chart implication](GeometricMarkedChartSupport.lean)

The order-three action fixes the homogeneous meromorphic form \(P\Omega/F^2\) on the affine cone. A separate construction takes a weight-six numerator to a Čech class on the projective threefold using its sixteen coordinate-and-gradient opens. On any map factoring through one of these opens, the pullback is represented by the vertex three-form. At the function-field point, vanishing of the class is equivalent to exactness of the normalized coordinate three-form. The symmetry calculation passed Lean 4.36 kernel replay. The projective and function-field comparisons elaborated with the Lean 4.33.1 geometry cache and extracts from the PR sources. Their full Lean 4.36 import graph still needs verification. [Symmetry before residue](GeometricMarkedEulerForm.lean) · [Projective class](GeometricGenericDoublePoleResidue.lean) · [Native chart and function-field restrictions](GeometricNativeDoublePoleChartEvaluation.lean)

The marked correspondence gives another criterion. Given its nonzero curve-valued cup trace in ordinary Čech–de Rham cohomology, a linear functional on the curve factor extracts a threefold class with zero restriction and nonzero pairing against the same test. If a supported nonzero class belongs to the invariant filtered piece of dimension at most 33, the 33 double-pole columns are dependent as soon as each has a lift into that piece. This follows from rank–nullity and gives a relation supported entirely on the double-pole labels. The full 66-column version instead uses preservation of the test pairing and of rational vanishing under projection to the invariant part. [Extraction of a supported class](SupportedFrame.lean) · [Rank and the two frame criteria](GeometricSupportedUpperRank.lean)

The geometric input to these criteria remains open in Lean. The marked computation takes place on the seed fiber. Its nonzero trace must be identified with the value of the relative curve trace for the same correspondence, and a supported class or relation must be placed in the span of the prescribed residues. The single-column criterion specifically requires divisor support of the marked test class or a global lift with the same rational restriction. A differential on the smooth time chart that evaluates nontrivially at the mark survives extension to the generic coefficient field. [Marked time differentials](GeometricMarkedTimeDifferential.lean) · [Monic sextic time chart](GeometricMonicTimeDifferential.lean)

## Verification status

The marked numerator calculation, the support-to-function-field implication, and the extraction of a supported threefold class from a nonzero curve-valued pairing compiled with the pinned Lean 4.36 toolchain and passed independent `leanchecker` replay. The axiom reports for these theorems list only `propext`, `Classical.choice`, and `Quot.sound`. [Numerator](GeometricMarkedDoublePole.lean) · [Affine implication](GeometricMarkedChartSupport.lean) · [Pairing](SupportedFrame.lean)

A separate Lean 4.36 kernel replay used the actual two lists of 33 labels, the normal residue recurrence, and the finite sum on the right side of `genericFrameRealization_eq_sum`. For that sum, the first upper unit vector belongs to the kernel exactly when the displayed three-form is a rational boundary. Connecting this check to the named realization requires its full proposal import graph. [Residue realization](GeometricWeightedPoleThree.lean)

On the chart overlaps, the differential of the double-pole edge is the difference of its two vertex forms. The resulting finite-cover construction gives a global class when supplied with compatible forms on the threefold. Both modules also passed Lean 4.36 compilation and replay. [Overlap differential](GeometricHomogeneousDoublePolePair.lean) · [Finite-cover construction](GeometricDoublePoleCech.lean)

`GeometricNormalPolePrimitive` and `GeometricCechRegularOneForms` previously passed compilation and kernel replay. The exact triple-pole replacement declaration was also compiled and replayed in isolation.

The full polynomial all-pole module, the Fermat pole reduction, and the universal Jacobian frame now compile with their actual pinned Lean 4.36 proposal dependencies and pass independent kernel replay. The resulting unique coordinates apply to polynomial pole symbols. The native-residue corollaries in `GeometricWeightedPoleThree` still await their full import build and the protected certificate has not passed replay. The admission in `Submission.genericFrameKernel_ne_bot` remains, so this is still an incomplete proof.

## Attribution

The geometric argument comes from `benediamond` and collaborators. It draws on Claire Voisin’s moving-cycle strategy, Griffiths’ residue and Abel–Jacobi formulas, Dolgachev’s weighted residues, Aoki–Shioda-type cycles studied by Braun, Fortin, Lopez Garcia and Villaflor Loyola, and Grothendieck’s affine de Rham comparison. [Chapter 3D](../../docs/03d-hodge-loci.md) · [Instance discussion](https://github.com/hodge-computer/sextics/discussions/61)

The chart formalization draws on prior work by `hodgepodgeconjecture`, `DiamondJM`, `fqlx`, and the Hodge Computer collaborators. The finite-cover Čech–de Rham library was contributed by `benediamond` with the four-plus-two residual solve. This draft was prepared for `fqlx` with OpenAI ChatGPT assistance. [Earlier chart construction](../two-ternary-dense-two-odd-hessian-d48/solution.md) · [Four-plus-two residual solve](../four-plus-two-residual/solution.md)
