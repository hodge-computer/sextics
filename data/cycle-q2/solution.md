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

The remaining obligation is to compare the ordinary image of the graph class and its zero restriction with the merged Čech complex, identify a nonzero generic cup trace using the marked trace calculation, and lift its \((1,3)\) component to a global frame whose restriction equals the prescribed residue classes under `cechPatchEquiv`. [Remaining Lean obligation](Solution.lean)

Given these inputs, `DetectedClass.ker_ne_bot` detects the \((1,3)\) component using the cup trace. Support makes the class vanish on \(C\times U\), and Künneth naturality gives vanishing on that component separately. Applying a linear functional on \(H^1_{\mathrm{dR}}(C)\) then gives a nonzero frame vector with zero patch class. This step also applies when the invariant even cohomology of \(T\) is nonzero. [Frame extraction](SupportedFrame.lean) · [Shared Künneth machinery](../../formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPushforward.lean)

The final passage from a nonzero regular time form to a nonzero class is also available in the shared Čech model. A compatible closed family of regular one-forms on a proper integral scheme in characteristic zero is a total boundary only if it is zero: the degree-zero local primitives glue to a global function, and the finite separable field of global functions has zero relative differential. The remaining task is to construct the actual regular time form and prove its equality with the cup trace; nonzero overlap coefficients alone do not establish that equality. [Regular one-form nonvanishing](GeometricCechRegularOneForms.lean)

## Verification status

`GeometricNormalPolePrimitive`, `GeometricCechRegularOneForms`, and the unchanged `SupportedFrame` were compiled with the pinned Lean 4.36 toolchain and independently replayed with `leanchecker`. Their principal theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The exact triple-pole replacement declaration was also compiled and replayed in isolation.

The all-pole module and its new native-residue corollaries still await compilation with the full proposal dependency chain. The two finite-index bounds used in the all-pole argument were separately compiled and replayed with their actual source definitions; this does not verify the complete all-pole module. No full proposal build or protected certificate replay was performed. The admission in `Submission.genericFrameKernel_ne_bot` remains, so this is still an incomplete proof.

## Attribution

The geometric argument comes from `benediamond` and collaborators. It draws on Claire Voisin’s moving-cycle strategy, Griffiths’ residue and Abel–Jacobi formulas, Dolgachev’s weighted residues, Aoki–Shioda-type cycles studied by Braun, Fortin, Lopez Garcia and Villaflor Loyola, and Grothendieck’s affine de Rham comparison. [Chapter 3D](../../docs/03d-hodge-loci.md) · [Instance discussion](https://github.com/hodge-computer/sextics/discussions/61)

The chart formalization draws on prior work by `hodgepodgeconjecture`, `DiamondJM`, `fqlx`, and the Hodge Computer collaborators. The finite-cover Čech–de Rham library was contributed by `benediamond` with the four-plus-two residual solve. This draft was prepared for `fqlx` with OpenAI ChatGPT assistance. [Earlier chart construction](../two-ternary-dense-two-odd-hessian-d48/solution.md) · [Four-plus-two residual solve](../four-plus-two-residual/solution.md)
