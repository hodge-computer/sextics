# A supported-correspondence approach to cycle-q2

This draft reduces the pole-order-two certificate for the cyclic sextic to one geometric construction. That construction is still admitted in `Submission.genericFrameKernel_ne_bot`, so the protected theorem `Submission.certificate` is open. [Target](instance.rec) · [Entry point](Solution.lean)

## From the weighted frame to the certificate

On the generic weighted threefold \(T\), the two-prime argument of `fqlx` shows that the kernel of the 66-dimensional residue frame is either zero or the whole frame. One nonzero kernel vector therefore suffices. Specialization gives exactness of the protected affine residue, and clearing denominators produces the certificate. [Arithmetic dichotomy and specialization](GeometricWeightedPoleThree.lean) · [Affine residue to certificate](AffineChartResiduePrimitive.lean)

## The geometric construction that remains

The draft selects a smooth proper parameter curve \(C\) carrying the marked graph and a nonzero seed trace. On a native affine patch \(U\) outside the swept graph, the frame is represented by ordinary degree-three de Rham classes. The map from those patch classes to rational residue classes is already identified with the weighted realization. [Marked graph and seed trace](GeometricMarkedGysinNumerator.lean) · [Native frame comparison](GeometricMonicGenericSupport.lean)

To finish, one must construct a degree-four class on \(C\times T\) supported away from \(C\times U\), identify a nonzero generic cup trace from the marked calculation, lift its \((1,3)\) component to the weighted frame, and compare restriction to \(U\) with the native patch classes. These are the inputs to `DetectedClass`. [Remaining Lean obligation](Solution.lean)

Given these inputs, `DetectedClass.ker_ne_bot` detects the \((1,3)\) component using the cup trace. Support makes the class vanish on \(C\times U\), and Künneth naturality gives vanishing on that component separately. Applying a linear functional on \(H^1_{\mathrm{dR}}(C)\) then gives a nonzero frame vector with zero patch class. This step also applies when the invariant even cohomology of \(T\) is nonzero. [Frame extraction](SupportedFrame.lean) · [Shared Künneth machinery](../../formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPushforward.lean)

## Attribution

The geometric argument comes from `benediamond` and collaborators. It draws on Claire Voisin’s moving-cycle strategy, Griffiths’ residue and Abel–Jacobi formulas, Dolgachev’s weighted residues, Aoki–Shioda-type cycles studied by Braun, Fortin, Lopez Garcia and Villaflor Loyola, and Grothendieck’s affine de Rham comparison. [Chapter 3D](../../docs/03d-hodge-loci.md) · [Instance discussion](https://github.com/hodge-computer/sextics/discussions/61)

The chart formalization draws on prior work by `hodgepodgeconjecture`, `DiamondJM`, `fqlx`, and the Hodge Computer collaborators. The finite-cover Čech–de Rham library was contributed by `benediamond` with the four-plus-two residual solve. This draft was prepared for `fqlx` with OpenAI ChatGPT assistance. [Earlier chart construction](../two-ternary-dense-two-odd-hessian-d48/solution.md) · [Four-plus-two residual solve](../four-plus-two-residual/solution.md)
