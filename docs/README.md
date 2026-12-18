# Sextic fourfolds with an involution

These chapters study the generalized Hodge conjecture for the involution-invariant middle cohomology of a smooth sextic fourfold. The central question is whether that cohomology is supported on a divisor. Rational differential forms turn the support condition into an algebraic certificate equation; correspondences and quotient geometry establish it for several families.

The treatment is organized around general mechanisms and their hypotheses. Examples illustrate those mechanisms, while the case of a general globally \(Y\)-even sextic remains the motivating open problem.

## Reading order

The intended reader knows basic algebraic geometry, differential forms and Hodge decomposition. Chapter 1 identifies the geometric and algebraic formulations. Chapter 2 develops the algebraic calculus of rational primitives, and Chapter 2A works out the relation between binary contacts and Jacobian torsion. Chapters 3–3D establish geometric support theorems and their applications to complete families. Chapter 4 studies coefficient spaces, finite symmetries and deformation. Chapter 5 develops exact coefficient methods, strictification, rational integration tests and a normal form for cubic currents. Foundational results from the literature are cited where they enter.

| Chapter | Subject |
| --- | --- |
| [1. From invariant cohomology to rational certificates](01-certificates.md) | Rational certificates, Kummer-twisted de Rham realization, the algebraic coniveau kernel \(\mathcal N^1(H,\alpha)\), prescribed support, descent, and unconditional singular specialization |
| [2. Algebraic constructions and residue transport](02-explicit-constructions.md) | Cofactor transport, cyclic suspension, closed currents and variation of rational primitives |
| [2A. Binary sextics and torsion contacts](02a-binary-blocks.md) | Genus-two three-torsion, Wronskian spanning theorems and a binary-block construction |
| [3. Geometric support](03-geometric-support.md) | Gysin maps, level-dropping Kummer descents, boundary-residue Gersten complexes, normal-bundle pairings, Fano and surface fibrations, and supported projectors |
| [3A. Split sextics and K3 surfaces](03a-split-and-k3.md) | Elliptic companions, polarized splitting and the algebraic Kuga–Satake criterion |
| [3B. Weighted threefolds and two-reflection sextics](03b-weighted-threefolds.md) | Norm-contact curves, Abel–Jacobi residues, two-reflection support, binary summands, coniveau \(\mathcal D\)-submodules and GKZ/two-prime simplicity, and moving matrix factorizations with relative boundary-bulk Chern characters |
| [3C. Quadratic nets and pair correspondences](03c-quadratic-nets.md) | Finite-cover incidence, discriminant conics, Fano threefolds and support without extra reflections |
| [3D. Hodge loci of surface sections](03d-hodge-loci.md) | Invariant sections, trace formulas for moving curves, a Higgs-field criterion, order-three weighted sextics, split quadric sections on a paired-exchange family, and Weierstrass pencils with singular-pencil specialization |
| [4. Families, representations and deformation](04-known-locus-and-frontier.md) | Invariant sectors, coefficient families, generic-target reduction, curve incidence and interpolation |
| [5. Computing and checking certificates](05-computation.md) | Strictification, Hessian lower-bound tests, exact coefficient systems, rational integration, cubic currents, factored Kronecker-grid checks, and algebraic residue evaluation |

The geometric constructions combine supported images of algebraic correspondences. Chapter 3 also detects such images through two-forms on curve parameter spaces; Chapter 4 explains how dominance over the even coefficient space amplifies one nonzero invariant image. In Chapter 3B, Fano reflection quotients and norm-contact curves on weighted threefolds serve complementary sectors. In Chapter 3C, a finite map defined by three ternary quadrics and the six joining lines of its four-point fibers recover the entire invariant cohomology. The diagonal net gives the three-reflection case as a corollary. The two-reflection theorem also covers crossed ternary splittings. For a sextic with a binary summand, the Wronskians of Chapter 2A, finite Fano pullbacks and an order-three quotient support the negative eigenspace of the binary sign. Together with the reflection theorems this gives divisor support for \(H^4(X)^\tau\) on every even sextic with an additive \(4+2\) splitting. Chapter 4 applies deck/exchange descent to the full cyclic-six coefficient family.

## Notation

We use \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\), \(\tau(X,Y)=(X,-Y)\), and \(X=V(F)\subset\mathbb P^5\) for the fourfold. “\(Y\)-even” means even total degree in the three \(Y\) variables, unless individual coordinate reflections are stated. A residue numerator \(A\) is \(Y\)-odd because the projective volume form changes sign under \(\tau\). In the general certificate equation, \(n\) is the ambient projective dimension and \(d=\deg F\); here \(n=5,d=6\). The pole parameter \(q\) is distinct from the denominator degree \(\deg D\).
