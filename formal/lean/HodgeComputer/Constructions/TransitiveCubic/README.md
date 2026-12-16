# Transitive ternary cubics

This library supplies exact covariants for the six-coefficient family

\[
U=ax^3+by^3+cz^3+dx^2y+ey^2z+fx^2z.
\]

The coefficients are arbitrary. The library proves polynomial identities for this family; it does not assert that every sextic with a paired-sign quotient has a certificate.

## Entry points

Import the individual modules below as needed.

- `Cubic` defines the equation and invariants `s4`, `s6`.
- `Covariants` defines exact integral `H`, `Theta`, and `J` directly via the half-Hessian matrix, its adjugate (bordered Hessian), and the division-free Jacobian determinant `J = det(∇U, (∇H₀ + ef∇U)/3, ∇Θ)`.
- `Differential` proves the universal relative differential identity on the affine chart `z=1` directly from the cofactor expansion of `J`.
- `Syzygy` proves the classical syzygy on the affine chart `z=1` (including its multiple of `U` before restriction) via a unimodular torus-scaling reduction to `f=x=y=z=1` and a kernel-checked 2D Kronecker × 3D grid identity using [PolynomialEncoding/KroneckerCheck](../PolynomialEncoding/KroneckerCheck.lean).
- `Map` supplies the invariant-differential identity for the rational map `xi=Theta/H²`, `eta=−J/(2H³)`, with its nonzero-denominator hypotheses.
- `Functorial` transports the polynomial covariants through ring homomorphisms; `Diagonal` provides a useful diagonal specialization.

The normalization is

\[
J^2=4\Theta^3+4s_4\Theta H^4-s_6H^6\quad(U=0),
\qquad \frac{D_y\xi}{2\eta}=\frac3{U_x}.
\]

An application still constructs the relevant Jacobian family, a primitive on it, and the exact physical source transport, including the moving-map and normal-density corrections. Nonsingular incidence seeds, the physical sextic, and certificate closure remain in the application.

## Attribution and applications

Extracted from `fqlx`'s accepted [`mixed-biweight` construction](../../../../../data/mixed-biweight/solution.md), which adapts the cubic machinery and polynomial encodings of `hodgepodgeconjecture`'s [cyclic construction](../../../../../data/cycle-three/solution.md). The classical covariant normalization follows Tom Fisher and SageMath, as credited in those constructions. Both submissions were prepared with OpenAI Codex assistance. The shared copy uses `Transitive…` namespaces to distinguish this family from the directed cyclic family.

The accepted `mixed-biweight`, `mixed-polar`, and `holdout-moving-branch` applications import these modules directly. Their physical equations, incidence constructions, coefficient specializations, and certificate closures remain in `data/`.
