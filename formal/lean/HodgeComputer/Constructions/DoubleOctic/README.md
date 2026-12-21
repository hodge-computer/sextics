# Even double octics, scalar-square matrix presentations, and chart pullbacks

Target-independent algebraic machinery establishing twisted-divergence exactness for every nonzero even octic in four variables over a characteristic-zero field, together with squared-Jacobian Piola pullback and regular rational-function-field embeddings along a prime hypersurface. Its \(\alpha=1/2\) twisted connection and singular specialization use [`TwistedDeRham`](../TwistedDeRham/README.md) directly, while the moving Clifford-matrix non-exactness machinery implements the four-derivation ordinary trace case of the non-exactness corollary on curves ([Chapter 3B, §3B.13](../../../../../docs/03b-weighted-threefolds.md#moving-matrix-factorizations)). None of these modules fix a particular sextic hypersurface, cubic field, or target monomial.

The original modules were extracted from `fqlx`'s [`klein-conjugate-invariant`](../../../../../data/klein-conjugate-invariant/solution.md) proof (prepared with OpenAI Codex assistance and Lean Beam for prototyping). The two-prime-class arithmetic propagation strategy builds on [`cycle-q2`](../../../../../data/cycle-q2/solution.md) by `fqlx` and [`four-plus-two-residual`](../../../../../data/four-plus-two-residual/solution.md) by `benediamond`.

Import individual modules under `HodgeComputer.Constructions.DoubleOctic`. Each module places its declarations in `DoubleOctic.<Module>`.

## Main entry points

- `DoubleOctic.Octic.divergence` allows every pole index \(j\) and every odd form of degree \(8j\). The book also uses the degree-one homogeneous component of the resulting field. The theorem here returns a rational field.

- **`DoubleOctic.Octic.first`** (`Octic.lean`): over any characteristic-zero field \(k\), for every nonzero \(\beta\)-even octic \(H \in k[x_0,x_1,x_2,x_3]_8^+\) (possibly singular) and every \(\beta\)-odd octic \(G \in k[x_0,x_1,x_2,x_3]_8^-\) under \(\beta(x,y,u,v)=(x,y,-u,-v)\), there exist rational functions \(w_0,\ldots,w_3 \in k(x,y,u,v)\) satisfying
  \[
  \sum_{i=0}^3 \left(\partial_i w_i - \frac{\partial_i H}{2H} w_i\right) = -\frac{G}{H}.
  \]
- **`DoubleOctic.Lift.of_chart`** (`Lift.lean`) and **`DoubleOctic.Tower.embed`** (`Tower.lean`): given a prime homogeneous sextic \(F\), a regular chart \(U = (F, \lambda, p_0, p_1, p_2, p_3)\) at \((F)\) with invertible Jacobian \(j\) satisfying \(j^2 = H + F r_0\) and \(A r_0 + 2 G = F s_0\) with \(A\) pulled back from the four spatial coordinates for an even octic \(H\) and odd octic \(G\) over \(\mathbb{C}(\lambda)\), embed \(\mathbb{C}(\lambda)(p) \hookrightarrow \mathcal{O}_{(F)}\) via tangent derivations, pull the four-variable solution back by \(J^{-1}\), clear denominators, and extract `HodgeComputer.HasCertificate F 1 A`.

- **`DoubleOctic.MovingLift.of_chart`** ([`MovingLift.lean`](MovingLift.lean)) takes the same regular chart but allows the numerator to move normally. Supply regular \(r,t\) with \(j^2=H+F\cdot r\) and \(A\cdot r+2(G-H\cdot\partial_F A)=F\cdot t\), after embedding. The derivative holds the other five chart coordinates fixed. See `kejace`’s [`klein-exchange-fixed`](../../../../../data/klein-exchange-fixed/solution.md).
- **`DoubleOctic.PoleReduction.certificate`** ([`PoleReduction.lean`](PoleReduction.lean)) takes a prime homogeneous sextic \(F\), a sextic numerator \(A\), and a rational field with divergence \(A/F^2\) in the six original variables. Its skew correction removes poles above order one before normalization. It requires no octic chart or initial bound on the denominator.

## Modular propagation on a finite frame

The following steps from `kejace`’s [`triple-deck-k3`](../../../../../data/triple-deck-k3/solution.md) and [`short-power-five`](../../../../../data/short-power-five/solution.md) use the strategy of `fqlx`. The applications supply their own gradings, normal forms, parameter recurrences, initial relations and connectivity proofs. The formal interfaces cover the monomial translations of [§3B.12](../../../../../docs/03b-weighted-threefolds.md#two-prime-p-curvature-simplicity).

1. [`PrimeMoments.lean`](PrimeMoments.lean) takes the specialized recurrence for one parameter derivative, with polynomial coefficients over the rationals and additive exponents. `PrimeMoments.paired` converts the characteristic-zero annihilator identity into a modular pairing for primes larger than `PrimeMoments.threshold`. The bound depends on one polynomial lift and one rational annihilator.
2. [`FermatShifts.lean`](FermatShifts.lean) gives `forward` and `backward` for each coordinate of period four or six. `one` and `eleven` supply arbitrarily large primes in the two required classes modulo twelve.
3. [`PivotTranslation.lean`](PivotTranslation.lean) separates the order argument from the arithmetic. `move` transports a pivot for a matrix of constant displacement on its nonzero entries. `across` takes opposite translations with a common additive code injective on the frame. It identifies the pivot status of adjacent vertices regardless of the number of pole levels.

## Polynomial vector fields and parameter families

`Euler.Fields K σ` packages four polynomial derivations that kill the coefficient field. The finite set \(σ\) of spatial variables can have any size. For compatible fields over \(K\) and \(L\), `Separation.separate_fields` projects a nonzero determinant class back to \(K\) by a functional annihilating the parameter derivation. Supply a quotient supported at the origin in which the four spatial derivatives of the quadratic form vanish. The original `Separation.separate` chooses ordinary partial derivatives and the gradient ideal.

`ClearDenom.clear` turns twisted exactness over a fraction field of coefficients into a cleared identity over the parameter domain. For a polynomial parameter ring over \(\mathbb{Q}\), `Pencil.avoid` chooses an endpoint off the denominator and `Pencil.specialize_at` specializes along the resulting line. The target polynomial must be nonzero. Its discriminant and the value of the common denominator at the target may vanish. These lemmas place no grading or parity conditions on the family.

## Modules

- **Graded octics and scalar-square matrix presentation:** `Grading`, `CliffordMatrix`, `Koszul`, `Homotopy`, `Labels`, `Rank`, `Sample`, `Specializes`, `Generic`, `Coprime`, `Dimension`, `Bezout`, `Presentation`.
- **Trace non-exactness at infinity via regular local syzygies:** `Trace`, `Depth`, `Exact`, `Lattice`, `Restriction`, `Pole`, `Parameters`, `LocalCalculus`, `Chart`, `Coordinate`, `Block`, `Fiber`, `Directions`, `Euler`, `AtInfinity`, `Nonexact`, `Projection`, `Separation`, `Transfer`, `Movement`, `SeedRelation`.
- **Generic normal basis and moving seed relation:** `Normal`, `Regular`, `Slice`, `Differential`, `Family`, `Seed`.
- **Two-prime-class (\(p \equiv 1, 7 \pmod 8\)) Fermat propagation:** `Twist` (double-octic symbol and parameter-derivation binding over [`TwistedDeRham.Connection`](../TwistedDeRham/Connection.lean)), `OddFrame`, `Expansion`, `Represent`, `Reduction`, `Kernel`, `Jets`, `Value`, `Graph`, `Shifts`, `Primes`, `GoodPrime`, `Iterate`, `Pivots`, `Propagation`, `Universal`.
- **Pole-removal specialization to arbitrary nonzero even octics:** `ClearDenom`, `Pencil` (invoking [`TwistedDeRham.Specialization.specialize`](../TwistedDeRham/Specialization.lean) directly), `Octic`.
- **Squared-Jacobian Piola pullback and chart tower:** `Legal`, `Pullback`, `Lift`, `LocalVanish`, `Embedding`, `Tower`, `MovingLift`.
- **General propagation and pole reduction:** `PrimeMoments`, `FermatShifts`, `PivotTranslation`, `PoleReduction`.

Build the top-level entry points with:

```bash
lake build HodgeComputer.Constructions.DoubleOctic.Octic \
  HodgeComputer.Constructions.DoubleOctic.Tower
```
