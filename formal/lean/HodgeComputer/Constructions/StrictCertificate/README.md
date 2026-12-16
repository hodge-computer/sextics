# Directional strictification, rational descent, and block-sign averaging

Target-independent algebraic machinery strengthening any complex pole-one existence certificate `HodgeComputer.HasCertificate F 1 A` (for a prime homogeneous sextic \(F\) with \(F(1,1,0,0,0,0) \neq 0\)) to a strict certificate with zero residual quotient, descending its coefficients from \(\mathbb{C}\) to \(\mathbb{Q}\), and imposing the \(Y\)-block sign \(\tau(X,Y)=(X,-Y)\) with a \(Y\)-even denominator.

The modules were extracted from `fqlx`'s [`klein-conjugate-invariant`](../../../../../data/klein-conjugate-invariant/solution.md) proof (prepared with OpenAI Codex assistance), formalizing and extending the homogeneous strictification theorem of [Chapter 5, §5.3](../../../../../docs/05-computation.md#strict-homogeneous-certificates).

Import individual modules under `HodgeComputer.Constructions.StrictCertificate`. Each module places its declarations in `StrictCertificate.<Module>`.

## Main entry points

- **`StrictCertificate.Strict.strict_complex`** (`Strict.lean`): upgrades `HodgeComputer.HasCertificate F 1 A` over \(\mathbb{C}\) to a strict complex certificate with `Verify F A 6 1 D N 0`, `directional F N = A * D`, and `divergenceNumerator D N = 0`, where \(D\) is killed by \(\delta = \partial_{X_0} + \partial_{X_1}\).
- **`StrictCertificate.RationalDescent.strict_rational_of_certificate`** (`RationalDescent.lean`): for homogeneous sextics \(F, A \in \mathbb{Q}[X,Y]\) whose complex extensions satisfy `Prime F`, `F(1,1,0,0,0,0) ≠ 0`, and `HasCertificate F 1 A`, produces homogeneous \(D, N_0, \ldots, N_5 \in \mathbb{Q}[X,Y]\) satisfying both strict identities over \(\mathbb{Q}\) and verifying with zero quotient over \(\mathbb{C}\).
- **`StrictCertificate.RationalDescent.even_denominator_of_certificate`** (`RationalDescent.lean`): when additionally \(\tau(F) = F\) and \(\tau(A) = -A\), produces strict rational data with \(\tau(D) = D\) (even in \(Y\)), the first three numerators odd in \(Y\), and the last three even in \(Y\).

## Modules

- **Directional pseudo-division and strictification:** `DirectionalOrder`, `Division`, `Axis`, `Cut`, `StrictData`, `Defect`, `RadialCorrection`, `Strict`.
- **Zariski specialization and rational descent:** `CoeffMap`, `SpecializeCoefficients`, `Multiple`, `RationalProjection`.
- **Block-sign averaging and combined descent:** `Sign`, `Average`, `RationalDescent`.

Build the top-level entry point with:

```bash
lake build HodgeComputer.Constructions.StrictCertificate.RationalDescent
```
