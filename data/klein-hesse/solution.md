# Move from Klein monomials to Hesse coordinates
Define
\[
r=X_0\cdot X_1\cdot X_2,\quad U=X_0^3\cdot X_1^2,\quad V=X_1^3\cdot X_2^2,\quad W=X_2^3\cdot X_0^2,\quad p=U+V+W.
\]
The active sextic is the cyclic Klein form with deformation \(\kappa\cdot r^2\). The monomial map exposes a Hesse relation among \(U,V,W\). Its logarithmic and complementary Euler fields can be transported back by a rational monomial Piola formula.

For this branch the polar divisor is
\[
D_\kappa=(\kappa^2-3\kappa+9)r^3\cdot f_\kappa-p^3.
\]
At \(\kappa=2\), the coefficient is \(7\), and \(D\) has degree fifteen. The numerator degree is therefore sixteen. This is the \(\kappa=2\) specialization of the displayed formula; formulas valid only at \(\kappa=0\) must not be substituted here.

## Why the target is a difference
The construction uses the nontrivial Fourier directions of the cyclic monomial triple. These span zero-sum combinations such as \(U-V\), multiplied by permitted passive linear factors. The sum direction behaves differently. The displayed target lies in the served packet, and the transported field satisfies the two strict identities after the complementary Euler correction.

The Piola step accounts for the Jacobian density of the monomial map. It is essential for divergence; merely replacing variables in a field would lose that density. Rational simplification then cancels the auxiliary monomial denominators, leaving the stated polynomial numerator over \(D_\kappa\).

## Scope
This branch serves a six-dimensional packet of zero-sum targets at the stated parameter, not every individual cyclic monomial. The separate rational Klein entry treats an individual monomial by a different, higher-degree trace construction. The degree-fifteen witness in [`witness.json`](witness.json) contains the expanded rational tuple—eleven terms in each active component and three zero components—and is verified in [`Solution.lean`](Solution.lean).
