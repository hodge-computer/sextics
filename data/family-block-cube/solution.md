# An osculating cube for a binary cubic
The active cubic is \(p(s)=s^3+s^2+2\cdot s+3\), corresponding to the displayed homogeneous block in \(X_0^2,Y_0^2\). At the family parameter \(\theta=0\), the osculating cube is
\[
C=\frac{(2\cdot X_0^2+9\cdot Y_0^2)^3}{243}.
\]
The construction completes it to
\[
D=C+Y_1^6+\frac{1681}{1701}\cdot Y_2^6,
\qquad A=X_0^3\cdot Y_0^3.
\]
The unusual last coefficient is forced by the pencil compatibility. It should not be replaced by one merely because the denominator would look simpler.

## How contact controls the completion
The osculating cube is chosen to match the binary cubic and its first derivative at the selected parameter. The pencil joining the cube and the original cubic therefore contains a prescribed double-contact member. The spectator channels must occur at the compatible degeneration parameters of that pencil. This converts the geometric choice into exact rational coefficient relations.

Once \(D\) is fixed, solve for homogeneous degree-seven numerators on the degree-compatible character supports. The exact witness in [`witness.json`](witness.json) gives one such solution. Both \(N(F)=A\cdot D\) and \(D\cdot\operatorname{div}N=N(D)\) are imposed; the latter is not inferred from the contact picture alone. The non-diagonal block in \(X_1,X_2\) is passive for the adapted construction.

## What the parameter conditions mean
This card is one legal specialization of a parameterized block-cube family. In particular, failure of a simplified fixed denominator only excludes that shape. That witness, verified in [`Solution.lean`](Solution.lean), supplies the actual rational certificate for the displayed target, with no claim that all binary cubics use the same osculating parameter or spectator weights.
