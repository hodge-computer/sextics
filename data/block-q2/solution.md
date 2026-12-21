# The coefficient forced by a binary denominator

Put \(x=X_0,\ y=Y_0,\ z=(X_1,X_2,Y_1,Y_2)\), with \(z_4=Y_2\). Write
\[
D=x^6+2x^4\cdot y^2-x^2\cdot y^4+y^6,\qquad
F=D+\sum_{i=1}^4 z_i^6,\qquad
A=a\cdot x\cdot y^{11}+b\cdot x\cdot y^5\cdot z_4^6.
\]
For a degree-thirteen field \(N\) impose
\[
2N(F)=A\cdot D,\qquad D\cdot\operatorname{div}N=N(D).
\]
Here is a small linear system that determines the allowed pairs \((a,b)\).

Project onto the character of \(A\) under independent sign changes of \(x,y\) and multiplication of each \(z_i\) by sixth roots of unity. This loses no solutions for \((a,b)\) because \(F,D\) are invariant and the two operations on \(N\) commute with these changes of coordinates. Thus for each variable \(t\) we need only the degree-thirteen monomials \(m\) in \(N(t)\) for which \(m/t\) has odd exponents of \(x,y\) and exponents divisible by six for every \(z_i\).

Use one column per such monomial, recording coefficients in the pair of polynomials
\[
\bigl(2m\cdot\partial_t F,\ D\cdot\partial_t m-m\cdot\partial_t D\bigr).
\]
Append the two columns \((-x\cdot y^{11}\cdot D,0)\) and \((-x\cdot y^5\cdot z_4^6\cdot D,0)\) for \(a,b\). Equating coefficients gives \(126\) rows and \(138+2\) columns. Rational row reduction gives rank \(113\), and the projection of the kernel onto its last two coordinates is the line
\[
610a+87b=0.
\]
For \(a=1\) this gives \(b=-610/87\). The [`witness.json`](witness.json) tuple gives one solution at this ratio. The denominator is coprime to \(F\) since \(F\) is monic in \(z_1\) and \(D\) is independent of \(z_1\). [`Solution.lean`](Solution.lean) checks this zero-quotient certificate.
