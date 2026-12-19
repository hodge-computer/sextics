The [coupled Fano construction](../reflection-coupled-fano/solution.md) supplies an explicit weighted conic, a nonsingular deformation system, and a polynomial primitive on the quotient by \(Y_2\mapsto-Y_2\). Here the sextic is unchanged, but the target is \(A=X_0^3\cdot Y_0^3\), which is even in \(Y_2\). The example tests the target boundary of a successful construction on exactly the same geometry.

The residue volume changes sign under the reflection. The served target \(X_0^3\cdot Y_2^3\) is odd, so its residue descends; the present target has the opposite residue character. Under \(\tau\) and the reflection \(Y_2\mapsto-Y_2\), the primitive \(\tau\)-invariant middle cohomology \((208,866,208)\) splits into the served \(Y_2\)-odd sector \((82,374,82)\) and the complementary \(Y_2\)-even target sector \((126,492,126)\). Equivalently, the map \(u=Y_2^2\) has Jacobian density \(2Y_2\). Changing the polynomial source on the quotient changes the even factor multiplying that density, but cannot produce this target. The [reflection theorem](../../docs/03-geometric-support.md) therefore gives no existence conclusion for the selected class.

The [cubic-cover criterion](../../docs/01-certificates.md#the-cubic-cover) expresses the same character boundary in the residue field. On \(X_0=1\), put \(Y=t(1,y,z)\), \(s=t^2\), \(k=z^2\), and write \(F=g(s)=as^3+bs^2+cs+d\). Its coefficients belong to \(E_0=\mathbb C(X_1,X_2,y,k)\), and the numerator is \(A=t^3\). For \(g(\theta)=0\), the prescribed residue is
\[
\frac{\theta(b\theta+c)}{2\sqrt{k}\,g'(\theta)^3}
\,dX_1\wedge dX_2\wedge dy\wedge dk.
\]
The cubic coefficient has trace zero, while \(k^{-1/2}\) records the complementary reflection character. The resulting connection is the trace-zero cubic connection tensored with \(d-\tfrac12d\log k\).

Exact curation checks rule out a linear direct-sum decomposition, the subset Euler formulas, and serving junior quotients among the projective diagonal symmetries. The sole coordinate reflection is the one just discussed. These checks concern specified mechanisms; they do not exclude hidden nondiagonal geometry or an unrelated denominator. Smoothness follows from the same good reduction as for the companion. The shared real slice makes the two targets directly comparable, but supplies no evidence about their certificates.

The challenge is to cross a character boundary after the quotient's curve construction and integration are already understood. It asks for the unrestricted certificate, with no imposed denominator degree, and does not assert that nonexistence is plausible.
