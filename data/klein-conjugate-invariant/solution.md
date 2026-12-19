# The conjugate Klein invariant sector via a double-octic chart and matrix factorization

We prove existence of a pole-one polynomial certificate for the protected instance [`instance.rec`](instance.rec) (`klein-conjugate-invariant`, with \(F=F_5\), \(q=1\), and \(A=Q^3\), where \(Q=\sum_{i=0}^2 X_i \cdot Y_i\)) without expanding a polynomial tuple or searching for coefficients. A dihedral \(D_4\) quotient inside \(\mathrm{PGL}_2(\mathbb F_7)\times\langle\tau\rangle\) introduces a deck involution whose composite with an order-eight symmetry gives a map to a pencil of double octic threefolds over the real cubic field \(\mathbb Q(\zeta_7)^+\). Applying the general double-octic twisted-divergence theorem of [Chapter 3B, §3B.13](../../docs/03b-weighted-threefolds.md#3b13-double-octic-threefolds-matrix-factorizations-and-deck-involution-descent) (formalized in [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) over [`TwistedDeRham`](../../formal/lean/HodgeComputer/Constructions/TwistedDeRham/README.md)) proves `Submission.certificate` in [`Solution.lean`](Solution.lean).

## The dihedral chart over \(\mathbb Q(\zeta_7)^+\)

Write \(z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\) and let \(h\in\mathbb C\) be a root of the cubic

\[
h^3+h^2-2h-1=0,
\]

the minimal polynomial of \(2\cos(2\pi/7)\) generating the real cubic field \(K'=\mathbb Q(\zeta_7+\zeta_7^{-1})\). As derived in [Chapter 3B, §3B.13](../../docs/03b-weighted-threefolds.md#3b13-double-octic-threefolds-matrix-factorizations-and-deck-involution-descent), an order-eight symmetry \(g\in\mathrm{PGL}_2(\mathbb F_7)\) (negating the residue class) and an involution \(j\in\mathrm{PSL}_2(\mathbb F_7)\) with \(jgj=g^{-1}\) give a subgroup \(G=\langle g^2,j\rangle\cong D_4\) fixing the class. On the double-cover quotient \(X_5/G\), the deck involution \(\delta\) also acts by \(-1\), so quotienting by \(\delta g\) yields a pencil of double octic threefolds with residual sign involution \(\beta=\delta\tau\).

In the original variables, the explicit coordinate chart over \(K'\) uses three symmetric \(3\times3\) matrices \(R,S,M\) (written \([c_{00},c_{01},c_{02},c_{11},c_{12},c_{22}]\) for the upper triangle in row order):

\[
\begin{aligned}
R&=[h^2+3h+4,\ 2h^2-h-6,\ 2-3h^2-2h,\ 9-3h^2-2h,\ h^2+3h-3,\ 2h^2-h+1],\\
S&=[5h^2+h-8,\ 3h^2+2h-2,\ 3-h^2-3h,\ 3-h^2+4h,\ 6-2h^2+h,\ 5-4h^2-5h],\\
M&=[h^2-h-2,\ h-2,\ h^2-4,\ h^2+2h-1,\ -h^2-h-1,\ 3-2h^2-h].
\end{aligned}
\]

Define the quadratic invariants \(a=X^{\mathsf T}RX\), \(b_0=Y^{\mathsf T}RY\), \(c=X^{\mathsf T}RY\), \(U=X^{\mathsf T}SX\), \(V=Y^{\mathsf T}SY\), together with \(L=b_0-a\), \(W=U-V\), and pencil parameter \(\lambda=W/L\). Set \(s=F\) and

\[
p=(x,y,u,v)=\frac{1}{14}\bigl(-2(a+b_0),\ U+V,\ 4c,\ 14Q-c\bigr).
\]

Under \(\beta(x,y,u,v)=(x,y,-u,-v)\), the pairing quadric is the \(\beta\)-odd linear form \(Q=T=v+u/4\), so \(A=T^3\) is \(\beta\)-odd.

## The squared Jacobian and branch octic

Let \(J=\partial(s,\lambda,x,y,u,v)/\partial z\) be the chart Jacobian matrix and \(j=\det J\). Introduce the angular form \(m=Y^{\mathsf T}MX\) and the directional derivative \(\omega=(MX,-MY)\cdot\nabla F\). Direct polynomial verification establishes:

1. \(ab_0=c^2\), hence \(14^2 r=4L^2\) where \(r=x^2-u^2\) ([`KleinAngular.lean`](KleinAngular.lean));
2. the intermediate map \((F,a,b_0,U,V,14Q)\) has six signed complementary first-row minors equal to \(-4\cdot 14^3 c m(MX,-MY)\), giving determinant \(-4\cdot 14^3 c m\omega\) ([`KleinMinor.lean`](KleinMinor.lean), [`KleinRadial.lean`](KleinRadial.lean));
3. differentiating \(ab_0=c^2\) gives determinant \(-8/(14^4 c)\) for the passage from \((F,a,b_0,U,V,14Q)\) to \((s,\lambda,p)\), yielding \(j=16m\omega/7\) ([`KleinPencilJac.lean`](KleinPencilJac.lean), [`KleinDiscriminant.lean`](KleinDiscriminant.lean)).

Over \(k=\mathbb C(\lambda)\), define the \(\beta\)-even forms \(d,P,E\) of degrees \(2,3,6\) in \(p\) by

\[
\begin{aligned}
d&=v^2-\tfrac{1}{2}y^2+\tfrac{1}{8}\lambda^2 r,\qquad \kappa=7(3\lambda+5),\\
a_2&=20yu+(5x-2y)v,\qquad c_1=20\lambda u-(19\lambda+5)v,\\
b_2&=20\lambda(xy+8uv)+(20+68\lambda)y^2-320(1+\lambda)v^2-\kappa\lambda^2 r,\\
E&=7\bigl(rb_2^2+256d(\kappa r v c_1-a_2^2)\bigr),\\
P&=8x^3-200x^2y+540xy^2+520y^3-26xu^2+320xuv-1600xv^2\\
 &\quad+180yu^2-320yuv-640yv^2+r\lambda\bigl(60x+220y-\lambda(225x+90y)\bigr),
\end{aligned}
\]

and set \(H=d(P^2+E)\in k[p]_8^+\) (even) and \(G=256 d T^3 P\in k[p]_8^-\) (odd) ([`KleinBranch.lean`](KleinBranch.lean)). Clearing powers of \(L\) via \(14^2 r=4L^2\) ([`KleinBranchValue.lean`](KleinBranchValue.lean)) reduces the squared Jacobian identity to two polynomial checks of degrees four and twelve:

\[
m^2=28d,\qquad 7\bigl((256F-P)^2+E\bigr)=1024\omega^2,
\]

proved in [`KleinAngular.lean`](KleinAngular.lean) and [`KleinEnergy.lean`](KleinEnergy.lean) by reducing coefficients in the basis \(1,h,h^2\) modulo \(h^3+h^2-2h-1=0\), dehomogenizing at \(Y_2=1\), and invoking the shared [`PolynomialEncoding`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/README.md) Kronecker and hybrid grid-Kronecker checkers ([`KleinRadix.lean`](KleinRadix.lean), [`KleinTangent.lean`](KleinTangent.lean), [`KleinGrid.lean`](KleinGrid.lean)). Combining them in [`KleinMatch.lean`](KleinMatch.lean) gives

\[
j^2=H+F\,r_0,\qquad A\,r_0+2G=F\,s_0,
\]

with \(r_0=d(65536F-512P)\) and \(s_0=65536 d T^3\).

## Primality, open-set regularity, and certificate closure

Three target-specific verifications discharge the remaining hypotheses of [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md):

1. **Target binding and primality ([`KleinPlane.lean`](KleinPlane.lean), [`KleinInput.lean`](KleinInput.lean)).** The sextic expression equals `HodgeSubmission.F` definitionally (`rfl`), and `HodgeSubmission.A` equals \(Q^3\). Restricting \(F\) to the plane \(X_0=1\), \(Y=0\) with \(s=X_1\), \(t=X_2\) yields \(s^5-5t^2s^2+t^5s+t\), which is Eisenstein in \(s\) at \(t\). Further restricting to the line \(s=t\) preserves total degree six, preventing any nontrivial factor from becoming a unit on the plane and proving `Prime F` via [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md).
2. **Nonvanishing on the hypersurface ([`KleinPoint.lean`](KleinPoint.lean), [`KleinOpen.lean`](KleinOpen.lean)).** Evaluating at \(z_0=(0,0,1,0,0,2)\) gives \(F(z_0)=0\), \(\partial_{X_1}F(z_0)=1\) (hence \(F\nmid\partial_{X_1}F\) for homogenization), and

   \[
   L(z_0)=3(2h^2-h+1),\quad c(z_0)=2(2h^2-h+1),\quad m(z_0)=2(3-2h^2-h),\quad \omega(z_0)=63(h^2+h+1).
   \]

   Explicit Bézout identities against \(h^3+h^2-2h-1\) show all four values are nonzero, so the chart coordinates and \(j^{-1}\) lie in the local ring \(\mathcal O_{(F)}\).
3. **Pullback and certificate closure ([`KleinCriterion.lean`](KleinCriterion.lean), [`Solution.lean`](Solution.lean)).** Applying `DoubleOctic.Tower.embed` embeds \(k(p)=\mathbb C(\lambda)(x,y,u,v)\) into \(\mathcal O_{(F)}\) compatibly with the inverse-Jacobian derivations, forcing \(H\neq0\) automatically since \(j^2\equiv H\pmod F\) is a unit in \(\mathcal O_{(F)}\). `DoubleOctic.Lift.of_chart` invokes `DoubleOctic.Octic.first` (solving \(\mathcal D_H(w)=-G/H\) unconditionally even for the reducible branch octic \(H=d(P^2+E)\)), pulls back \(b=J^{-1}(T^3,0,w)\), clears denominators, and homogenizes via `ResidueCalculus.HomogeneousCertificate` to establish `Submission.certificate`.

For the whole pencil the [dihedral sector theorem](../../docs/03b-weighted-threefolds.md#proof-of-the-dihedral-sector-theorem) applies as follows. One can take \(g\) generating a nonsplit torus of order eight in \(\mathrm{PGL}_2(\mathbb F_7)\). Field conjugation on \(\mathbb F_{49}\) inverts this torus modulo scalars. It and its product with \(g\) are involutions in opposite determinant square classes, so take \(j\) to be the one in the simple subgroup. Use the linear representation by the two dual blocks and their exchange. On the first block \(r=g^2\) has eigenvalues \(1,i,-i\), since it has order four, determinant one and is conjugate to its inverse. Choose \(x_+\) of eigenvalue \(i\), put \(x_-=jx_+\), and take \(a\) on the fixed line of \(r\). Then \(ja=-a\) by the determinant. With \(\epsilon^2=i\), take \(b=ga\) and \(y_\pm=\epsilon^{\mp1}gx_\pm\). These are the coordinates of the theorem, since \(g\) exchanges the two blocks and \(jgj=g^{-1}\).

The \((3,3,3)\) sector of the [Klein pencil](why.md) is fixed by the simple subgroup and \(\tau\), and negated by the other coset. It is contained in the \((18,60,18)\) sector of the theorem on every smooth member. This cohomological statement uses the pole-two argument in the book. The formal submission proves the indicated pole-one certificate at \(t=5\) directly.

## Module map

- **Shared libraries:** [`TwistedDeRham`](../../formal/lean/HodgeComputer/Constructions/TwistedDeRham/README.md) (twisted de Rham connection and singular specialization), [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) (4×4 scalar-square moving matrix factorization, mod-8 two-prime propagation, squared-Jacobian Piola pullback, and chart tower), [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md), and [`PolynomialEncoding`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/README.md).
- **Cubic-field polynomial checkers:** [`KleinRadix.lean`](KleinRadix.lean), [`KleinTangent.lean`](KleinTangent.lean), [`KleinGrid.lean`](KleinGrid.lean).
- **Dihedral chart and squared Jacobian:** [`KleinAngular.lean`](KleinAngular.lean), [`KleinEnergy.lean`](KleinEnergy.lean), [`KleinMinor.lean`](KleinMinor.lean), [`KleinRadial.lean`](KleinRadial.lean), [`KleinPencilJac.lean`](KleinPencilJac.lean), [`KleinDiscriminant.lean`](KleinDiscriminant.lean), [`KleinBranch.lean`](KleinBranch.lean), [`KleinBranchValue.lean`](KleinBranchValue.lean), [`KleinMatch.lean`](KleinMatch.lean).
- **Target binding, open set, and closure:** [`KleinCriterion.lean`](KleinCriterion.lean), [`KleinPlane.lean`](KleinPlane.lean), [`KleinInput.lean`](KleinInput.lean), [`KleinPoint.lean`](KleinPoint.lean), [`KleinOpen.lean`](KleinOpen.lean), [`Solution.lean`](Solution.lean).

## Credits

Prepared by `fqlx` with OpenAI Codex assistance and Lean Beam for prototyping. The [motivation](why.md) describes the \(\mathrm{PGL}_2(\mathbb F_7)\times\langle\tau\rangle\)-invariant Klein pencil and its \((3,3,3)\) sector. The two-prime arithmetic propagation strategy builds on [`cycle-q2`](../cycle-q2/solution.md) by `fqlx` and [`four-plus-two-residual`](../four-plus-two-residual/solution.md) by `benediamond`. Earlier Klein computations by `fqlx` and `kejace` in the [instance discussion](https://github.com/hodge-computer/sextics/discussions/299) motivated the moving presentation.
