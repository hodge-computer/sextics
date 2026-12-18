This target isolates the obstruction that distinguishes a **block swap** from a block sign. Put \(U=X+Y\), \(V=X-Y\). Then

\[
F=\frac{1}{2}\cdot\bigl(f(U)+f(V)\bigr),\qquad \tau(U,V)=(V,U).
\]

The equation is linearly split, but its involution exchanges the summands. The all-target block-sign theorem therefore does not apply. [Chapter 3A, §§3A.4–3A.6](../../docs/03a-split-and-k3.md) separates the supported joining and elliptic pieces from a remaining exterior square of the primitive cohomology of the K3 double plane \(w^2=f\).

This particular target actually reaches that remaining sector. At \(q=1\), the book's projector retains the two pure-block terms, with

\[
B(U)=\frac{1}{64}\cdot A(U,U)=\frac{1}{64}\cdot U_0^2\cdot U_1^2\cdot U_2^2.
\]

The projected numerator is \(B(U)-B(V)\). Unlike a target that projects to zero, this one really reaches the K3 summand. Modulo \(5\), the partials of \(f\) are fifth powers, so the exponents two in \(B\) show that its projection survives. Smooth Jacobian complete intersections have constant Hilbert function, carrying this conclusion to characteristic zero.

The geometric remainder is \(\Lambda^2 H^2(w^2=f)_{\mathrm{prim}}\), with Hodge numbers \((19,172,19)\) in degrees \((3,1),(2,2),(1,3)\). Algebraic Kuga–Satake correspondences settle important special families, as discussed in §3A.6, but this particular K3 double plane \(S_2: w^2 = f(z_0,z_1,z_2)\) is maximally generic with respect to those mechanisms: the \(10\times 10\) middle catalecticant of \(f\) has rank nine with unique apolar cubic \(u_1 u_2^2\), forcing \(\operatorname{Aut}_{\mathrm{PGL}_3(\mathbb C)}(C_f)=\{1\}\) for the branch sextic \(C_f=\{f=0\}\); van Luijk's two-prime method at the ordinary good primes \(p=13\) and \(p=17\) (corroborated by height-two good reduction at \(p=11\)) proves exact geometric Picard rank \(\rho(\overline{S_2})=1\), hence \(\operatorname{Pic}(S_{2,\mathbb C})=\mathbb Z H\) (\(H^2=2\)) and full unpolarized automorphism group \(\operatorname{Aut}(S_{2,\mathbb C})=\langle\iota\rangle\cong\mathbb Z/2\) (generated solely by the covering involution \(\iota\)). In particular, \(S_{2,\mathbb C}\) carries no \((-2)\)-curves, no elliptic fibrations, and no extra symplectic or non-symplectic automorphisms, placing it strictly outside the §3A.6 order-three family and any algebraic Kuga–Satake family requiring \(\rho\ge 2\) or branch-curve symmetries. Moreover, \(\operatorname{End}_{\mathrm{Hdg}}(T(S_2))=\mathbb Q\) (where \(T(S_2)=H^2(S_2,\mathbb Q)_{\mathrm{prim}}\) has rank \(21\)), so Zarhin's theorem gives Hodge group \(\operatorname{Hg}(S_2)=\operatorname{SO}(T(S_2))\cong\operatorname{SO}_{21}\); since \(\Lambda^2(\mathrm{std}_{21})\cong\mathfrak{so}_{21}\) is irreducible over \(\mathbb C\), the \(210\)-dimensional exterior square \(\Lambda^2 T(S_2)\) has no proper nonzero \(\mathbb Q\)-Hodge substructures.

A supporting correspondence for this target—even one confined to the single fixed surface \(S_2\)—must therefore support the entire \(210\)-dimensional exterior square \(\Lambda^2 T(S_2)\) (requiring \(h^{2,0}\ge 19\)), rather than peeling off a smaller special sub-structure from hidden K3 geometry. Unlike the elliptic-companion pieces of level \(\le 1\), the \(p_g=1\) K3 fibers leave \(\Lambda^2 T(S_2)\) in Hodge level \(2\) with no known [level-dropping Kummer descent](../../docs/03-geometric-support.md#level-dropping-kummer-descents-and-the-boundary-residue-complex). Solving this example would illuminate the generic remainder left over after the known elliptic mechanism, or else supply a direct algebraic certificate in \(\mathcal N^1\) bypassing Kuga–Satake correspondences altogether.

The Hessian symmetrizer space has dimension two, so the \(U/V\) splitting is the only nontrivial linear decomposition. A linear change cannot turn the block swap into a block-sign presentation. No general existence proof for this remaining class is asserted here.
