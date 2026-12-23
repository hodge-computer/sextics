Three independent cube maps leave just **one conjugate pair of characters** beyond the junior quotients. Together they define a single rational sector. This sharpens the [single cubic cover](../cyclic-triple-residual/why.md) by giving the remaining character a concrete surface model.

Let \(D=\mu_3^3\) act on \((X_2,Y_1,Y_2)\), and write residue characters as triples modulo three. A zero entry gives descent through that coordinate. Two opposite entries give descent through the simultaneous rotation by \(\omega=e^{2\pi\cdot i/3}\) in those coordinates. The respective ages along the fixed coordinate sections are \(1/3\) and \(2/3\), so [finite-quotient support](../../docs/03-geometric-support.md#finite-quotients-beyond-reflections) applies. This covers all triples except \((1,1,1)\) and its conjugate. Moving one factor illustrates the boundary. Replacing \(X_0^3\cdot Y_0^3\) by \(X_0^2\cdot X_2\cdot Y_0^3\) gives \((2,1,1)\), which is served. For the stated target the numerator is fixed by \(D\), and the volume contributes \((1,1,1)\).

Project to \([x:y:a]=[X_0:X_1:Y_0]\). On a base chart put
\[
(u,v,w)=(X_2^3,Y_1^3,Y_2^3),\qquad z=X_2\cdot Y_1\cdot Y_2.
\]
These generate the invariants of the kernel of the product character in \(D\). With \(s=5/7\), the compactified generic fiber of this quotient in \(\mathbb P^4_{u,v,w,t,z}\) is
\[
\begin{aligned}
u^2+v^2+w^2+s\cdot(x\cdot a^2\cdot u+y^2\cdot a\cdot v+x^2\cdot a\cdot w)\cdot t+R\cdot t^2&=0,\\
z^3&=u\cdot v\cdot w,\\
R&=x^6+y^6+a^6+s\cdot(x\cdot y^3\cdot a^2+x\cdot y\cdot a^4).
\end{aligned}
\]
It is a triple cover of a quadric branched in three plane conics. The quadric and all coordinate sections obtained by setting any subset of \(u,v,w\) to zero are transverse, as one sees already at \([1:0:0]\). The six pairwise intersections give six \(A_2\) singularities. Adjunction and the Koszul resolution of this \((2,3)\) complete intersection give trivial canonical bundle and zero irregularity, so the minimal resolution is a K3 surface.

There is extra structure on this K3 surface. Over the geometric generic point, each conic is a section of either ruling of the quadric. A general ruling line lifts to an elliptic curve of \(j=0\), since its triple cover has three simple branch points. The branch configuration on the quadric nevertheless varies. On the conic \(u=0\), put \(\beta=s\cdot y^2\cdot a\) and \(\gamma=s\cdot x^2\cdot a\). The squared pairing of the lines \(v=0,w=0\) for the inverse conic matrix, divided by their two self-pairings, is
\[
\frac{\beta^2\cdot\gamma^2}{(4R-\beta^2)\cdot(4R-\gamma^2)}.
\]
This projective invariant vanishes at \([1:0:0]\) and is generically nonzero.

The remaining rotation \(z\mapsto\omega\cdot z\) acts on its holomorphic two-form by \(\omega\), by the complete-intersection residue formula. This is precisely the requested character. The global sign moves the base by \(a\mapsto-a\), so it supplies no further projector on a general fiber. The [surface-fiber argument](../../docs/03-geometric-support.md#surface-fibers-with-algebraic-second-cohomology) stops at this one holomorphic line. The coincidence of characters limits the fiberwise projector. It does not determine what survives after taking cohomology over the base.

Counting exponents from zero to four in degrees \(6,12,18\), with odd total \(Y\)-degree and all three deck exponents divisible by three, gives Hodge dimensions \((26,50,6)\) for the selected character in the sign-invariant part. Modulo five the partials are the six fifth powers, so the numerator survives and the counts lift by complete intersection base change.

Together with the conjugate character the Hodge dimensions are \((32,100,32)\). **A divisor supporting any nonzero complex class in this pair supports the whole \(164\)-dimensional sector.**

For [divided Frobenius](../../docs/03-geometric-support.md#37-divided-frobenius-and-support-on-a-fixed-fourfold) take \(f=7F\) and \(p=13,17,43\). To check smoothness put \(c=s\cdot(x\cdot a^2,y^2\cdot a,x^2\cdot a)\). At a common zero of the partials each deck cube is zero or \(-c_j/2\). Substitution leaves the partials of \(4R-\sum_{j\in I}c_j^2\) up to scale, where \(I\) indexes the second choices. For all eight subsets the degree-eight monomial multiples of these three partials span the \(105\)-dimensional space of forms of degree thirteen at each prime.

The two de Rham spaces are defined over \(\mathbb Q\) by their exponents on \(X_2,Y_1,Y_2\), respectively all zero or all one modulo three. In the first space eliminate the four monomials containing fifth powers by \(a\cdot f_x,a\cdot f_y,x\cdot f_a,y\cdot f_a\). The second needs no reduction. At \(17\) both maps between the spaces have rank six. On the first space the irreducible factor degrees of the characteristic polynomial are
\[
 \begin{array}{c|l}
 p&\text{degrees}\\ \hline
 13&1,1,5,19\\
 43&12,14 .
 \end{array}
\]
The only common subset sums are \(0,26\), so the maps at \(17\) force every nonzero [Galois span on top](../../docs/03-geometric-support.md#38-galois-spans-and-individual-supports) to have dimensions \((26,6)\). The only possible multiplicity greater than one is two, with top dimensions \((13,3)\). But \(\det(tI-C_{13})\) on the first space is \(-2t\bmod t^2\). The simple zero test would require a degree-thirteen factor, impossible from the first row. The unequal dimensions give the zero-or-full alternative in type \((3,1)\) without imposing deck stability.

For [the middle piece](../../docs/03-geometric-support.md#the-middle-piece) use \(p=17\) and the same exponent tests in degree twelve. The two lists of odd monomials have lengths \(265\) and \(103\). In the dual coordinates indexed by these lists the successive dimensions are
\[
 (50,50)\longrightarrow(44,24)\longrightarrow(18,18)\longrightarrow(12,0)\longrightarrow(0,0).
\]
This excludes a nonzero geometric subspace of type \((2,2)\).

Thus the [degree-twelve pencil](solution.md) supplies support for the whole pair through the single residue with numerator \(X_0^3\cdot Y_0^3\). In particular this sector contains no nonzero rational Hodge class, since any such supported class would be [algebraic](../../docs/03-geometric-support.md#degree-four-hodge-classes). Adjoining the junior quotient supports and a hyperplane gives support for **all of \(H^4(X,\mathbb Q)^\tau\)**, hence [certificates at both pole orders](../../docs/01-certificates.md#the-hypersurface-and-its-targets).

The full projective linear group preserving the equation is \(D\times\langle\tau\rangle\). Indeed, the fifteen nonzero unordered second partials are independent, each having a monomial unique to it. Thus the rank of \(b\mapsto\partial_b\partial_c F\) counts the variables in the support of \(c\) together with all variables sharing a term with them. Rank three singles out exactly the three deck axes. Their permutation preserves the complementary coordinate plane as well, since adding core forms to deck coordinates would create fifth-power cross terms. The cubic coefficients \(x\cdot a^2,y^2\cdot a,x^2\cdot a\) recover the three core coordinates by repeated factors. The arrows from repeated to simple factors, \(a\to x,y\to a,x\to a\), have no permutation symmetry. Comparing coefficients now gives the stated diagonal group. Its only involution is \(\tau\), and an element whose cube is \(\tau\) and which fixes one block pointwise has eigenvalue \(-1\) somewhere on the opposite block. This excludes the [cyclic-six family](../../docs/04-known-locus-and-frontier.md#a-cyclic-six-family-and-complementary-quotients). The character kernel has order eighteen, and every nonidentity element has age at least one on every fixed stratum. The same independence and the connected variable graph force every Hessian symmetrizer to be scalar, excluding a linear direct sum.

The [quadratic-net theorem](../../docs/03c-quadratic-nets.md) misses both orientations. The \(X\)-quadrics span all binary quadrics in \(x,y\), with a common base point. A \(Y\)-net must contain \(a^2\). Its two other generators must restrict to independent quadrics on \(a=0\) for basepoint-freeness. Their three products remain independent there, so every quartic in the net algebra vanishing on the line is divisible by \(a^2\). The coefficient \(a\cdot Y_2^3\) of \(x^2\), up to scale, violates this condition.
