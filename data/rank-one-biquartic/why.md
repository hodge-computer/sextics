This equation is a controlled departure from the all-target split theorem:

\[
F=f(X)+g(Y)+t\cdot L(X)^2\cdot M(Y),\qquad t=\frac57.
\]

The entire mixed component has block bidegree \((4,2)\) and tensor rank one. There is no \((2,4)\) component. At \(t=0\), the elliptic-companion theorem of [Chapter 3A](../../docs/03a-split-and-k3.md) supplies every allowed certificate. The nonzero coupling preserves global parity while removing the product decomposition on which that theorem relies.

The quotient geometry gives a precise way to study what changed. Over \(\mathbb P^2_X\times\mathbb P^2_Y\), use the squared relative block scale to write the fiber equation as the binary cubic

\[
a\cdot s^3+b\cdot s^2\cdot u+d\cdot u^3=0,
\]

where \(a=f(X)\), \(b=t\cdot L(X)^2\cdot M(Y)\), and \(d=g(Y)\). Its discriminant is

\[
-d\cdot\bigl(4\cdot b^3+27\cdot a^2\cdot d\bigr).
\]

The square factor in \(L\) and the absence of a second mixed coefficient make this a much more structured perturbation than a general sextic. But the branch locus now varies with both blocks: one cannot simply reuse the fixed elliptic contraction from the split case. Producing an actual support correspondence across this deformation is the unresolved step, not checking that the equation retains a particular bidegree.

A first avenue is to analyze the divisors \(L=0\), \(M=0\), and the discriminant factor, where the cover degenerates in controlled ways. A contact or trace construction would have to verify its Gysin image or the full rational-field identity; degeneracy alone is not a certificate. The target \(A=X_0^3\cdot Y_0^3\) keeps the same balanced block degrees that make the undeformed split geometry accessible.

Reduction modulo \(5\) proves smoothness. There are no coordinate reflections and the Hessian symmetrizer space is scalar, so the deformation cannot be undone by a linear coordinate change restoring a \(3+3\) split. More sharply, the \(10\times 10\) middle catalecticants of \(f(X)\) and \(g(Y)\) each have rank nine with unique apolar cubics \(X_1 X_2^2\) and \(Y_0 Y_1^2\), forcing trivial projective automorphism groups \(\operatorname{Aut}_{\mathrm{PGL}_3(\mathbb C)}(C_f)=\operatorname{Aut}_{\mathrm{PGL}_3(\mathbb C)}(C_g)=\{1\}\) for the plane sextics \(C_f=\{f=0\}\) and \(C_g=\{g=0\}\) and trivial block-linear symmetry \(\operatorname{Aut}_{\mathrm{PGL}_3(X)\times\mathrm{PGL}_3(Y)}(X)=\langle\tau\rangle\). Although the mixed \((4,2)\) contraction has rank one, \(F\) lies in neither orientation of the [Chapter 3C quadratic-net theorem](../../docs/03c-quadratic-nets.md): any basepoint-free net containing \(L\) (or \(M\)) would make \(f|_{L=0}\) (or \(g|_{M=0}\)) a cubic in two binary quartics on \(\mathbb P^1\), whereas both degree-twelve restrictions have full Galois group \(S_{12}\) over \(\mathbb Q\). Finally, the \(66\)-dimensional projective rank-one biquartic family \(\{f(X)+g(Y)+L(X)^2 M(Y)\}\) is weight-four Higgs irreducible on all of \(H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\) of type \((208,866,208)\) in the sense of [§4.4](../../docs/04-known-locus-and-frontier.md#44-a-generic-support-criterion) and [§3D.8](../../docs/03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family): any dominating correspondence family over this deformation locus supporting a single \(Y\)-even \((3,1)\)-class must support the entire \((208,866,208)\) sector and satisfy \(h^{2,0}\ge 208\). No certificate for the nonzero value \(t=5/7\), or general existence theorem covering it, is supplied here.

The precise boundary of the [common quadratic construction](../../docs/03b-weighted-threefolds.md#3b16-two-moving-parameters-and-a-common-quadratic-form) with the binary pair in the second block can be read from \(g\) and \(M\). Since \(M\) has rank three, matching the \((4,2)\) term requires a splitting \(Y=(a,b,u)\) with \(M=M_2(a,b)+c\cdot u^2\), \(M_2\ne0\), and after rescaling \(T=L+\lambda\cdot u^2\). Indeed the coefficient of binary degree two must supply a nonzero multiple of \(L^2\). Vanishing of the \((2,4)\) term then forces \(B_4=0\) and \(\lambda=0\), by its respective binary degrees four and two. Thus \(g=g_6(a,b)+d\cdot u^6\) in the same splitting. Conversely this simultaneous decomposition suffices. Here the automorphism groups exclude the required reflection in either orientation.
