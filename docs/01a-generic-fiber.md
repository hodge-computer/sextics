# 1A. Cohomology of the generic fiber

[Previous: certificates](01-certificates.md) · [Contents](README.md) · [Next: explicit constructions](02-explicit-constructions.md)

Suppose a fourfold is fibered over a curve. A rational four-form can be written as \(dt\wedge\omega\), where \(\omega\) is a three-form on the generic fiber. A primitive for \(\omega\) gives one for the four-form. There is a second possibility. The class of \(\omega\) can be the derivative of a family of nonzero three-dimensional cohomology classes. This distinction persists over bases of any dimension.

We shall compute the image at the generic point in two steps. For classes coming from a projective variety only the middle cohomology of the generic fiber enters the calculation. Even there, allowing poles in a primitive can kill classes that survive differentiation within projective cohomology.

## 1A.1 Integration in two steps

Let \(k\subset E\subset L\) be finitely generated field extensions in characteristic zero, of successive transcendence degrees \(b,r\). Put \(n=b+r\) and
\[
M=H^r_{\mathrm{dR}}(L/E)=\Omega^r_{L/E}/d_{L/E}\Omega^{r-1}_{L/E}.
\]
A derivation of \(E/k\) acts on \(M\) by Lie differentiation along any lift to \(L\). Two lifts differ by a vertical derivation \(v\). On a relative top form its Lie derivative is \(d_{L/E}\iota_v\), so the action is independent of the lift. Brackets of lifts are lifts of brackets. These rules give a flat connection \(\nabla\), the Gauss–Manin connection at the generic point. For a space \(V\) with such a connection write
\[
H^i_\nabla(E,V)=H^i(\Omega^\bullet_{E/k}\otimes_E V,\nabla).
\]
The differential sends \(\theta\otimes v\) to \(d\theta\otimes v+(-1)^{\deg\theta}\theta\wedge\nabla v\). The cohomology is a vector space over \(k\).

**Top-degree formula.** Exterior product, with base differentials first, induces a canonical isomorphism
\[
\boxed{\quad H^n_{\mathrm{dR}}(L/k)\simeq H^b_\nabla(E,M).\quad}
\]

*Proof.* Choose separating transcendence bases \(t_1,\ldots,t_b\) of \(E/k\) and \(x_1,\ldots,x_r\) of \(L/E\). Their coordinate derivations extend uniquely and commute on \(L\). A top form is a multiple of \(dt_1\wedge\cdots\wedge dt_b\wedge dx_1\wedge\cdots\wedge dx_r\). Differentiating forms missing one of the \(dx_j\) first divides out the vertical derivatives, leaving \(\Omega^b_{E/k}\otimes_E M\). Differentiating those missing one of the \(dt_i\) then divides out precisely \(\nabla(\Omega^{b-1}_{E/k}\otimes_E M)\). The product of a base top form with any lift of a relative top form is independent of the lift. This and the independence of the connection prove canonicity. ∎

In particular, over a one-dimensional base with separating coordinate \(t\), the equation for \(dt\wedge\omega\) is
\[
[\omega]=\nabla_{\partial_t}v,\qquad v\in M.
\]
Vanishing of \([\omega]\) suffices but is unnecessary. On a constant elliptic curve with regular differential \(\alpha\ne0\), the relative class of \(\alpha\) is nonzero, but \(dt\wedge\alpha=d(t\alpha)\). The distinction explains the scope of tests by periods on a fiber.

If \(L'/L\) is finite, trace on forms commutes with \(d\) and with the connection. Indeed one may extend the same coordinate derivations and differentiate the sum over embeddings. Trace after pullback is multiplication by the degree. These identities permit finite changes of coordinates and descent at either step.

## 1A.2 The image from a projective fiber

Suppose \(T/E\) is smooth, projective and geometrically integral of dimension \(r\), with function field \(L\). Restriction to the generic point gives a subspace with connection
\[
P=H^r_\eta(T/E)\ \subset\ M.
\]
Here \(P\) is the [image defined in Chapter 1](01-certificates.md#restriction-to-the-generic-point). Naturality of the Gauss–Manin connection under restriction gives its stability. The space \(P\) is finite-dimensional over \(E\), even when \(M\) is infinite-dimensional.

**Definition.** The image from the projective fiber is
\[
I(T/E/k)=\operatorname{im}\bigl(H^b_\nabla(E,P)\longrightarrow H^b_\nabla(E,M)\bigr).
\]
For fixed \(k\subset E\subset L\) this subspace is independent of the smooth projective model. On a common resolution, pullback and proper pushforward induce the same identifications over the open on which both projections are isomorphisms. Hence the image \(P\) in \(M\) is the same for both models.

The map inside this definition need not be injective. Writing \(Q=M/P\), exactness of the sequence of complexes gives
\[
I(T/E/k)=H^b_\nabla(E,P)\big/\partial H^{b-1}_\nabla(E,Q).
\qquad\text{(1)}
\]
To compute \(\partial\), lift a closed form with coefficients in \(Q\) to one with coefficients in \(M\), and differentiate. The result has coefficients in \(P\). Different lifts change it by a derivative in \(P\).

**Middle degree theorem.** Write \(H^n_{\mathrm{dR}}(T/k)\) for the hypercohomology of the complex of forms on \(T\) relative to \(k\), allowing differentials of the elements of \(E\). Under the top-degree formula,
\[
\operatorname{im}\bigl(H^n_{\mathrm{dR}}(T/k)\longrightarrow H^n_{\mathrm{dR}}(L/k)\bigr)
= I(T/E/k).
\]
In particular, if \(T\) is the generic fiber of a dominant morphism from a smooth projective \(n\)-fold \(X/k\) to a base with function field \(E\), then
\[
H^n_\eta(X/k)\ \subseteq\ I(T/E/k).
\]
A class defined over the generic fiber may have poles above the boundary of the base, which accounts for the inclusion in the last assertion.

*Proof.* Filter the absolute complex on \(T\) by the number of base differentials. The graded complexes in column \(a\) are \(\Omega^a_{E/k}\otimes_E\Omega^\bullet_{T/E}[-a]\). The first differential is the Gauss–Manin connection, giving
\[
E_2^{a,j}=H^a_\nabla(E,H^j_{\mathrm{dR}}(T/E))
\ \Longrightarrow\ H^{a+j}_{\mathrm{dR}}(T/k),\qquad 0\le a\le b .
\qquad\text{(2)}
\]
This is the construction of [Katz–Oda](https://www.its.caltech.edu/~matilde/GaussManinKatzOda.pdf), applied at the generic point. One can form the filtration on a finite affine Čech cover. On restriction to the field, differentiation of a relative form in lifted coordinates gives exactly the action of §1A.1.

Let \(h\) be the absolute first Chern class of an ample line bundle on \(T\). It acts on (2) by cup product, with action on the graded terms given by the relative ample class. Hard Lefschetz on \(T/E\) gives horizontal isomorphisms
\[
h^\ell:H^{r-\ell}_{\mathrm{dR}}(T/E)\xrightarrow{\sim}H^{r+\ell}_{\mathrm{dR}}(T/E).
\]
One may check them over \(\mathbb C\) after descending the polarized variety to a finitely generated subfield. The primitive decomposition is horizontal as well, since it is defined by kernels and images of these powers.

For clarity, the [Lefschetz argument of Deligne](https://www.numdam.org/articles/10.1007/BF02698925/) gives degeneration at \(E_2\) as follows. Suppose the preceding differentials from page two on vanish. On a primitive summand in row \(j\le r\), \(h^{r-j+1}\) is zero. It is injective on the target row \(j-l+1\) of \(d_l\) for \(l\ge2\), by the split Lefschetz decomposition. Since \(d_l\) commutes with \(h\), it kills that primitive summand and hence all its translates. They span the page.

Now consider total degree \(n\). In column \(a<b\) the row is \(r+b-a\). Every graded class in this position is \(h^{b-a}\) times a class in column \(a\), row \(r-(b-a)\), with a negative row understood as zero. By degeneration lift the latter class in the same filtration step and subtract its product with \(h^{b-a}\). This moves the given class one step deeper in the filtration without changing its restriction to \(L\), where every line bundle is trivial.

Only column \(b\) remains. Its term is \(H^b_\nabla(E,H^r_{\mathrm{dR}}(T/E))\). It maps onto \(H^b_\nabla(E,P)\) because the de Rham complex of \(E/k\) ends in degree \(b\). Restricting to the field gives the map in the definition of \(I\), by functoriality of the filtration. This proves equality. For the last assertion restrict first from \(X\) to \(T\). ∎

The subtraction in this proof is important. Vanishing on one graded piece of a filtration does not force a class to vanish. Here the unwanted pieces are removed by actual classes that vanish at the generic point.

### Fiberwise support

Let a finite group act over the base and let \(e\) be an idempotent in its rational group algebra. The construction commutes with \(e\), so
\[
eH^n_\eta(X/k)\ \subseteq\
\operatorname{im}\bigl(H^b_\nabla(E,eP)\longrightarrow H^b_\nabla(E,eM)\bigr).
\qquad\text{(3)}
\]
In particular \(eP=0\) suffices.

**Relative support theorem.** Let \(X\) be smooth projective over \(\mathbb C\), of dimension \(n\), and let \(X\dashrightarrow B\) have smooth geometrically integral generic fiber of dimension \(r\) on a resolution. Suppose the group acts over \(B\). If \(eH^r(T_t,\mathbb Q)\) is supported on a divisor for very general smooth fibers, then \(eH^n(X,\mathbb Q)\) is supported on a divisor.

*Proof.* Resolve the map equivariantly. Pullback under the resolution is injective on the generic image, since it acts by the identity on the function field. To see that \(eP=0\), choose a countable algebraically closed field of definition for the family and action. Choose a complex point \(t\) satisfying the support hypothesis and generic over this field. The isomorphism of the fields of definition given by evaluation at \(t\) extends to an abstract isomorphism \(\overline{\mathbb C(B)}\simeq\mathbb C\), since both algebraically closed fields have the same transcendence degree over those countable subfields. It identifies the geometric generic fiber with \(T_t\) after transport of scalars.

By Chapter 1 the projected de Rham classes vanish on an affine open of that fiber. The open and primitives for a finite basis descend to a finite extension of \(E=\mathbb C(B)\). Trace gives vanishing in \(M\) over \(E\). Now apply (3) and Chapter 1. ∎

The conclusion uses only the restriction of middle cohomology on the fiber. It requires neither a choice of divisors varying continuously over the base nor a correspondence representing the projector on a product of divisors.

## 1A.3 Moving points on a curve

Suppose \(r=1\), \(b\ge1\), and write \(C=T\). For a closed point \(p\in C\) put \(E_p=\kappa(p)\). The residue sequence gives an exact sequence of spaces with connection
\[
0\longrightarrow H^1_{\mathrm{dR}}(C/E)
\longrightarrow H^1_{\mathrm{dR}}(L/E)
\xrightarrow{\operatorname{res}}
\bigoplus_{p\in C^{(1)}} E_p
\xrightarrow{\sum\operatorname{Tr}_{E_p/E}} E\longrightarrow0.
\qquad\text{(4)}
\]
Indeed for finitely many punctures this is the logarithmic residue sequence. The last map is degree on point classes under the trace identification \(H^2_{\mathrm{dR}}(C/E)=E\). Taking the direct limit gives (4). To check compatibility with differentiation, split the punctures over a finite extension. At each point choose a local parameter \(u\) and lift a base derivation keeping \(u\) fixed. The coefficient of \(du/u\) differentiates as a scalar. Independence of the lift and finite trace give the assertion over \(E\).

Thus \(P=H^1_{\mathrm{dR}}(C/E)\) and \(Q\) is the kernel of the trace sum in (4). It consists of finite residue data of degree zero. In particular
\[
H^{b-1}_\nabla(E,Q)=
\ker\left(\bigoplus_p H^{b-1}_{\mathrm{dR}}(E_p/k)
\xrightarrow{\sum\operatorname{Tr}}H^{b-1}_{\mathrm{dR}}(E/k)\right).
\]
Here the trace sum is split by any fixed closed point, dividing by its degree. A tuple of closed forms representing a class in the kernel can therefore be chosen to have trace sum zero as forms.

**Moving-point criterion.** Given a class of \(H^{b+1}_{\mathrm{dR}}(C/k)\), subtract an ample multiple as in §1A.2 to put it in the last column \(H^b_\nabla(E,H^1_{\mathrm{dR}}(C/E))\). Write \(\xi\) for the resulting class. Its restriction to \(L\) vanishes if and only if
\[
\xi=\partial[(\eta_p)_p]
\qquad\text{(5)}
\]
for finitely many closed \((b-1)\)-forms on the point fields with trace sum zero.

This is (1) and (4). More explicitly, after a finite splitting extension one can lift a residue vector of sum zero by a differential of the third kind, a relative one-form with at most simple poles and the indicated residues. Existence follows from the residue sequence for \(\Omega^1_{C/E}(\log S)\) on a proper curve, where \(S\) contains the punctures. In the presence of \((b-1)\)-form coefficients, lift each coefficient in a basis of \(\Omega^{b-1}_{E/k}\) in this way. Differentiate the lift with the connection and descend by normalized trace. Closedness of the \(\eta_p\) is exactly what makes the new residues zero. Varying the lift changes the result by a derivative with coefficients in \(H^1_{\mathrm{dR}}(C/E)\).

### Identification with Gysin maps

Under the inclusion of the last column of (2) into \(H^{b+1}_{\mathrm{dR}}(C/k)\), the right side of (5) is the sum of the Gysin images of \([\eta_p]\) from the points, with the sign fixed by the residue convention. Here points are taken on \(C/E\), so over a model of the base they are multisections.

To see this directly, take the lift above in
\[
\Omega^{b-1}_{E/k}\otimes_E H^0(C,\Omega^1_{C/E}(\log S)).
\]
Lift it locally on an affine cover to absolute logarithmic \(b\)-forms, writing the logarithmic factor last. Their differences have \(b\) base differentials. Their exterior derivatives have \(b\) base differentials as well, and are regular because the residues are closed. These differences and derivatives form the Čech–de Rham cocycle for the residue connecting map, that is, the sum of Gysin maps. In column \(b\) they compute the connection applied to the relative lift, which is the connecting map in (1). This proves the identification.

### Which motions contribute?

Suppose after a finite extension the residue tuple is \((n_p\eta)_p\) for a common closed form \(\eta\) and integers \(n_p\) of sum zero. If \(\sum n_p[p]\) is torsion in the Jacobian, its boundary vanishes. Indeed choose \(f\) with \(\operatorname{div} f=m\sum n_p[p]\) for some \(m>0\). The lift
\[
\frac1m\,\eta\wedge d\log f
\]
is already closed as an absolute form. Normalized trace gives the assertion before base change. Thus one can discard such directions, and also tuples with exact coefficients by (4).

The opposite behavior occurs even on a constant curve.

Let \(C_0\) be a smooth projective curve of positive genus over \(k=\mathbb C\). Put \(E=k(C_0)\) and take the constant curve \(C=(C_0)_E\). The generic point of the base defines a moving \(E\)-point \(p\) on \(C\). Choose a constant point \(o\). The residues \(+1,-1\) at \(p,o\) have nonzero boundary in
\[
H^1_{\mathrm{dR}}(E/k)\otimes_k H^1_{\mathrm{dR}}(C_0/k).
\]
Indeed the corresponding divisor on \(C_0\times C_0\) is the diagonal minus \(C_0\times\{o\}\). Its fiber degree is zero. Its middle Künneth component acts by the identity on \(H^1(C_0)\) and survives restriction in the first factor by (4). Yet its class dies on restriction to the function field of the product. Consequently testing exactness using only derivatives of classes on the complete fiber would miss even the diagonal.

[Chapter 2](02-explicit-constructions.md#moving-point-currents-on-a-cubic-cover) computes (5) by rational functions on a cyclic cover. [Chapter 4](04-known-locus-and-frontier.md#47-plane-sections-and-moving-points) applies it to the invariant cohomology problem by projecting a sextic fourfold onto a three-dimensional base.
