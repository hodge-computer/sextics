# 3. Fibrations and moving points

[Previous: geometric support](02-geometric-support.md) · [Contents](README.md) · [Next: rational constructions](04-explicit-constructions.md)

Divisor support is detected by the generic image ([@generic-image]). A fibration lets us study this image through relative cohomology on the fibers and differentiation along the base. Rational primitives may also have poles on the fibers; the middle degree theorem and the moving-point criterion describe these contributions.

## 3.1 The image from the projective fiber

The intrinsic object is the generic image of the total space. Choosing a fibration gives an auxiliary space in which to study it. We first construct the auxiliary space from forms on the base with coefficients in the cohomology of the fiber.

Let \(k\subset E\subset L\) be finitely generated field extensions in characteristic zero, of successive transcendence degrees \(b,r\). Put \(n=b+r\) and
\[
M=H^r_{\mathrm{dR}}(L/E)=\Omega^r_{L/E}/d_{L/E}\Omega^{r-1}_{L/E}.
\]
Assume that \(L/E\) admits a smooth projective geometrically integral model \(T\). The inclusion
\[
P=H^r_\eta(T/E)\ \subset\ M
\]
respects the Gauss–Manin connections over \(E/k\). The space \(P\) is finite-dimensional over \(E\), even when \(M\) is infinite-dimensional. For an \(E\)-vector space \(V\) with flat connection write
\[
H^i_\nabla(E,V)=H^i(\Omega^\bullet_{E/k}\otimes_E V,\nabla).
\]

::: definition fiber-image Image from the projective fiber

For the tower \(k\subset E\subset L\) put
\[
\boxed{\displaystyle
 I(T/E/k)=\operatorname{im}\bigl(H^b_\nabla(E,P)\longrightarrow H^b_\nabla(E,M)\bigr)}.
\]

:::

Thus we take base \(b\)-forms with coefficients in \(P\) and identify two when their difference is the covariant derivative of a \((b-1)\)-form with coefficients in \(M\). The extra freedom is in the primitive. It can have poles on \(T\) even when the class to be integrated comes from projective cohomology.

The space \(I(T/E/k)\) depends only on the tower \(k\subset E\subset L\). Indeed, on a common resolution of two projective models, pullback and proper pushforward restrict to the identity on a common dense open. Hence the images \(P\) in \(M\) agree.

### Integration in two steps

A derivation of \(E/k\) acts on \(M\) by Lie differentiation along any lift to \(L\). Two lifts differ by a vertical derivation \(v\), whose Lie derivative on a relative top form is \(d_{L/E}\iota_v\). Thus the action is independent of the lift. Brackets of lifts are lifts of brackets, giving flatness. The differential on a form with coefficients is
\[
\nabla(\theta\otimes v)=d\theta\otimes v+(-1)^{\deg\theta}\cdot \theta\wedge\nabla v.
\]

::: proposition top-degree-formula Top-degree formula

Exterior product, with base differentials first, induces a canonical isomorphism
\[
H^b_\nabla(E,M)\xrightarrow{\sim} H^n_{\mathrm{dR}}(L/k).
\]

:::

*Proof.* Choose separating transcendence bases \(t_1,\ldots,t_b\) of \(E/k\) and \(x_1,\ldots,x_r\) of \(L/E\). Their coordinate derivations extend uniquely and commute on \(L\). A top form is a multiple of \(dt_1\wedge\cdots\wedge dt_b\wedge dx_1\wedge\cdots\wedge dx_r\). Differentiating forms missing one of the \(dx_j\) first divides out the vertical derivatives, leaving \(\Omega^b_{E/k}\otimes_E M\). Differentiating those missing one of the \(dt_i\) then divides out precisely \(\nabla(\Omega^{b-1}_{E/k}\otimes_E M)\). The product of a base top form with any lift of a relative top form is independent of the lift. This and the independence of the connection prove canonicity. ∎

In particular, over a one-dimensional base with separating coordinate \(t\), the equation for \(dt\wedge\omega\) is
\[
[\omega]=\nabla_{\partial_t}v,\qquad v\in M.
\]
For example, take \(E=k(t)\) and \(T\) the base change of an elliptic curve with regular differential \(\alpha\ne0\). The relative class of \(\alpha\) is nonzero, yet \(dt\wedge\alpha=d(t\cdot \alpha)\).

::: lemma trace-on-forms Trace and differentiation

For a finite extension \(L'/L\), trace on forms commutes with \(d\) and with the connection. Trace after pullback is multiplication by \([L':L]\). In particular, if the pullback of a form has primitive \(\beta\), then \([L':L]^{-1}\cdot \operatorname{Tr}_{L'/L}\beta\) is a primitive of the original form.

:::

*Proof.* Extend the same coordinate derivations and differentiate the sum over embeddings. For a form pulled back from \(L\), the summands are all equal. ∎

## 3.2 The middle degree theorem

The map defining \(I\) in [@fiber-image] need not be injective. Put \(Q=M/P\). The long exact sequence of the three complexes gives
\[
I(T/E/k)=H^b_\nabla(E,P)\big/\partial H^{b-1}_\nabla(E,Q).
\qquad\text{(1)}
\]
To compute \(\partial\), lift a closed form with coefficients in \(Q\) to one with coefficients in \(M\), and differentiate. The result has coefficients in \(P\). Different lifts change it by a derivative in \(P\).

::: theorem middle-degree Middle degree theorem

Write \(H^n_{\mathrm{dR}}(T/k)\) for the hypercohomology of the complex of forms on \(T\) relative to \(k\), allowing differentials of the elements of \(E\). Under the isomorphism of [@top-degree-formula],
\[
\operatorname{im}\bigl(H^n_{\mathrm{dR}}(T/k)\longrightarrow H^n_{\mathrm{dR}}(L/k)\bigr)
= I(T/E/k).
\]
In particular, for any smooth projective model \(X/k\) of \(L/k\),
\[
H^n_\eta(X/k)\ \subseteq\ I(T/E/k).
\]

:::

*Proof.* Filter the absolute complex on \(T\) by the number of base differentials. The graded complexes in column \(a\) are \(\Omega^a_{E/k}\otimes_E\Omega^\bullet_{T/E}[-a]\). The first differential is the Gauss–Manin connection, giving
\[
E_2^{a,j}=H^a_\nabla(E,H^j_{\mathrm{dR}}(T/E))
\ \Longrightarrow\ H^{a+j}_{\mathrm{dR}}(T/k),\qquad 0\le a\le b .
\qquad\text{(2)}
\]
This is the construction of [Katz–Oda](https://www.its.caltech.edu/~matilde/GaussManinKatzOda.pdf), applied at the generic point. One can form the filtration on a finite affine Čech cover. On restriction to the field, differentiation of a relative form in lifted coordinates gives exactly the action of [§3.1](#integration-in-two-steps). In particular restriction from projective cohomology to the generic point is horizontal.

Let \(h\) be the absolute first Chern class of an ample line bundle on \(T\). It acts on (2) by cup product, with action on the graded terms given by the relative ample class. Hard Lefschetz on \(T/E\) gives horizontal isomorphisms
\[
h^\ell:H^{r-\ell}_{\mathrm{dR}}(T/E)\xrightarrow{\sim}H^{r+\ell}_{\mathrm{dR}}(T/E).
\]
One may check them over \(\mathbb C\) after descending the polarized variety to a finitely generated subfield. The primitive decomposition is horizontal as well, since it is defined by kernels and images of these powers.

The [Lefschetz argument of Deligne](https://www.numdam.org/articles/10.1007/BF02698925/) gives degeneration at \(E_2\) as follows. Suppose \(d_2,\ldots,d_{l-1}\) vanish. On a primitive summand in row \(j\le r\), \(h^{r-j+1}\) is zero. It is injective on the target row \(j-l+1\) of \(d_l\) for \(l\ge2\), by the split Lefschetz decomposition. Since \(d_l\) commutes with \(h\), it kills that primitive summand and hence all its translates. They span the page.

Now consider total degree \(n\). In column \(a<b\) the row is \(r+b-a\). Every graded class in this position is \(h^{b-a}\) times a class in column \(a\), row \(r-(b-a)\), with a negative row understood as zero. By degeneration lift the latter class in the same filtration step and subtract its product with \(h^{b-a}\). This moves the given class one step deeper in the filtration without changing its restriction to \(L\), where every line bundle is trivial.

Only column \(b\) remains. Its term is \(H^b_\nabla(E,H^r_{\mathrm{dR}}(T/E))\). It maps onto \(H^b_\nabla(E,P)\) because the de Rham complex of \(E/k\) ends in degree \(b\). Restricting to the field gives the map in the definition of \(I\), by functoriality of the filtration. This proves equality.

For the inclusion, resolve the rational map from \(X\) to a model of \(E\). Pullback leaves the class at the generic point unchanged. Restrict first to the smooth projective generic fiber of the resolution and apply the equality just proved. Its right side is independent of the model. ∎

::: example strict-inclusion Strict inclusion of the generic image

Take \(X=\mathbb P^1\times C_0\) with \(C_0\) the elliptic curve of §3.1. The pullbacks of the point classes of the two factors span \(H^2_{\mathrm{dR}}(X/k)\), so \(H^2_\eta(X/k)=0\). On the other hand \(dt/t\wedge\alpha\) represents a class in \(I\). Its residue at \(t=0\) is \([\alpha]\ne0\) up to sign, whereas the residue of an exact form is exact. The generic fiber allows poles over the boundary of the base.

:::

### Testing one class

::: corollary boundary-criterion Boundary criterion

Given \(u\in H^n_{\mathrm{dR}}(T/k)\), subtract the ample multiples in the proof of [@middle-degree] and project the remaining class in column \(b\) to
\[
\xi\in H^b_\nabla(E,P).
\]
The restriction of \(u\) to \(L\) vanishes if and only if \(\xi\in\partial H^{b-1}_\nabla(E,Q)\). For a class on \(X\) take \(u\) to be its restriction to the generic fiber after resolving the map to the base. This tests divisor support.

:::

*Proof.* Each subtracted class contains a factor \(h\) and therefore restricts to zero. The image of \(\xi\) in (1) is the restriction of \(u\), independently of all choices. ∎

### Certificates over a fibration

Let \(X=V(F)\subset\mathbb P^{n+1}_k\) be a smooth hypersurface of degree \(d\ge2\), with \(n\ge1\). For \(1\le q\le n\) and a homogeneous numerator \(A\) of degree \(d\cdot (q+1)-(n+2)\), let \(\rho_A\) be the [generic residue](01-support-and-certificates.md#14-restriction-to-the-generic-point). Choose a tower \(k\subset E\subset L=k(X)\) as in [§3.1](#31-the-image-from-the-projective-fiber), with base coordinates \(t_1,\ldots,t_b\) and smooth projective generic fiber \(T/E\) of dimension \(r=n-b\). Write \(\rho_A=dt_1\wedge\cdots\wedge dt_b\wedge\omega\) with \(\omega\) a relative top form.

::: corollary fibration-certificates The equation on the base

One has \([\rho_A]\in I(T/E/k)\), and a certificate exists exactly when
\[
[\omega]=\sum_{i=1}^b\nabla_{\partial_{t_i}}v_i,\qquad
v_i\in M=H^r_{\mathrm{dR}}(L/E).
\]

:::

*Proof.* Apply [@middle-degree] to the residue on \(X\) and [@top-degree-formula] to its restriction to \(L\). [@generic-residue] identifies vanishing of this restriction with certificate existence. Membership in \(I\) concerns the class modulo covariant derivatives on the base. A particular coefficient \([\omega]\) need not lie in \(H^r_\eta(T/E)\). ∎

### Fiberwise support

Let a finite group act over the base and let \(e\) be an idempotent in its rational group algebra. The construction commutes with \(e\), so
\[
eH^n_\eta(X/k)\ \subseteq\ eI(T/E/k)
=\operatorname{im}\bigl(H^b_\nabla(E,eP)\longrightarrow H^b_\nabla(E,eM)\bigr).
\qquad\text{(3)}
\]
In particular,
\[
eP=0\quad\Longrightarrow\quad eI(T/E/k)=0\quad\Longrightarrow\quad eH^n_\eta(X/k)=0.
\]

::: corollary relative-support Relative support

Let \(X\) be smooth projective over \(\mathbb C\), of dimension \(n\), and let \(X\dashrightarrow B\) have smooth geometrically integral generic fiber of dimension \(r\) on a resolution. Suppose the group acts over \(B\). If \(eH^r(T_t,\mathbb Q)\) is supported on a divisor for very general smooth fibers \(T_t\) of the resolution, then \(eH^n(X,\mathbb Q)\) is supported on a divisor.

:::

*Proof.* Resolve the map equivariantly. Pullback under the resolution is injective on the generic image, since it acts by the identity on the function field. To see that \(eP=0\), choose a countable algebraically closed field of definition for the family and action. Choose a complex point \(t\) satisfying the support hypothesis and generic over this field. The isomorphism of the fields of definition given by evaluation at \(t\) extends to an abstract isomorphism \(\overline{\mathbb C(B)}\simeq\mathbb C\), since both algebraically closed fields have the same transcendence degree over those countable subfields. It identifies the geometric generic fiber with \(T_t\) after transport of scalars.

The projected de Rham classes therefore vanish on an affine open of that fiber. The open and primitives for a finite basis descend to a finite extension of \(E=\mathbb C(B)\). Trace gives vanishing in \(M\) over \(E\). By (3) the projected generic image of \(X\) vanishes, which gives the assertion by comparison. ∎

The proof uses only the vanishing of the generic image on the fiber. The supporting divisors on different fibers need not be chosen in a family.

### Surface fibers with algebraic second cohomology

::: corollary surface-fibrations Surface fibrations

In the setting of [@relative-support], suppose the fibers have dimension two. If on a smooth projective model \(T_t\) of a very general fiber one has
\[
eH^{2,0}(T_t)=0,
\qquad\text{then}\qquad eH^n_\eta(X)=0 .
\]
In particular, taking \(e=1\), the condition \(p_g(T_t)=0\) suffices for the whole middle cohomology, with no condition on \(q(T_t)\).

:::

*Proof.* Use an equivariant resolution. The projector is rational, so it kills \(H^{0,2}\) as well. Lefschetz's \((1,1)\) theorem makes \(eH^2(T_t,\mathbb Q)\) algebraic. Apply [@relative-support]. ∎

::: remark surface-examples Ruled surfaces and invariant sectors

For example the conclusion applies to a ruled surface over a curve of positive genus. The same proof applies to a sector of a surface with \(p_g>0\) as soon as the projector kills its holomorphic forms. In the proof of [@paired-sign-sector] the two holomorphic forms have opposite nontrivial characters, and the invariant sector suffices.

:::

### Threefold fibers

::: corollary threefold-fibrations Threefold fibrations

In the setting of [@relative-support], suppose the fibers have dimension three. If on a smooth projective model \(T_t\) of a very general fiber the images of correspondences from curves
\[
H^1(C_i)(-1)\longrightarrow H^3(T_t)
\]
together span a space containing \(eH^3(T_t)\), then \(eH^n_\eta(X)=0\).

:::

*Proof.* Each correspondence is a cycle of dimension two on \(C_i\times T_t\). Its image in the threefold is contained in a divisor. Thus \(eH^3_\eta(T_t)=0\) and [@relative-support] applies. ∎

::: remark threefold-examples Threefolds with a supported sector

In dimension three, \(eH^{3,0}(T_t)=0\) still leaves types \((2,1),(1,2)\) to support. A surviving holomorphic three-form rules out support of the entire fiber sector. A particular class on \(W\) can still die under differentiation along the base or by [@boundary-criterion].

The negative sector in [@weighted-threefold] and the invariant sector in [@order-three-weighted] admit the required curve correspondences.

:::

## 3.3 Moving points on a curve

Suppose \(r=1\), \(b\ge1\), and write \(C=T\). For a closed point \(p\in C\) put \(E_p=\kappa(p)\).

::: proposition curve-residue-sequence Residues on a punctured curve

There is an exact sequence of spaces with connection
\[
0\longrightarrow H^1_{\mathrm{dR}}(C/E)
\longrightarrow H^1_{\mathrm{dR}}(L/E)
\xrightarrow{\operatorname{res}}
\bigoplus_{p\in C^{(1)}} E_p
\xrightarrow{\sum\operatorname{Tr}_{E_p/E}} E\longrightarrow0.
\qquad\text{(4)}
\]

:::

*Proof.* For finitely many punctures this is the logarithmic residue sequence. The last map is degree on point classes under the trace identification \(H^2_{\mathrm{dR}}(C/E)=E\). Taking the direct limit gives (4). To check compatibility with differentiation, split the punctures over a finite extension. At each point choose a local parameter \(u\) and lift a base derivation keeping \(u\) fixed. The coefficient of \(du/u\) differentiates as a scalar. Independence of the lift and finite trace give the assertion over \(E\). ∎

Thus \(P=H^1_{\mathrm{dR}}(C/E)\) and \(Q\) is the kernel of the trace sum in (4). It consists of finite residue data of degree zero. In particular
\[
H^{b-1}_\nabla(E,Q)=
\ker\left(\bigoplus_p H^{b-1}_{\mathrm{dR}}(E_p/k)
\xrightarrow{\sum\operatorname{Tr}}H^{b-1}_{\mathrm{dR}}(E/k)\right).
\]
Here the trace sum is split by any fixed closed point, dividing by its degree. A tuple of closed forms representing a class in the kernel can therefore be chosen to have trace sum zero as forms.

::: corollary moving-point-criterion Moving-point criterion

For \(u\in H^{b+1}_{\mathrm{dR}}(C/k)\) let \(\xi\in H^b_\nabla(E,H^1_{\mathrm{dR}}(C/E))\) be as in [@boundary-criterion]. The restriction of \(u\) to \(L\) vanishes if and only if
\[
\xi=\partial[(\eta_p)_p]
\qquad\text{(5)}
\]
for finitely many closed \((b-1)\)-forms on the point fields with trace sum zero.

:::

*Proof.* Apply [@boundary-criterion] with the description of \(Q\) in (4). Explicitly, after a finite splitting extension one can lift a residue vector of sum zero by a differential of the third kind, a relative one-form with at most simple poles and the indicated residues. Existence follows from the residue sequence for \(\Omega^1_{C/E}(\log S)\) on a proper curve, where \(S\) contains the punctures. In the presence of \((b-1)\)-form coefficients, lift each coefficient in a basis of \(\Omega^{b-1}_{E/k}\) in this way. Differentiate the lift with the connection and descend by normalized trace. Closedness of the \(\eta_p\) is exactly what makes the new residues zero. Varying the lift changes the result by a derivative with coefficients in \(H^1_{\mathrm{dR}}(C/E)\). ∎

### Identification with Gysin maps

::: proposition boundary-gysin

Under the inclusion of the last column of (2) into \(H^{b+1}_{\mathrm{dR}}(C/k)\), the right side of (5) is the sum of the Gysin images of \([\eta_p]\) from the points, with the sign fixed by the residue convention. Here points are taken on \(C/E\), so over a model of the base they are multisections.

:::

*Proof.* Take the lift used in [@moving-point-criterion] in
\[
\Omega^{b-1}_{E/k}\otimes_E H^0(C,\Omega^1_{C/E}(\log S)).
\]
Lift it locally on an affine cover to absolute logarithmic \(b\)-forms, writing the logarithmic factor last. Their differences have \(b\) base differentials. Their exterior derivatives have \(b\) base differentials as well, and are regular because the residues are closed. These differences and derivatives form the Čech–de Rham cocycle for the residue connecting map, that is, the sum of Gysin maps. In column \(b\) they compute the connection applied to the relative lift, which is the connecting map in (1). This proves the identification. ∎

### Which motions contribute?

::: corollary torsion-boundary Torsion divisors

Suppose after a finite splitting extension the residue tuple is \((n_p\cdot \eta)_p\) for a common closed form \(\eta\) and integers \(n_p\) of sum zero. If \(\sum n_p\cdot [p]\) is torsion in the Jacobian, its boundary vanishes.

:::

*Proof.* Choose \(f\) with \(\operatorname{div} f=m\cdot \sum n_p\cdot [p]\) for some \(m>0\). The lift
\[
\frac1m\cdot \eta\wedge d\log f
\]
is already closed as an absolute form. Normalized trace gives the assertion before base change. Thus one can discard such directions, and also tuples with exact coefficients by (4). ∎

::: example diagonal-boundary The diagonal gives a nonzero boundary

Let \(C_0\) be a smooth projective curve of positive genus over \(k=\mathbb C\). Put \(E=k(C_0)\) and take the constant curve \(C=(C_0)_E\). The generic point of the base defines a moving \(E\)-point \(p\) on \(C\). Choose a constant point \(o\). The residues \(+1,-1\) at \(p,o\) have nonzero boundary in
\[
H^1_{\mathrm{dR}}(E/k)\otimes_k H^1_{\mathrm{dR}}(C_0/k).
\]
Indeed the corresponding divisor on \(C_0\times C_0\) is the diagonal minus \(C_0\times\{o\}\). Its fiber degree is zero. Its middle Künneth component acts by the identity on \(H^1(C_0)\) and survives restriction in the first factor by (4). Yet its class dies on restriction to the function field of the product. Consequently testing exactness using only derivatives of classes on the complete fiber would miss even the diagonal.

:::

::: remark cubic-boundary Moving points on a cubic cover

For an explicit calculation of (5) on a cyclic cover, see [§4.10](04-explicit-constructions.md#moving-point-currents-on-a-cubic-cover).

:::

### Constant elliptic curves

On a constant elliptic curve, pairing (5) with a basis of the first cohomology gives two equations on the base. Take \(k=\mathbb C\) and \(C=(C_0)_E\) for an elliptic curve \(C_0\) with origin \(O\). Write
\[
 C_0:\ y^2=x^3+a\cdot x+c,\qquad
 \omega=\frac{dx}{2\cdot y},\qquad \theta=(x+s)\cdot \omega,\qquad s\in\mathbb C .
\]
The classes of \(\omega,\theta\) form a basis of \(H^1_{\mathrm{dR}}(C_0)\). Indeed \(\theta\) has just a double pole at \(O\), hence zero residue, so it represents a class by (4). A primitive of a nonzero linear combination would have at most a simple pole there and no other poles, so would be constant.

::: proposition elliptic-product Exactness on an elliptic product

Let \(\eta\in\Omega^b_{E/\mathbb C}\). The form \(\omega\wedge\eta\) is exact in \(E(C_0)\) if and only if over some finite extension \(E'/E\) one has
\[
 \eta=d\beta+\sum_i P_i^*\theta\wedge\kappa_i,\qquad
 \sum_i P_i^*\omega\wedge\kappa_i=d\gamma .
 \qquad\text{(6)}
\]
Here the \(P_i\in C_0(E')\) are finitely many nonconstant points and \(\beta,\gamma,\kappa_i\) are rational \((b-1)\)-forms over \(E'\) with \(d\kappa_i=0\). The sums may be empty.

:::

*Proof.* On the complete curve over \(E'\), cup first with \([\lambda]\in H^1_{\mathrm{dR}}(C_0)\) and integrate along the fiber. For a section \(P\) the projection formula gives
\[
 \pi_*\bigl([\lambda]\cup P_*[\kappa]\bigr)=P^*[\lambda]\cup[\kappa],
 \qquad \pi:(C_0)_{E'}\to\operatorname{Spec} E'.
\]
These operations can be computed over a smooth open of a model of \(E'\) and then restricted to its generic point. For nonconstant \(P\) the right side is \([P^*\lambda\wedge\kappa]\). Constant sections give zero since the pullback of the class factors through a point.

If the form is exact at the generic point, (5) and [@boundary-gysin] express \([\omega\wedge\eta]\) as a sum of such section classes after splitting the points. Indeed the product class is already in the last column of (2). Taking \(\lambda=\theta,\omega\) gives respectively \(\bigl(\int_{C_0}[\theta]\cup[\omega]\bigr)\cdot [\eta]\) and zero. Divide the coefficients by the nonzero pairing to obtain (6).

For the converse write \(P=(X,Y)\), \(\sigma_P=P^*\omega\), and set
\[
 K_P=\frac{y+Y}{x-X},\qquad T_P=K_P\cdot (\sigma_P-\omega).
\]
On the two copies of \(C_0\) let \(D,D_P\) be the vector fields dual to \(\omega\) on the respective factors. Then
\[
 (D+D_P)K_P
 =\frac{(3\cdot x^2+3\cdot X^2+2\cdot a)\cdot (x-X)+2\cdot (Y^2-y^2)}{(x-X)^2}=x-X .
\]
Pulling back in the second factor along \(P\) gives
\[
 dT_P=(x-X)\cdot \omega\wedge\sigma_P
     =\theta\wedge P^*\omega-\omega\wedge P^*\theta .
\]
Consequently \(-\omega\wedge\beta-\theta\wedge\gamma-\sum_i T_{P_i}\wedge\kappa_i\) is a primitive. Normalized trace descends it to \(E(C_0)\). ∎

### Elliptic curves with complex multiplication

The second equation in (6) can be eliminated when an endomorphism separates the two cohomology classes.

::: corollary cm-product Eliminating the second equation

Suppose \(C_0\) has complex multiplication. Choose \(\theta\) so that its class spans the eigenline complementary to \([\omega]\). Then
\[
 \omega\wedge\eta\text{ is exact in }E(C_0)
 \quad\Longleftrightarrow\quad
 \eta=d\beta+\sum_i P_i^*\theta\wedge\kappa_i,\qquad d\kappa_i=0
 \qquad\text{(7)}
\]
with the same conventions on fields and forms as in (6).

:::

*Proof.* Choose an endomorphism \(u\) acting on \(\omega\) by a nonreal scalar \(\lambda\). It acts on \(H^{0,1}\) by \(\mu=\overline\lambda\). For a unique \(s\), the class \([\theta]=[(x+s)\cdot \omega]\) lies in this eigenline, so \(u^*[\theta]=\mu\cdot [\theta]\). Restricting this equality of classes to the function field gives \(u^*\theta=\mu\cdot \theta+dh\) for some rational function \(h\) on \(C_0\). By the formula for \(dT_P\),
\[
 d\left(\frac{T_{uP}-\lambda\cdot T_P-h(P)\cdot \omega}{\lambda-\mu}\right)
 =\omega\wedge P^*\theta .
\]
Wedge these primitives with the closed \(\kappa_i\), add \(-\omega\wedge\beta\) and descend by normalized trace. Necessity follows from (6). ∎

::: example equianharmonic-product An elliptic curve with an automorphism of order three

On \(y^2=x^3+1\) take \(u(x,y)=(\rho\cdot x,y)\) with \(\rho\) a primitive cube root of unity. Then \(u^*\omega=\rho\cdot\omega\) and \(u^*(x\cdot\omega)=\rho^2\cdot x\cdot\omega\), so we can take \(s=h=0\). For \(P=(X,Y)\) this gives
\[
 d\left(\frac{T_{uP}-\rho\cdot T_P}{\rho-\rho^2}\right)
 =\omega\wedge\frac{X\cdot dX}{2\cdot Y}.
\]

Over the base \(E=\mathbb C(C_0)\) take \(P\) to be the generic point. Then \(P^*\theta\) remains nonexact after every finite extension by trace, yet \(\omega\wedge P^*\theta\) has a primitive with just one point term in (7).

:::

### Curve fibrations of fourfolds

Let \(f:W\to B\) be a surjective morphism from a smooth projective fourfold to a smooth projective threefold, with geometrically integral generic fiber \(C\). Write \(E=\mathbb C(B)\) and \(V=H^1_{\mathrm{dR}}(C/E)\). Call a class **vertically supported** for \(f\) if it vanishes on \(f^{-1}(U)\) for some nonempty open \(U\subset B\).

::: corollary vertical-support Vertical and arbitrary support

Let \(\alpha\in H^4(W,\mathbb C)\) and suppose \(f_*\alpha\) vanishes at the generic point of \(B\). Restriction to \(C\) then gives a canonical class
\[
\xi_f(\alpha)\in H^3_\nabla(E,V).
\]
It satisfies
\[
\begin{aligned}
\alpha\text{ is vertically supported}
 &\quad\Longleftrightarrow\quad \xi_f(\alpha)=0,\\
\alpha\text{ is divisor-supported}
 &\quad\Longleftrightarrow\quad \xi_f(\alpha)=0\ \text{in }I(C/E/\mathbb C).
\end{aligned}
\]
For \(\alpha\) of type \((3,1)\), the second test is equivalent to expressing \(\xi_f(\alpha)\) as a boundary of moving points with holomorphic two-form coefficients on smooth projective models of their point fields. For a rational Hodge class the two tests coincide and are equivalent to algebraicity.

:::

*Proof.* In the filtration (2) for \(H^4_{\mathrm{dR}}(C/\mathbb C)\) the only terms are the last column \(H^3_\nabla(E,V)\) and the quotient \(H^2_{\mathrm{dR}}(E/\mathbb C)\) in column two. The quotient map is fiber trace. Over the smooth locus it agrees with \(f_*\) by base change. Hence the restriction of \(\alpha\) lies in the last column, with no choice of a lift.

The absolute cohomology of \(C\) is the filtered direct limit of the cohomologies of \(f^{-1}(U)\). Indeed on a finite affine Čech cover over an affine base open, passage to the generic fiber localizes the complexes of absolute forms along the base. Taking cohomology commutes with this limit. This proves the first equivalence. Restriction further to the function field of \(C\) gives the second by [@middle-degree].

Suppose \(\alpha\) is supported and of type \((3,1)\). By [@gysin-description] and strictness, it is a sum of Gysin images of holomorphic two-forms on resolutions of divisors. Components with image in a proper closed subset of \(B\) disappear on restriction. Each remaining divisor cuts out a closed point of \(C\). Shrinking the base makes that multisection finite étale and identifies its resolution with it. Its Gysin map restricts to the point Gysin map. The sum of the traces of the resulting two-forms is zero since it represents the restriction of \(f_*\alpha\). Indeed it is the restriction of a holomorphic two-form on \(B\), and such forms inject into field cohomology by the Gysin description. Now apply [@boundary-gysin]. Conversely every such boundary vanishes in \(I\).

Finally \(f_*\) of a rational Hodge class is a rational \((1,1)\) class, so the trace hypothesis holds automatically. Divisor support gives algebraicity by [@degree-four]. Every codimension-two cycle on \(W\) has dimension two, so its image misses the generic point of \(B\). This gives vertical support. ∎

For a class with arbitrary trace, choose an ample class \(h\) of fiber degree \(d\). Replacing \(\alpha\) by \(\alpha-h\cup f^*f_*\alpha/d\) kills the trace by the projection formula and preserves the test for divisor support. The subtracted class is supported on a divisor and can itself have nonzero trace.

::: example diagonal-support A supported class requiring horizontal divisors

Let \(C_0\) be a curve of positive genus, \(o\in C_0\), and \(S\) a smooth projective surface with a nonzero holomorphic two-form \(\omega\). Project \(W=C_0\times C_0\times S\) onto \(B=C_0\times S\) by forgetting the second factor. The class
\[
\alpha=\bigl([\Delta_{C_0}]-[C_0\times\{o\}]\bigr)\boxtimes\omega
\]
has type \((3,1)\), has zero fiber trace and is supported on the union of two sections. It is not vertically supported. As in [@diagonal-boundary], the connection is constant and the middle Künneth component of the diagonal acts as the identity on \(H^1(C_0)\). Pairing the fiber factor of \(\xi_f(\alpha)\) by cup product with a nonzero holomorphic one-form \(\nu\) on \(C_0\) gives, up to sign, the restriction of \(\nu\boxtimes\omega\) to the generic point of \(B\). This holomorphic three-form survives by [@gysin-description]. Thus the diagonal gives a nonzero boundary in exactly the Hodge type occurring at pole order two on a sextic.

:::

### Elliptic quotients of the generic curve

Suppose a finite extension \(E'/E\) admits a nonconstant map \(g:C_{E'}\to (C_0)_{E'}\) to a constant elliptic curve. Use \(\omega,\theta\) as in [@elliptic-product]. Let \(\alpha\in H^4(W,\mathbb C)\) have type \((3,1)\) and suppose
\[
 g_*(\alpha|_{C_{E'}})=[\omega\wedge\eta]
 \quad\text{in } H^4_{\mathrm{dR}}((C_0)_{E'}/\mathbb C),
 \qquad \eta\in\Omega^3_{E'/\mathbb C}.
\]
The comparison is on the complete generic curve, where point classes are still visible.

::: proposition holomorphic-coefficients Holomorphic coefficients on an elliptic quotient

If \(\alpha\) is supported on a divisor \(Z\), the two equations of [@elliptic-product] hold after a further finite extension, with the \(\kappa_i\) holomorphic on smooth projective models. The points can be chosen among the images under \(g\) of the points cut out by the horizontal components of \(Z\) whose resolutions carry nonzero holomorphic two-forms.

:::

*Proof.* Apply [@gysin-description] to \(Z\) before extending the base. As in the proof of [@vertical-support], only horizontal components contribute on \(C\). Split their points and push their Gysin classes along \(g\). The resulting section classes have the same coefficients pulled back to the splitting field. These remain holomorphic by resolution of indeterminacies. The two pairings in the proof of [@elliptic-product] now give the assertion. ∎

In the first equation one may equivalently work over \(E'\) with traces from the individual point fields \(E_i=E'(P_i)\),
\[
 \eta=d\beta_0+\sum_i\operatorname{Tr}_{E_i/E'}(P_i^*\theta\wedge\kappa_i^0).
\]
Indeed take normalized trace from the splitting field and use transitivity. Each \(\kappa_i^0\) is the normalized trace to \(E_i\) divided by \([E_i:E']\). Trace preserves holomorphic forms, as one sees by resolving the corresponding generically finite map and pushing forward in type \((2,0)\).

If \(\eta\) is nonexact, some smooth projective model \(Y_i\) of \(E_i\) therefore admits a morphism \(P_i:Y_i\to C_0\) with
\[
 0\ne P_i^*\omega\wedge\kappa_i^0\in H^0(Y_i,\Omega^3_{Y_i}).
\]
Indeed \(\theta\) is a rational multiple of \(\omega\), so vanishing of all these wedges would make every trace term zero. Thus some \(\kappa_i^0\) restricts nontrivially to a general fiber of \(P_i\).

Given the trace identity with holomorphic coefficients, suppose \(C_0\) has complex multiplication and \([\theta]\) spans the eigenline complementary to \([\omega]\). Splitting the traces and applying [@cm-product] proves exactness on the elliptic product. This implies support on \(W\) whenever pulling back along \(g\) and tracing to \(C\) recovers a nonzero multiple of the original class at the generic point.

## 3.4 Plane sections and moving points

Projection from a line contained in a smooth sextic fourfold gives a rank-twelve test for an individual class. For an even sextic the center can be chosen invariant, and the test for invariant classes descends to a rational function field in three variables.

### Lines on the sextic

The scheme of lines on every sextic fourfold in \(\mathbb P^5\) is nonempty and connected by [Debarre and Manivel, Theorem 2.1(b)–(c)](https://arxiv.org/pdf/alg-geom/9611033#page=2), since \(\delta_-=\min\{8-7,5-2-1\}=1\). When the line scheme has the expected dimension, [Borcea, Theorem 4.1](https://msp.org/pjm/1990/143-1/pjm-v143-n1-p03-p.pdf#page=10) proves connectedness using the Koszul resolution on the Grassmannian.

For an even equation there is a direct construction. The line joining \([a:0]\) to \([0:b]\) lies on \(X\) precisely when the four bihomogeneous parts of \(F\) vanish at \((a,b)\). On \(\mathbb P^2\times\mathbb P^2\) with hyperplane classes \(h,k\) their intersection product is
\[
6\cdot h\cdot(4\cdot h+2\cdot k)\cdot(2\cdot h+4\cdot k)\cdot6\cdot k=720\cdot h^2\cdot k^2.
\]
This forces a common zero for every even equation. For a general even equation the four sections vary independently in base point free systems, so Bertini gives 720 reduced points. These are all the \(\tau\)-fixed lines on a general member, since a stable two-dimensional subspace either splits between the blocks or lies in one block, and the two fixed plane sextics contain no lines.

::: proposition even-sextic-lines Lines on a general even sextic

On a general even sextic the lines form a smooth connected curve and sweep out a surface.

:::

*Proof.* Away from the joins, one of the projections of the two-dimensional subspace to a coordinate block is injective. Pure sextics in that block then restrict onto all seven binary coefficients. Thus the incidence there is a projective bundle over an open of the Grassmannian, and generic smoothness gives smooth fibers of dimension \(8-7=1\) wherever nonempty.

At a join with coordinates \(x,y\) in the two blocks, the four normal partials of \(F\) restrict to two arbitrary \(y\)-even and two arbitrary \(y\)-odd binary quintics. This follows by taking the four terms linear in the normal coordinates. The differential of restriction sends four linear forms to the sum of their products with the corresponding quintics. It is onto for the choice
\[
x^5,\quad x^3\cdot y^2,\quad x^2\cdot y^3,\quad y^5.
\]
The four conditions at a join are independent, so the incidence of joins is a projective bundle over \(\mathbb P^2\times\mathbb P^2\) of the same dimension as the coefficient space. Its rank-deficient locus therefore misses a general equation. This proves smoothness of the curve also at the fixed lines. A curve of distinct lines sweeps a surface. ∎

::: remark union-of-lines The dimension of the union of the lines

On such a sextic the union of the lines has codimension two and cannot support a nonzero \((3,1)\) class. We use a single line as a center of projection. On complete intersections of index one, [@index-one-lines] uses the union itself as a divisor.

:::

### The residual quintic

For any smooth sextic \(X\), choose a line \(\ell\subset X\) and write the coordinates as \((x,y,z_0,z_1,z_2,z_3)\) with \(\ell=\{z=0\}\). Projection gives
\[
f:\widehat X=\operatorname{Bl}_\ell X\longrightarrow\mathbb P^3.
\]
The ambient blowup is a plane bundle. Over \(L=(1,u,v,w)\), write \(z=t\cdot L\) in its plane with coordinates \([x:y:t]\). Smoothness along \(\ell\) gives multiplicity one there, so the strict transform has equation
\[
G(x,y,t)=F(x,y,t\cdot L)/t=0 .
\]
The map is dominant since every residual plane quintic is nonempty. Generic smoothness and Bézout give a smooth geometrically integral plane quintic \(C\) over \(E=\mathbb C(u,v,w)\). Its genus is six, so \(V=H^1_{\mathrm{dR}}(C/E)\) has rank twelve.

::: corollary plane-section Plane-section criterion

For \(\alpha\in H^4(X,\mathbb C)\) let \(\xi_\ell(\alpha)\) denote restriction of its pullback to the generic curve, in \(H^3_\nabla(E,V)\). Then

- \(\xi_\ell(\alpha)=0\) exactly when the pullback is supported over a proper closed subset of \(\mathbb P^3\).
- \(\alpha\) is divisor-supported exactly when
  \[
  \xi_\ell(\alpha)=\partial[(\eta_p)_p]
  \]
  for a finite tuple of closed two-forms on the point fields with trace sum zero. For type \((3,1)\) one may require holomorphic two-forms on smooth projective models.
- For a rational class of type \((2,2)\), algebraicity is equivalent to \(\xi_\ell(\alpha)=0\).

:::

*Proof.* Apply [@vertical-support]. Its trace hypothesis holds for every class since \(H^2(\mathbb P^3)\) is generated by the hyperplane class. Divisor support is unchanged by pullback to the blowup by [@finite-transfer]. The displayed formula is [@moving-point-criterion]. ∎

One can also project from a line transverse to \(X\). Blowing up the six points of intersection gives six sections and the generic fiber is a smooth plane sextic by Bertini and transversality. Its genus is ten and the same criterion applies with rank twenty.

### Which points can contribute?

For the contained line, the exceptional divisor \(B\) is a \(\mathbb P^2\)-bundle over \(\ell\). On \(C\) it cuts out the single closed point \(p_\infty\) of degree five given by \(t=0\). Indeed the binary quintic \(G(x,y,0)\) is nonzero over \(E\), and the generic fiber of the integral divisor \(B\) is integral.

::: proposition residual-quintic-points Closed points on the residual quintic

The Picard group of \(C\) over \(E\) is generated by \(\mathcal O_C(1)\). Every closed point is cut out on \(C\) by a plane curve of degree \(m\) and has degree \(5m\). In the moving-point criterion each coefficient can be taken to have trace zero separately.

:::

*Proof.* A divisor on \(C\) extends by closure to a Cartier divisor on the smooth \(\widehat X\). By Lefschetz and the blowup formula, \(\operatorname{Pic}(\widehat X)\) is generated by the pullback \(H\) of the hyperplane class and by \(B\). Their difference is \(f^*\mathcal O(1)\), so both restrict to the plane class. A point \(p\) is therefore linearly equivalent to \(m\cdot p_\infty\), and the restriction sequence of the plane quintic lifts its defining section to a form of degree \(m\).

For a tuple \((\eta_p)_p\) with trace sum zero, put \(\beta_p=\operatorname{Tr}_{E_p/E}(\eta_p)/[E_p:E]\), where \(E_p=\kappa(p)\). Subtract the pullback of \(\beta_p\) at each \(p\). The removed tuple is
\[
\sum_p\beta_p\cdot(p-m_p\cdot p_\infty),\qquad m_p=[E_p:E]/5,
\]
since \(\sum_p m_p\cdot\beta_p=0\). Writing \(p-m_p\cdot p_\infty=\operatorname{div}(g_p)\), the closed absolute forms \(\beta_p\wedge d\log g_p\) lift these residues. Their boundary is zero by [@torsion-boundary]. ∎

For a class coming from \(X\), it suffices to use point fields whose smooth projective models carry nonzero holomorphic two-forms. Indeed, if the class is supported, [@gysin-description] supplies coefficients from the \(H^2\) of resolutions of horizontal divisors. Images of dimension at most two miss the generic fiber. If \(h^{2,0}=0\), the whole \(H^2\) is algebraic by Lefschetz and vanishes on the function field. Thus one may omit \(p_\infty\), since \(B\) is rational. The trace sum of the retained representatives is exact by the fiber trace. If the tuple is nonempty, subtract this sum divided by the degree at one retained point, pulling back from \(E\). This makes the trace sum zero as forms without changing the boundary. In type \((3,1)\) the coefficients themselves can be holomorphic, and each trace already vanishes because \(\mathbb P^3\) has no holomorphic two-forms.

### The residue in the connection

::: proposition quintic-connection The residue on the plane quintic

Use the volume form in the indicated coordinate order, and write \(\Omega_2\) for the projective volume form in \(x,y,t\). For \(\alpha=\operatorname{Res}_X(A\cdot\Omega/F^{q+1})\), \(q=1,2\), the class \(\xi_\ell(\alpha)\) is represented by
\[
du\wedge dv\wedge dw\ \otimes\
\operatorname{Res}_C\frac{t^{2-q}\cdot A(x,y,t\cdot L)\cdot\Omega_2}{G^{q+1}}.
\]

:::

*Proof.* The volume pulls back to \(t^3\cdot du\wedge dv\wedge dw\wedge\Omega_2\), while the denominator contributes \(t^{q+1}\). Hence the transformed form has no exceptional pole. Its residue agrees with the pullback off \(B\). Their difference comes from \(H^2(B)\) by Gysin and is algebraic, so vanishes over the generic point of the base. Taking the relative residue with the three base differentials first gives the formula in the last column of (2). ∎

For a rational class of type \((2,2)\) the algebraicity test is to express the relative residue as
\[
\nabla_{\partial_u} b_1+\nabla_{\partial_v} b_2+\nabla_{\partial_w} b_3,
\qquad b_i\in V.
\]
A numerator with rational coefficients need not give a rational Betti class of type \((2,2)\). For arbitrary classes the moving-point terms remain available, with no degree bound on the points.

### Descent for invariant classes

For an even sextic choose a join and take \(x,z_0,z_1\) in the first block and \(y,z_2,z_3\) in the second. Then \(\tau\) negates \(y,v,w\). Put
\[
s=v^2,\qquad r=w/v,\qquad K=E^\tau=\mathbb C(u,s,r),\qquad y=v\cdot Y.
\]
For \(Z'=(x,v\cdot Y,t,t\cdot u,t\cdot v,t\cdot v\cdot r)\) and odd \(A\), both
\[
G_0=F(Z')/t,\qquad A_0=v\cdot A(Z')
\]
have coefficients in \(K\). The quintic descends to \(C_0=\{G_0=0\}\) over \(K\), and the invariant class is represented by
\[
\frac12\cdot du\wedge ds\wedge dr\ \otimes\
\operatorname{Res}_{C_0}
\frac{t^{2-q}\cdot A_0\cdot\Omega_{x,Y,t}}{G_0^{q+1}}.
\]
Indeed \(dv\wedge dw=ds\wedge dr/2\) and the relative volume acquires the factor \(v\).

The connection still has rank twelve. Extension from \(K\) to \(E\) identifies its de Rham complex and the residue sequence in [@curve-residue-sequence] over \(K\) with the invariant parts over \(E\). This follows by finite étale base change and grouping points over the same closed point of \(C_0\). Averaging is exact, so both the derivative test and the boundary test may be made over \(K\). The point-degree and trace conclusions persist, since \(\operatorname{Pic}(C_0)\) injects into \(\operatorname{Pic}(C)\) by Hilbert 90 and the plane class descends.

### A single point in a dominating family

::: corollary one-moving-point Boundaries from one horizontal component

Suppose the Gysin image of a resolution of one irreducible divisor projects onto the invariant primitive cohomology. Then either all invariant primitive classes have \(\xi_\ell=0\), or **one closed point of \(C_0\)** suffices for their boundaries, with varying two-form coefficients.

:::

*Proof.* To restrict to the generic curve, take a common resolution of the divisor and its strict transform. The two Gysin classes on \(\widehat X\), obtained by pullback and by pushforward from the strict transform, agree off \(B\). The difference comes from \(H^2(B)\) and vanishes on the generic curve. The ambient correction vanishes there since a hyperplane square is vertically supported. If the strict transform is vertical, the restriction is zero. Otherwise the strict transform cuts out one closed point on \(C\), and averaging its Gysin image uses only the orbit of this point. This orbit descends to one point on \(C_0\). The trace of the coefficient vanishes in field cohomology by the fiber trace, so one can subtract its exact mean to obtain a trace-zero representative. ∎

::: remark dominating-supports A family dominating the even-sextic space

Suppose a family of divisors dominates the space of smooth even sextics and supports a nonzero invariant primitive class at the geometric generic point. By [@component-projection], one resolved component then has the required surjective projection. After a generically finite extension to choose a join and separate components, [@one-moving-point] applies.

:::

## 3.5 A genus-four projection

For an even equation we can use the involution on each plane section. Project the first block from a fixed point and the second block to its direction. In adapted coordinates put
\[
 X=(x,r\cdot x,z),\qquad Y=s\cdot(1,u,v),\qquad t=s^2,\qquad E=\mathbb C(r,u,v).
\]
For an odd sextic \(A\) write
\[
 G=F(X,Y),\qquad N=x\cdot s\cdot A(X,Y),\qquad C=(G=0)\subset\mathbb P_E(1,1,2).
\]
The weights of \(G,N\) in \(x,z,t\) are six and eight.

::: theorem genus-four-projection The genus-four quotient and its tritangents

For every smooth even sextic the curve \(C\) is smooth of genus four. Put \(V=H^1_{\mathrm{dR}}(C/E)\). The residue of \(A\cdot\Omega/F^2\) is supported on a divisor if and only if
\[
 dr\wedge du\wedge dv\ \otimes\ \operatorname{Res}_C\frac{N\cdot\Omega_w}{G^2}
 \quad\text{in } H^3_\nabla(E,V)
\]
is a moving-point boundary as in [@moving-point-criterion], where \(\Omega_w\) is the weighted projective volume form.

For a Zariski-general even equation, with the center fixed, the following also hold.

1. For every \(A\) the relative residue is congruent to a holomorphic differential modulo \(\nabla_{\partial_r}V\).
2. The complex local system of rank eight remains irreducible after every generically finite base change.
3. Each of the 120 isolated tritangent planes of the canonical curve has three distinct contacts. Subtract one contact from the other two in each triple. The 240 differences are jointly independent modulo torsion in the geometric generic Jacobian. Over a finite extension \(K/E\) ordering the contacts their boundaries are linearly independent over \(\mathbb C\) in \(H^1_\nabla(K,V_K)\).

:::

### The plane section and its quotient

Fix a general direction \(W=(1,u,v)\). The surface \(F(X,s\cdot W)=0\) in ordinary projective three-space is smooth away from \(s=0\) by generic smoothness of projection to \([Y]\). Along \(s=0\), parity and smoothness of the fourfold imply smoothness of the plane curve \(F(X,0)=0\). The same argument with blocks exchanged gives \(F(0,W)\ne0\) for general \(W\). Hence the axis \(X_0=X_1=0\) of the pencil meets the surface in only finitely many points. At each of them at most one member is the tangent plane. Bertini gives smoothness elsewhere.

The resulting plane sextic has genus ten. Its involution fixes the six transverse intersections with \(s=0\) and the other fixed point of the plane lies off the curve. Riemann–Hurwitz gives genus four for the smooth quotient \(C\). The substitution before quotienting is birational on projective charts and contributes a factor \(x\cdot s^2\) to the volume up to sign. The pullback of \(\Omega_w\) is \(2\cdot s\) times the ordinary plane volume, giving the displayed numerator up to a common nonzero constant. Residue commutes with the pullback along the smooth generic section. Finite trace detects exactness on the quotient, so the assertion follows from [@middle-degree] and [@moving-point-criterion].

### Reduction by one derivative

Let \(S=E[x,z,t]\) with the indicated weights, and \(R=S/(G_x,G_z,G_t)\). We claim that for a general equation
\[
 S_3\oplus S_3\oplus S_4\oplus S_2\longrightarrow S_8,\qquad
 (a,b,c,Q)\longmapsto a\cdot G_x+b\cdot G_z+c\cdot G_t+Q\cdot G_r
\]
is an isomorphism. Both dimensions are 25. The three partials form a regular sequence with no syzygy in weight eight. Thus the claim amounts to invertibility of multiplication by \(G_r\) from \(R_2\) to \(R_8\).

At \(r=u=v=0\) one can prescribe \(G\) and \(G_r\in x\cdot S_5\) independently over \(\mathbb C\), using the terms independent of and linear in \(X_1\). For general \(G\) monic in \(t\), the space \(x\cdot S_5\) surjects onto \(R_6\). Indeed, modulo \(x\) set \(z=1\), identifying weight six with polynomials of degree at most three in \(t\). Write \(\gamma=G(0,1,t)\). Modulo \(\gamma'\) we have two dimensions left. The image of \(z\cdot G_z\) is \(6\cdot \gamma\) by Euler's formula and is nonzero for general \(\gamma\). The image of \(z\cdot G_x\) comes from an independently arbitrary quadratic, proving surjectivity.

The socle degree is ten, so \(G_r\) can induce any functional on \(R_4=S_4/\langle G_t\rangle\) by the perfect pairing. Choose four points of \(G_t=0\) with affine lifts whose evaluations form a basis of \(S_2^*\). Such points exist since the general quartic \(G_t\) is reduced and no nonzero form of weight two vanishes on it. The sum of the four evaluations in weight four descends to \(R_4\). On products of elements of \(R_2=S_2\) it gives the ordinary dot product in these evaluation coordinates. This proves the claim by openness, since the open rank condition meets the dense open of smooth fourfolds.

Take the inverse image of \(N\). Pole reduction gives the simple-pole numerator
\[
 a_x+b_z+c_t+Q_r,
\]
up to the derivative of the simple-pole class with numerator \(-Q\). Indeed, on the ordinary plane cover use the three components \(s\cdot a,s\cdot b,c/2\), and use \(Q\cdot G_r/G^2=Q_r/G-\partial_r(Q/G)\). Weight two gives a holomorphic differential by adjunction.

### Monodromy with the fourfold fixed

Let \(\mathcal W\simeq\mathbb A^{15}\) parametrize monic equations
\[
 t^3+B_2\cdot t^2+B_4\cdot t+B_6
\]
with binary coefficients of the indicated degrees. We first show that for any fixed nonempty \(\mathrm{GL}_2\)-stable open \(U\subset\mathcal W\), the part in \(U\) of a general pencil \(G=J(x,r\cdot x,z,t)\) surjects on \(\pi_1(U)\). Here \(J\) varies among monic weighted sextics in three ordinary variables and \(t\). Every such \(J\) occurs by fixing \(u=v=0\) and scaling the equation.

Indeed, \((J,r)\mapsto(G,r)\) is an affine bundle, by surjectivity of restriction with a section independent of \(X_1\). Each divisorial component of the complement of \(U\) is stable under the connected group \(\mathrm{GL}_2\). Its inverse image in the space of pairs \((J,r)\) is irreducible and dominates the space of \(J\)'s. To see dominance, at a smooth point of the component choose binary coordinates in which some element of \(x\cdot S_5\) is transverse. This is possible since \(x\cdot S_5+z\cdot S_5\) is the whole tangent space to \(\mathcal W\). Realize this direction as \(G_r\) at \(r=0\) as above. The projection to \(J\) is then submersive there.

After shrinking the space of \(J\)'s, the excluded slopes form a finite étale cover meeting every divisorial component transversely and avoiding all loci of codimension at least two in the resulting stratification. Thus the good slopes form a topological bundle of punctured affine lines. The total space still surjects on \(\pi_1(U)\), since restricting a smooth complex variety to a nonempty Zariski open surjects on fundamental groups. The image of a fiber is therefore normal in \(\pi_1(U)\) and contains a meridian of each excluded divisor. These meridians normally generate, by filling loops with discs in affine space transverse to the divisors. This proves the assertion.

Apply this first to the smooth locus. The discriminant is irreducible with general member having just one ordinary node. Indeed, marking a singular point off the vertex imposes three independent affine conditions. In local coordinates on a ruling chart one can prescribe the quadratic terms as well, and Bertini gives smoothness away from the marked point. The vertex never lies on a monic curve. The resulting Picard–Lefschetz transvections are conjugate and generate the monodromy. There is no common fixed vector. For a squarefree binary sextic \(f\), the loop \(t^3+e^{i\theta}\cdot f\), \(0\le\theta\le2\pi\), acts by a generator of the cyclic cover with quotient \(\mathbb P^1\).

The vanishing cycles therefore span, since their orthogonal complement is fixed. A nonzero invariant subspace pairs nontrivially with some vanishing cycle, hence contains that cycle and all its conjugates. This proves irreducibility already on the pencil. A finite-index subgroup contains a positive power of each transvection, and stability under such a power implies stability under the transvection itself. This gives the base change assertion.

### Separating the contacts

The canonical coordinates \(x^2,x\cdot z,z^2,t\) embed the curve on a quadric cone. Its [120 odd theta characteristics](https://arxiv.org/abs/1712.06274) each have one section up to scale by Clifford's theorem. A plane through the vertex cuts two rulings, so can cut twice a divisor only for a double ruling, giving the even pencil. Conversely, any moving half-canonical divisor spans a line by Riemann–Roch, necessarily a ruling since it meets the quadric in length three. Thus the isolated tritangents are exactly the graphs \(t=Q(x,z)\) with
\[
 G=(t-Q)\cdot H+L^2,
\]
where \(Q,L\) are binary forms of degrees two and three and \(H\) is monic of weight four. They form a finite étale cover of the smooth locus by the theta characteristics. In these coordinates the only ambiguity for a marked graph is the sign of \(L\). Indeed \(G_t(Q)\) and \(L\) are coprime by smoothness, so the linearization \(G_t(Q)\cdot\delta Q=2\cdot L\cdot\delta L\) at fixed \(G\) has trivial kernel.

Restrict to the open where every \(L\) has distinct roots. Marking a graph and ordering its three contacts gives an irreducible space, by the parametrization above with the three linear factors of \(L\) ordered. Thus monodromy is transitive on graphs and the stabilizer of a graph induces \(S_3\) on its contacts.

The locus of a repeated root on a marked graph has dimension \(3+3+8=14\). Its general member has a double and a simple root and is smooth by Bertini off the graph and nonvanishing of \(H\) at the contacts. Two different graphs with repeated roots occur in dimension at most thirteen. Indeed \(Q_1-Q_2\) divides \(L_1^2-L_2^2\). If the latter is nonzero, choosing \(L_1,L_2,Q_1\) leaves only a scale and finitely many choices for the difference. Two monic equations realizing these restrictions differ by \((t-Q_1)\cdot(t-Q_2)\) times a binary quadratic. The bound is \(3+3+3+1+3=13\). For equal squares the bound is \(3+3+3+3=12\), allowing both quadratics freely.

Apply the pencil argument to this smaller open. A general pencil meets the simple collision divisor transversely. A small loop transposes just the two colliding roots, since \(L\) varies freely in the marked space. Conjugation now gives independent copies of \(S_3\) on all 120 triples, with the fourfold fixed.

The difference of the colliding points specializes to zero on the local ordered cover. It cannot be torsion, since the \(n\)-torsion of the smooth Jacobian is finite étale and distinct points of a positive-genus curve are never linearly equivalent. By conjugation this holds for every pair within a triple. Any rational relation modulo torsion belongs to the direct sum of the sum-zero planes on the triples. Subtracting a translate by a permutation of one triple that moves its coefficient would give a nonzero relation in just that plane. By irreducibility of the standard \(S_3\)-representation this would kill the whole plane, a contradiction.

### From point differences to boundaries

If a constant residue vector in these planes has zero boundary over \(K\), it lifts horizontally to the first cohomology of the punctured curve by (4) and the connecting map in (1). Spread the lift over a smooth open of the ordering cover. By comparison it gives a monodromy-invariant Betti lift up to the common Tate factor. The image of invariant Betti cohomology under residues is rational. Its intersection with the sum of the planes, if nonzero, therefore contains a nonzero integral vector.

After a further finite extension and shrinking, choose an auxiliary section missing the punctures. It makes pullback of base cohomology injective in degree two, so the Leray differential from invariant fiber cohomology in degree one vanishes. The invariant lift comes from the punctured total space. By Gysin the corresponding sum of sections has zero rational Chern class on the unpunctured family.

On a smooth projective compactification, localization expresses the class of its closure as a rational combination of boundary divisors. Subtract these and clear denominators and torsion to obtain a line bundle in \(\operatorname{Pic}^0\). This group restricts trivially to the fibers, since first cohomology of the compactification restricts into the invariant part, zero even after the extension. Boundary divisors miss the generic fiber. This would give a torsion relation among the differences, proving the asserted independence. ∎

For an explicit lift use \(z=1\) with all three contacts finite. The differentials
\[
 \frac{L(x)\cdot(a\cdot x+b)}{t-Q(x)}\cdot\frac{dx}{G_t}
\]
have residues \(-(a\cdot \rho+b)/L'(\rho)\) at the roots \(\rho\) of \(L\), since \((t-Q)\cdot H=-L^2\) on the curve. There are no other poles by adjunction. They realize the whole sum-zero plane.

### Products with closed two-forms

::: corollary genus-four-products The degree-three image

Write \(\xi_A\) for the class in [@genus-four-projection]. For a finite extension \(M/E\) and distinct \(P,Q\in C(M)\), let
\[
 \delta_M(P-Q)\in H^1_\nabla(M,V_M)
\]
be the boundary of the constant residues \(+1,-1\) at \(P,Q\). Write \(T_{M/E}\) for normalized trace. The residue on the fourfold is divisor-supported if and only if
\[
 \xi_A\in
 \sum_{M,P,Q} T_{M/E}\!\left(
     \delta_M(P-Q)\smile H^2_{\mathrm{dR}}(M/\mathbb C)
 \right)
 \subseteq H^3_\nabla(E,V).
\]
The sum allows arbitrary finite extensions and uses only finitely many terms for any one class. One may even require the closed two-forms to be holomorphic on smooth projective models of \(M\).

:::

*Proof.* Split the points of a residue tuple in [@moving-point-criterion] over one finite extension. Since the coefficients sum to zero, subtracting a common reference point from every point leaves the tuple unchanged. By the Leibniz rule the boundary of \((P-Q)\cdot\eta\) for \(d\eta=0\) is \(\delta_M(P-Q)\smile[\eta]\). Normalized trace recovers the original class. Conversely each product dies on restriction to the function field of the curve over \(M\), so its trace dies there over \(E\) by [@trace-on-forms].

For the holomorphic assertion resolve the projection of the fourfold to \(\mathbb P^1\times\mathbb P^2\) before taking the quotient. The residue has type \((3,1)\) by parity, and the base has no holomorphic two-forms. Thus in the supported case [@vertical-support] supplies holomorphic coefficients on the point fields of the plane sextic. Push the point classes down to \(C\) after splitting them, using [@boundary-gysin]. As in the proof of [@genus-four-projection], the plane-section class is a nonzero scalar multiple of the pullback of \(\xi_A\). Pushing forward multiplies that scalar by two. Pullback to the splitting field preserves holomorphicity. ∎

::: remark fixed-pair-trace Trace for fixed point differences

For fixed point differences, it suffices to take the two-forms over any common field of definition. Indeed, for finite extensions \(E\subseteq K\subseteq M\), distinct \(P,Q\in C(K)\) and \(\eta\in H^2_{\mathrm{dR}}(M/\mathbb C)\), the projection formula gives
\[
 T_{M/E}\bigl(\delta_M(P-Q)\smile\eta\bigr)
 =T_{K/E}\bigl(\delta_K(P-Q)\smile T_{M/K}(\eta)\bigr).
\]
This applies in particular to the 240 differences in [@genus-four-projection].

:::
