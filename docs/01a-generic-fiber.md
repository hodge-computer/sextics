# 1A. Divisor support and the generic fiber

[Contents](README.md) · [Next: rational certificates](01-certificates.md)

Let \(X\) be a smooth sextic fourfold in \(\mathbb P^5\) defined by an equation even in the last three coordinates, and let \(\tau\) negate those coordinates. Does every class in \(H^4(X,\mathbb Q)^\tau\) vanish off a divisor? We shall study this question by choosing a rational map from \(X\) to a variety of lower dimension.

## Restriction to the generic point

Let \(T\) be smooth, integral and projective over a field \(k\) of characteristic zero. Write \(L=k(T)\). We use algebraic de Rham cohomology, with \(H^i_{\mathrm{dR}}(L/k)\) computed by the complex of Kähler differentials of the field.

**Definition (generic image).** The image of projective cohomology at the generic point is
\[
H^i_\eta(T/k)=\operatorname{im}\bigl(H^i_{\mathrm{dR}}(T/k)\longrightarrow H^i_{\mathrm{dR}}(L/k)\bigr).
\]
Over \(\mathbb C\) we use the two coniveau filtrations of Lewis, *A Survey of the Hodge Conjecture*, Lecture 7.

- The **arithmetic** (or **geometric**) filtration \(N^p_{\text{a}}H^i(T,\mathbb Q)\) consists of classes vanishing off a closed subset of codimension at least \(p\).
- The **Hodge coniveau** filtration \(N^p_{\text{h}}H^i(T,\mathbb Q)\) is the largest rational Hodge substructure whose complexification lies in \(F^pH^i(T,\mathbb C)\).

In particular \(N^1_{\text{a}}H^i(T,\mathbb Q)\) consists of classes supported on a divisor. A finite collection of such classes is supported on the union of their divisors. Put
\[
 H^i_\eta(T,\mathbb Q)=H^i(T,\mathbb Q)/N^1_{\text{a}}H^i(T,\mathbb Q).
\]
Its complexification is \(H^i_\eta(T/\mathbb C)\). Indeed the complex of field differentials is the filtered direct limit of the complexes of regular forms on nonempty affine opens. Taking cohomology commutes with this limit. By [de Rham comparison](https://www.numdam.org/item/PMIHES_1966__29__95_0/), on each such open the kernel of restriction is the complexification of the rational kernel. A finite set of classes vanishing on possibly different opens vanishes on their intersection. We often omit the ground field.

The distinction between the image and the whole field cohomology matters even for a line. One has \(H^1_\eta(\mathbb P^1)=0\), whereas \(dt/t\) has nonzero class in the function field, as its residue at zero is one.

In dimension \(n\) a middle degree class restricts to a rational top form \(\rho\) modulo exact forms. Thus
\[
\text{the class is supported on a divisor}
\quad\Longleftrightarrow\quad
\rho=d\sigma,\qquad \sigma\in\Omega^{n-1}_{L/k}
\]
over \(k=\mathbb C\). For the sextic we ask whether \(H^4_\eta(X,\mathbb Q)^\tau=0\). A fibration lets us do the integration in two steps.

## 1A.1 The image from the projective fiber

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

**Definition (image from the projective fiber).** For the tower \(k\subset E\subset L\) put
\[
\boxed{\displaystyle
 I(T/E/k)=\operatorname{im}\bigl(H^b_\nabla(E,P)\longrightarrow H^b_\nabla(E,M)\bigr)}.
\]

Thus we take base \(b\)-forms with coefficients in \(P\) and identify two when their difference is the covariant derivative of a \((b-1)\)-form with coefficients in \(M\). The extra freedom is in the primitive. It can have poles on \(T\) even when the class to be integrated comes from projective cohomology.

The space \(I(T/E/k)\) depends only on the tower \(k\subset E\subset L\). Indeed, on a common resolution of two projective models, pullback and proper pushforward restrict to the identity on a common dense open. Hence the images \(P\) in \(M\) agree.

### Integration in two steps

A derivation of \(E/k\) acts on \(M\) by Lie differentiation along any lift to \(L\). Two lifts differ by a vertical derivation \(v\), whose Lie derivative on a relative top form is \(d_{L/E}\iota_v\). Thus the action is independent of the lift. Brackets of lifts are lifts of brackets, giving flatness. The restriction map from projective cohomology is horizontal, as we shall see in (2). The differential on a form with coefficients is
\[
\nabla(\theta\otimes v)=d\theta\otimes v+(-1)^{\deg\theta}\theta\wedge\nabla v.
\]

**Top-degree formula.** Exterior product, with base differentials first, induces a canonical isomorphism
\[
H^b_\nabla(E,M)\xrightarrow{\sim} H^n_{\mathrm{dR}}(L/k).
\]

*Proof.* Choose separating transcendence bases \(t_1,\ldots,t_b\) of \(E/k\) and \(x_1,\ldots,x_r\) of \(L/E\). Their coordinate derivations extend uniquely and commute on \(L\). A top form is a multiple of \(dt_1\wedge\cdots\wedge dt_b\wedge dx_1\wedge\cdots\wedge dx_r\). Differentiating forms missing one of the \(dx_j\) first divides out the vertical derivatives, leaving \(\Omega^b_{E/k}\otimes_E M\). Differentiating those missing one of the \(dt_i\) then divides out precisely \(\nabla(\Omega^{b-1}_{E/k}\otimes_E M)\). The product of a base top form with any lift of a relative top form is independent of the lift. This and the independence of the connection prove canonicity. ∎

In particular, over a one-dimensional base with separating coordinate \(t\), the equation for \(dt\wedge\omega\) is
\[
[\omega]=\nabla_{\partial_t}v,\qquad v\in M.
\]
For example, take \(E=k(t)\) and \(T\) the base change of an elliptic curve with regular differential \(\alpha\ne0\). The relative class of \(\alpha\) is nonzero, yet \(dt\wedge\alpha=d(t\alpha)\).

If \(L'/L\) is finite, trace on forms commutes with \(d\) and with the connection. Indeed one may extend the same coordinate derivations and differentiate the sum over embeddings. Trace after pullback is multiplication by the degree. These identities permit finite changes of coordinates and descent at either step.

## 1A.2 The middle degree theorem

The map defining \(I\) need not be injective. Put \(Q=M/P\). The long exact sequence of the three complexes gives
\[
I(T/E/k)=H^b_\nabla(E,P)\big/\partial H^{b-1}_\nabla(E,Q).
\qquad\text{(1)}
\]
To compute \(\partial\), lift a closed form with coefficients in \(Q\) to one with coefficients in \(M\), and differentiate. The result has coefficients in \(P\). Different lifts change it by a derivative in \(P\).

**Theorem.** Write \(H^n_{\mathrm{dR}}(T/k)\) for the hypercohomology of the complex of forms on \(T\) relative to \(k\), allowing differentials of the elements of \(E\). Under the top-degree formula,
\[
\operatorname{im}\bigl(H^n_{\mathrm{dR}}(T/k)\longrightarrow H^n_{\mathrm{dR}}(L/k)\bigr)
= I(T/E/k).
\]
In particular, for any smooth projective model \(X/k\) of \(L/k\),
\[
H^n_\eta(X/k)\ \subseteq\ I(T/E/k).
\]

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

The [Lefschetz argument of Deligne](https://www.numdam.org/articles/10.1007/BF02698925/) gives degeneration at \(E_2\) as follows. Suppose \(d_2,\ldots,d_{l-1}\) vanish. On a primitive summand in row \(j\le r\), \(h^{r-j+1}\) is zero. It is injective on the target row \(j-l+1\) of \(d_l\) for \(l\ge2\), by the split Lefschetz decomposition. Since \(d_l\) commutes with \(h\), it kills that primitive summand and hence all its translates. They span the page.

Now consider total degree \(n\). In column \(a<b\) the row is \(r+b-a\). Every graded class in this position is \(h^{b-a}\) times a class in column \(a\), row \(r-(b-a)\), with a negative row understood as zero. By degeneration lift the latter class in the same filtration step and subtract its product with \(h^{b-a}\). This moves the given class one step deeper in the filtration without changing its restriction to \(L\), where every line bundle is trivial.

Only column \(b\) remains. Its term is \(H^b_\nabla(E,H^r_{\mathrm{dR}}(T/E))\). It maps onto \(H^b_\nabla(E,P)\) because the de Rham complex of \(E/k\) ends in degree \(b\). Restricting to the field gives the map in the definition of \(I\), by functoriality of the filtration. This proves equality.

For the inclusion, resolve the rational map from \(X\) to a model of \(E\). Pullback leaves the class at the generic point unchanged. Restrict first to the smooth projective generic fiber of the resolution and apply the equality just proved. Its right side is independent of the model. ∎

**Example (strict inclusion).** Take \(X=\mathbb P^1\times C_0\) with \(C_0\) the elliptic curve of §1A.1. The pullbacks of the point classes of the two factors span \(H^2_{\mathrm{dR}}(X/k)\), so \(H^2_\eta(X/k)=0\). On the other hand \(dt/t\wedge\alpha\) represents a class in \(I\). Its residue at \(t=0\) is \([\alpha]\ne0\) up to sign, whereas the residue of an exact form is exact. The generic fiber allows poles over the boundary of the base.

### Testing one class

**Corollary 1 (boundary criterion).** Given \(u\in H^n_{\mathrm{dR}}(T/k)\), subtract the ample multiples in the proof of the theorem and project the remaining class in column \(b\) to
\[
\xi\in H^b_\nabla(E,P).
\]
The restriction of \(u\) to \(L\) vanishes if and only if \(\xi\in\partial H^{b-1}_\nabla(E,Q)\). For a class on \(X\) take \(u\) to be its restriction to the generic fiber after resolving the map to the base. This tests divisor support.

*Proof.* Each subtracted class contains a factor \(h\) and therefore restricts to zero. The image of \(\xi\) in (1) is the restriction of \(u\), independently of all choices. ∎

### Fiberwise support

Let a finite group act over the base and let \(e\) be an idempotent in its rational group algebra. The construction commutes with \(e\), so
\[
eH^n_\eta(X/k)\ \subseteq\ eI(T/E/k)
=\operatorname{im}\bigl(H^b_\nabla(E,eP)\longrightarrow H^b_\nabla(E,eM)\bigr).
\qquad\text{(3)}
\]
In particular \(eP=0\) implies \(eH^n_\eta(X/k)=0\).

**Corollary 2 (relative support).** Let \(X\) be smooth projective over \(\mathbb C\), of dimension \(n\), and let \(X\dashrightarrow B\) have smooth geometrically integral generic fiber of dimension \(r\) on a resolution. Suppose the group acts over \(B\). If \(eH^r(T_t,\mathbb Q)\) is supported on a divisor for very general smooth fibers \(T_t\) of the resolution, then \(eH^n(X,\mathbb Q)\) is supported on a divisor.

*Proof.* Resolve the map equivariantly. Pullback under the resolution is injective on the generic image, since it acts by the identity on the function field. To see that \(eP=0\), choose a countable algebraically closed field of definition for the family and action. Choose a complex point \(t\) satisfying the support hypothesis and generic over this field. The isomorphism of the fields of definition given by evaluation at \(t\) extends to an abstract isomorphism \(\overline{\mathbb C(B)}\simeq\mathbb C\), since both algebraically closed fields have the same transcendence degree over those countable subfields. It identifies the geometric generic fiber with \(T_t\) after transport of scalars.

The projected de Rham classes therefore vanish on an affine open of that fiber. The open and primitives for a finite basis descend to a finite extension of \(E=\mathbb C(B)\). Trace gives vanishing in \(M\) over \(E\). By (3) the projected generic image of \(X\) vanishes, which gives the assertion by comparison. ∎

The proof uses only the vanishing of the generic image on the fiber. The supporting divisors on different fibers need not be chosen in a family.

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

**Corollary 3 (moving-point criterion).** For \(u\in H^{b+1}_{\mathrm{dR}}(C/k)\) let \(\xi\in H^b_\nabla(E,H^1_{\mathrm{dR}}(C/E))\) be as in Corollary 1. The restriction of \(u\) to \(L\) vanishes if and only if
\[
\xi=\partial[(\eta_p)_p]
\qquad\text{(5)}
\]
for finitely many closed \((b-1)\)-forms on the point fields with trace sum zero.

*Proof.* Apply Corollary 1 with the description of \(Q\) in (4). Explicitly, after a finite splitting extension one can lift a residue vector of sum zero by a differential of the third kind, a relative one-form with at most simple poles and the indicated residues. Existence follows from the residue sequence for \(\Omega^1_{C/E}(\log S)\) on a proper curve, where \(S\) contains the punctures. In the presence of \((b-1)\)-form coefficients, lift each coefficient in a basis of \(\Omega^{b-1}_{E/k}\) in this way. Differentiate the lift with the connection and descend by normalized trace. Closedness of the \(\eta_p\) is exactly what makes the new residues zero. Varying the lift changes the result by a derivative with coefficients in \(H^1_{\mathrm{dR}}(C/E)\). ∎

### Identification with Gysin maps

Under the inclusion of the last column of (2) into \(H^{b+1}_{\mathrm{dR}}(C/k)\), the right side of (5) is the sum of the Gysin images of \([\eta_p]\) from the points, with the sign fixed by the residue convention. Here points are taken on \(C/E\), so over a model of the base they are multisections.

To see this directly, take the lift above in
\[
\Omega^{b-1}_{E/k}\otimes_E H^0(C,\Omega^1_{C/E}(\log S)).
\]
Lift it locally on an affine cover to absolute logarithmic \(b\)-forms, writing the logarithmic factor last. Their differences have \(b\) base differentials. Their exterior derivatives have \(b\) base differentials as well, and are regular because the residues are closed. These differences and derivatives form the Čech–de Rham cocycle for the residue connecting map, that is, the sum of Gysin maps. In column \(b\) they compute the connection applied to the relative lift, which is the connecting map in (1). This proves the identification.

### Which motions contribute?

**Corollary 4 (torsion).** Suppose after a finite splitting extension the residue tuple is \((n_p\eta)_p\) for a common closed form \(\eta\) and integers \(n_p\) of sum zero. If \(\sum n_p[p]\) is torsion in the Jacobian, its boundary vanishes.

*Proof.* Choose \(f\) with \(\operatorname{div} f=m\sum n_p[p]\) for some \(m>0\). The lift
\[
\frac1m\,\eta\wedge d\log f
\]
is already closed as an absolute form. Normalized trace gives the assertion before base change. Thus one can discard such directions, and also tuples with exact coefficients by (4). ∎

**Example (nonzero kernel in (1)).** Let \(C_0\) be a smooth projective curve of positive genus over \(k=\mathbb C\). Put \(E=k(C_0)\) and take the constant curve \(C=(C_0)_E\). The generic point of the base defines a moving \(E\)-point \(p\) on \(C\). Choose a constant point \(o\). The residues \(+1,-1\) at \(p,o\) have nonzero boundary in
\[
H^1_{\mathrm{dR}}(E/k)\otimes_k H^1_{\mathrm{dR}}(C_0/k).
\]
Indeed the corresponding divisor on \(C_0\times C_0\) is the diagonal minus \(C_0\times\{o\}\). Its fiber degree is zero. Its middle Künneth component acts by the identity on \(H^1(C_0)\) and survives restriction in the first factor by (4). Yet its class dies on restriction to the function field of the product. Consequently testing exactness using only derivatives of classes on the complete fiber would miss even the diagonal.

### Constant elliptic curves

On a constant elliptic curve, pairing (5) with a basis of the first cohomology gives two equations on the base. Take \(k=\mathbb C\) and \(C=(C_0)_E\) for an elliptic curve \(C_0\) with origin \(O\). Write
\[
 C_0:\ y^2=x^3+ax+c,\qquad
 \omega=\frac{dx}{2y},\qquad \theta=(x+s)\omega,\qquad s\in\mathbb C .
\]
The classes of \(\omega,\theta\) form a basis of \(H^1_{\mathrm{dR}}(C_0)\). Indeed \(\theta\) has just a double pole at \(O\), hence zero residue, so it represents a class by (4). A primitive of a nonzero linear combination would have at most a simple pole there and no other poles, so would be constant.

**Proposition (elliptic product).** Let \(\eta\in\Omega^b_{E/\mathbb C}\). The form \(\omega\wedge\eta\) is exact in \(E(C_0)\) if and only if over some finite extension \(E'/E\) one has
\[
 \eta=d\beta+\sum_i P_i^*\theta\wedge\kappa_i,\qquad
 \sum_i P_i^*\omega\wedge\kappa_i=d\gamma .
 \qquad\text{(6)}
\]
Here the \(P_i\in C_0(E')\) are finitely many nonconstant points and \(\beta,\gamma,\kappa_i\) are rational \((b-1)\)-forms over \(E'\) with \(d\kappa_i=0\). The sums may be empty.

*Proof.* On the complete curve over \(E'\), cup first with \([\lambda]\in H^1_{\mathrm{dR}}(C_0)\) and integrate along the fiber. For a section \(P\) the projection formula gives
\[
 \pi_*\bigl([\lambda]\cup P_*[\kappa]\bigr)=P^*[\lambda]\cup[\kappa],
 \qquad \pi:(C_0)_{E'}\to\operatorname{Spec} E'.
\]
These operations can be computed over a smooth open of a model of \(E'\) and then restricted to its generic point. For nonconstant \(P\) the right side is \([P^*\lambda\wedge\kappa]\). Constant sections give zero since the pullback of the class factors through a point.

If the form is exact at the generic point, (5) and the [Gysin description](#identification-with-gysin-maps) express \([\omega\wedge\eta]\) as a sum of such section classes after splitting the points. Indeed the product class is already in the last column of (2). Taking \(\lambda=\theta,\omega\) gives respectively \(\bigl(\int_{C_0}[\theta]\cup[\omega]\bigr)[\eta]\) and zero. Divide the coefficients by the nonzero pairing to obtain (6).

For the converse write \(P=(X,Y)\), \(\sigma_P=P^*\omega\), and set
\[
 K_P=\frac{y+Y}{x-X},\qquad T_P=K_P(\sigma_P-\omega).
\]
On the two copies of \(C_0\) let \(D,D_P\) be the vector fields dual to \(\omega\) on the respective factors. Then
\[
 (D+D_P)K_P
 =\frac{(3x^2+3X^2+2a)(x-X)+2(Y^2-y^2)}{(x-X)^2}=x-X .
\]
Pulling back in the second factor along \(P\) gives
\[
 dT_P=(x-X)\omega\wedge\sigma_P
     =\theta\wedge P^*\omega-\omega\wedge P^*\theta .
\]
Consequently \(-\omega\wedge\beta-\theta\wedge\gamma-\sum_i T_{P_i}\wedge\kappa_i\) is a primitive. Normalized trace descends it to \(E(C_0)\). ∎

### Elliptic curves with complex multiplication

The second equation in (6) can be eliminated when an endomorphism separates the two cohomology classes. For \(y^2=x^3+1\) this gives the criterion and explicit primitive in [*A Moving-Point Criterion for Rational Exactness on a Skew Sextic*, Theorem 5](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-20635659), communicated by Alexander Burns.

**Corollary (complex multiplication).** Suppose \(C_0\) has complex multiplication. Choose \(\theta\) so that its class spans the eigenline complementary to \([\omega]\). Then
\[
 \omega\wedge\eta\text{ is exact in }E(C_0)
 \quad\Longleftrightarrow\quad
 \eta=d\beta+\sum_i P_i^*\theta\wedge\kappa_i,\qquad d\kappa_i=0
 \qquad\text{(7)}
\]
with the same conventions on fields and forms as in (6).

*Proof.* Choose an endomorphism \(u\) acting on \(\omega\) by a nonreal scalar \(\lambda\). It acts on \(H^{0,1}\) by \(\mu=\overline\lambda\). For a unique \(s\), the class \([\theta]=[(x+s)\omega]\) lies in this eigenline, so \(u^*[\theta]=\mu[\theta]\). Restricting this equality of classes to the function field gives \(u^*\theta=\mu\theta+dh\) for some rational function \(h\) on \(C_0\). By the formula for \(dT_P\),
\[
 d\left(\frac{T_{uP}-\lambda T_P-h(P)\omega}{\lambda-\mu}\right)
 =\omega\wedge P^*\theta .
\]
Wedge these primitives with the closed \(\kappa_i\), add \(-\omega\wedge\beta\) and descend by normalized trace. Necessity follows from (6). ∎

For \(y^2=x^3+1\) take \(u(x,y)=(\rho x,y)\) with \(\rho\) a primitive cube root of unity. Here \(\lambda=\rho\), \(\mu=\rho^2\), \(s=h=0\), so the point differential in (7) is \(X\,dX/(2Y)\). Over the base \(E=\mathbb C(C_0)\) take \(P\) to be the generic point. Then \(P^*\theta\) remains nonexact after every finite extension by trace, yet \(\omega\wedge P^*\theta\) has a primitive with just one point term in (7).

For [curve fibrations of fourfolds](03-geometric-support.md#elliptic-quotients-of-the-generic-curve), the geometry of a supporting divisor can further constrain the coefficients \(\kappa_i\).

### Integration on the projective line

For \(C=\mathbb P^1_E\), (4) identifies relative cohomology with residue data since \(H^1_{\mathrm{dR}}(C/E)=0\). There is also an explicit way to lift primitives of the residues. Take an affine coordinate \(y\), a finite closed point \(p\), and put \(E_p=E(\theta)\), where \(\theta=y(p)\). Write logarithmic differentials last. The map
\[
s_p(\lambda)=\operatorname{Tr}_{E_p(y)/E(y)}
   \bigl(\lambda\wedge d\log(y-\theta)\bigr),
\qquad \lambda\in\Omega^j_{E_p/k},
\]
commutes with \(d\), has residue \(\lambda\) at \(p\) and has no other finite poles. Indeed, over a splitting field only the summand for the chosen root has a pole there. The residue of \(s_p(\lambda)\) at infinity is \(-\operatorname{Tr}_{E_p/E}\lambda\). It is essential to differentiate the moving root in \(d\log(y-\theta)\).

**Lemma (lifting a primitive).** Let \(\omega\in\Omega^{b+1}_{E(y)/k}\). At each finite pole \(p\) let \(\rho_p\in\Omega^b_{E_p/k}\) be its residue, computed with \(y-\theta\) as parameter. Then
\[
\omega=d\gamma+\sum_p s_p(\rho_p).
\]
At a finite pole of order \(m\), \(\gamma\) has order at most \(m-1\), and it has no other finite poles. Thus \(\omega\) is exact if and only if every \(\rho_p\) is exact. Given \(d\sigma_p=\rho_p\), a primitive is \(\gamma+\sum_p s_p(\sigma_p)\).

*Proof.* Write \(\omega=R(y)\eta\wedge dy\) for a base volume form \(\eta\). Expand \(R\) in partial fractions over a splitting field. The simple fractions give the displayed sum since \(\eta\wedge d\theta=0\). Integrate the polynomial and higher fractions in \(y\), taking zero integration constants. The result \(H\) is invariant under permutation of the conjugate roots and \(\gamma=(-1)^b H\eta\) has the asserted bounds. Conversely, in a Laurent expansion with \(u=y-\theta\), the coefficient of \(du/u\) in an exterior derivative is the derivative of that coefficient in the primitive. The \(u\)-derivative of a Laurent series has zero residue. ∎

For instance over \(E=k(u)\) consider \(du\wedge dy/(y^2-u)\). At the closed point \(y^2=u\) the residue is \(du/(2\theta)=d\theta\). The lift gives
\[
\operatorname{Tr}\bigl(\theta\,d\log(y-\theta)\bigr)
   =\frac{2u\,dy-y\,du}{y^2-u},\qquad
d\left(\frac{2u\,dy-y\,du}{y^2-u}\right)
   =\frac{du\wedge dy}{y^2-u}.
\]
The term \(-y\,du\) comes from differentiating \(\theta\). The nonzero relative residue rules out integration in \(y\) alone.

In general, if \(\omega\) has just one finite pole \(p\) and is regular at infinity, the residue theorem puts \(\rho_p\) in the kernel of trace. In testing its exactness one may restrict the primitive to that kernel by subtracting its normalized trace.

[Chapter 1B](01-certificates.md#restriction-to-the-generic-point) applies the lemma to the ambient space of a hypersurface and obtains a strict certificate from a primitive on the hypersurface. [Chapter 2](02-explicit-constructions.md#moving-point-currents-on-a-cubic-cover) computes (5) on a cyclic cover. For a fourfold, [§3.2](03-geometric-support.md#curve-fibrations-of-fourfolds) interprets the kernel of the map to \(I\) in terms of supports. [§4.7](04-known-locus-and-frontier.md#47-plane-sections-and-moving-points) applies this to plane sections of a sextic.
