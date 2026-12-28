# 12. Quadratic nets and pair correspondences

[Previous: weighted threefolds](11-weighted-threefolds.md) · [Contents](README.md) · [Next: Hodge-locus families](13-hodge-families.md)

A basepoint-free net of ternary quadrics defines a four-to-one map of projective planes. The six unordered pairs in a general fiber are parametrized by the component lines of singular conics in the net. For sextics obtained by substitution through the net, this pair cover becomes a fourfold fibered in Fano threefolds. Its incidence with the original cover supplies the invariant fourth cohomology.

We work over \(\mathbb C\) with rational cohomology. The support and boundary arguments are those of [Chapter 2, §§2.1–2.2](02-geometric-support.md).

## 12.1 The quadratic-net theorem

Let \(Q_0,Q_1,Q_2\) be quadratic forms in \(Y_0,Y_1,Y_2\), and give \(X_0,X_1,X_2,U_0,U_1,U_2\) weights \((1,1,1,2,2,2)\).

::: theorem quadratic-net

Suppose
\[
F(X,Y)=G\bigl(X,Q_0(Y),Q_1(Y),Q_2(Y)\bigr)
\]
defines a smooth sextic fourfold \(V\subset\mathbb P^5\), with \(G\) of weighted degree six. For \(\tau(X,Y)=(X,-Y)\),
\[
H^4(V,\mathbb Q)^\tau\subseteq N^1_{\text{a}}H^4(V,\mathbb Q).
\]
One divisor therefore supports the entire invariant fourth cohomology. The conclusion holds for every smooth factorization of this form, including nets with singular or reducible discriminant. No additional linear symmetry is assumed.

:::

The theorem also applies after interchanging the two coordinate blocks: their sign involutions agree projectively. By [@all-pole-orders], the cohomological statement gives certificate existence for every allowed numerator at every positive pole order.

## 12.2 Transfer through unordered pairs

Let \(S\to B\) be a generically finite cover of degree \(n\). On the étale locus select any monodromy-stable set of unordered pairs of distinct sheets. Regard the sheets as vertices and the chosen pairs as edges of a graph. Let \(Z\) be the resulting edge cover. In statements about projective cohomology take smooth projective models of all components.

::: corollary pair-transfer

If every connected component of the graph contains an odd cycle, then point-pair incidence induces an injection
\[
H^k_\eta(S)\longrightarrow H^k_\eta(Z).
\]
In particular, for all pairs and \(n>2\), support on \(Z\) suffices for support on \(S\).

:::

*Proof.* The sheet map sends \(x\) to \((x_i+x_j)_{\{i,j\}}\). In its kernel the values alternate along paths. An odd cycle forces the common value up to sign to vanish on its component. Conversely every bipartite component contributes one kernel direction. Apply [@incidence-criterion]. ∎

For the complete graph one reads off a left inverse directly. For three distinct indices,
\[
2\cdot x_i=(x_i+x_j)+(x_i+x_k)-(x_j+x_k).
\]
Averaging this formula over \(j,k\) makes it equivariant. Thus the base itself requires no support hypothesis. For a cover with several orbits of pairs the odd-cycle criterion can save entire components of the edge cover.

::: remark four-sheets Pair complementation

For four sheets there is a useful refinement. Pair complementation carries \(x_i+x_j\) to \(\sum x_l-(x_i+x_j)\). On the trace-free summand of the point space the incidence map is therefore an isomorphism onto the negative summand for complementation, both of dimension three. The composite of incidence followed by its transpose acts on the trace-free summand by \(2\), since the full matrix satisfies \(A^t\cdot A=2\cdot I+J\), with \(J\) the all-ones matrix. This separates the part from the base whenever only the negative summand on the pair cover is accessible.

:::

## 12.3 The finite quadratic map

*Proof of [@quadratic-net].* We will apply [@pair-transfer] to a four-sheeted cover of the weighted hypersurface
\[
W=\{G(X,U)=0\}\subset\mathbb P(1,1,1,2,2,2).
\]

### Basepoint-freeness and degree

Smoothness of \(V\) forces the quadrics to have no common projective zero. If \(Q(y)=0\) for \(y\ne0\), then \((0,y)\) is a singular point of the affine cone of \(F\): the weighted degree-six polynomial \(G\) has no constant or linear terms, so \(G(0)=\nabla G(0)=0\), and the chain rule gives \(\nabla F(0,y)=0\).

The resulting morphism
\[
q:\mathbb P^2_Y\longrightarrow\mathbb P^2_U,
\qquad [Y]\longmapsto[Q_0(Y):Q_1(Y):Q_2(Y)]
\]
is finite. Its pullback of a line is the ample bundle \(\mathcal O_{\mathbb P^2}(2)\), which excludes positive-dimensional fibers. Its degree is \(2^2=4\); in particular, the quadrics are linearly independent.

The affine map \(Q:\mathbb A^3\to\mathbb A^3\) is finite and flat of degree eight. Indeed, the three quadrics form a homogeneous system of parameters and a regular sequence. The polynomial ring in the \(Y\)'s is a finite free module over \(\mathbb C[Q_0,Q_1,Q_2]\), of rank \(2^3\). Thus
\[
\Phi:V\longrightarrow W,\qquad [X,Y]\longmapsto[X,Q(Y)]
\]
is finite of degree eight, as seen on a chart \(X_i\ne0\). The induced map \(V/\tau\to W\) has degree four.

### The weighted base

The affine cone map \((X,Y)\mapsto(X,Q(Y))\) is finite and surjective, with only the origin over the origin. A singular nonzero point of the cone of \(W\) would lift by the chain rule to a singular nonzero point of the cone of \(V\). Hence \(W\) is quasismooth.

The projection \(W\dashrightarrow\mathbb P^2_U\) is dominant. To see this, \(G(X,0)=F(X,0)\) defines a smooth plane sextic: a singular point of that restriction would be singular for \(F\), whose derivatives in \(Y\) vanish along \(Y=0\). For fixed \(u\ne0\), the polynomial \(G(x,u)\) in three affine variables has this nonzero degree-six leading term, so its zero set is nonempty. Consequently the inverse image in \(W\) of the generic étale locus of \(q\) is nonempty.

## 12.4 The singular-conic curve and its threefold fibers

Write
\[
Q_\lambda(Y)=\sum_i\lambda_i\cdot Q_i(Y)=Y^t\cdot A(\lambda)\cdot Y,
\qquad A(\lambda)=\sum_i\lambda_i\cdot A_i,
\]
with symmetric matrices \(A_i\), and set
\[
E=\{\det A(\lambda)=0\}\subset\mathbb P^2_\lambda.
\]

A general fiber \(q^{-1}(u)\) consists of four distinct points, with no three collinear. Otherwise the two independent conics defining the fiber would both contain their line, contradicting finiteness. The conics through the four points form the pencil \(\lambda\cdot u=0\). Its three singular members are the unions of pair-lines given by the three partitions into two pairs. They are distinct and have rank two. Since a general line in the \(\lambda\)-plane has these three distinct intersections, \(E\) is a reduced cubic, every component is generically rank two, and the rank-one locus is finite.

Let \(\widehat E\) be the normalization of the closure of the curve of pairs \((\lambda,L)\), where \(Q_\lambda\) has rank two and \(L\) is one of its component lines. It is a possibly disconnected smooth projective curve, generically two-to-one over \(E\). Define
\[
Z=\{(e,p)\in\widehat E\times W:
       \lambda(e)\cdot U(p)=0\}.
\]
The fiber over \(e\) is
\[
W_{\lambda(e)}
=\{G(X,U)=0,\ \lambda(e)\cdot U=0\}
\subset\mathbb P(1^3,2^3),
\]
a degree-six hypersurface in \(\mathbb P(1,1,1,2,2)\) after eliminating one weight-two coordinate. Every fiber has pure dimension three because \(G(X,0)\ne0\); hence every four-dimensional component of \(Z\) dominates its component of \(\widehat E\).

Restrict to \(X\ne0\), \(U\ne0\), and the generic étale locus of \(q\). On a further dense open \(W^\circ\), the map \(Z^\circ\to W^\circ\) is precisely the six-sheeted unordered-pair cover of \((V/\tau)^\circ\to W^\circ\). A pair of the four projective \(Y\)-points lies on a unique component line of a unique singular conic in their pencil. This identification is invariant under monodromy and hence identifies the finite étale covers themselves.

### Quasismoothness along every discriminant component

::: lemma net-quasismoothness

For each irreducible component of \(E\), the hypersurface \(W_\lambda\) is quasismooth for general \(\lambda\) on that component.

:::

*Proof.* Suppose the incidence of nonzero singular cone points of \(W_\lambda\) dominates a component \(E_0\). After a finite extension of its function field, choose affine cone representatives \(\lambda\) and \((x,u)\) for such a point. The critical equations are
\[
G_X(x,u)=0,\qquad
G_U(x,u)=c\cdot \lambda,\qquad
G(x,u)=0,\qquad
\lambda\cdot u=0.
\]
Quasismoothness of \(W\) gives \(c\ne0\). Also \(u\ne0\): if \(u=0\), then \((x,0)\) is already a singular nonzero cone point of \(F\).

A nonzero derivation of \(\mathbb C(E_0)\) extends to the finite field extension. Differentiating \(G(x,u)=0\), with its fixed coefficients, gives
\[
0=dG=c\cdot (\lambda\cdot du).
\]
Differentiating \(\lambda\cdot u=0\) therefore yields
\[
\lambda\cdot u=0,\qquad d\lambda\cdot u=0.
\]
At the generic point of the reduced curve \(E_0\), the vectors \(\lambda,d\lambda\) span its projective tangent line. Thus
\[
u\ \text{is proportional to}\ \nabla_\lambda\det A(\lambda).
\]

Let \(y_\lambda\) generate the kernel of the rank-two matrix \(A(\lambda)\). Its adjugate is \(c'\cdot y_\lambda\cdot y_\lambda^t\), with \(c'\ne0\), and hence
\[
\partial_{\lambda_i}\det A
=\operatorname{tr}\bigl(\operatorname{adj}(A)\cdot A_i\bigr)
=c'\cdot Q_i(y_\lambda).
\]
Basepoint-freeness makes \(Q(y_\lambda)\ne0\). After a further quadratic extension and rescaling \(y_\lambda\), we may assume \(Q(y_\lambda)=u\). The critical equations now give
\[
F(x,y_\lambda)=0,\qquad F_X(x,y_\lambda)=0,\qquad
\nabla_YF(x,y_\lambda)
=2\cdot c\cdot A(\lambda)\cdot y_\lambda=0.
\]
This contradicts smoothness of \(V\). ∎

### Fano fibers and the support conclusion

A quasismooth \(W_\lambda\) is integral: distinct components of its affine hypersurface cone would intersect away from the vertex, producing singularities there. Weighted adjunction gives
\[
K_{W_\lambda}=\mathcal O_{W_\lambda}(6-3-4)
             =\mathcal O_{W_\lambda}(-1).
\]
Its only possible singularities are local quotients \(\mathbb A^3/\{\pm1\}\), obtained by eliminating the invariant coordinate in a chart along \(X=0\). They are klt. Indeed blowing up the vertex of this Veronese cone gives the total space of \(\mathcal O_{\mathbb P^2}(-2)\). The exceptional divisor has normal bundle \(\mathcal O(-2)\), so adjunction gives restriction \(\mathcal O(-1)\) for the canonical bundle and discrepancy \(1/2\).

By [@net-quasismoothness] and [@uniruled-support], a smooth model of a general fiber over each component of \(\widehat E\) has \(H^3_\eta=0\). Applying [@relative-support] component by component gives \(H^4_\eta(\widetilde Z)=0\). Now [@quotient-transfer] and [@pair-transfer] for the four sheets of \(V/\tau\to W\) give
\[
H^4_\eta(V)^\tau\simeq H^4_\eta(V/\tau)\hookrightarrow H^4_\eta(\widetilde Z)=0.
\]
Here the middle term is computed on a smooth projective model. Taking a finite union of supports proves [@quadratic-net]. ∎

## 12.5 Scope of the construction

The diagonal net \(\langle Y_0^2,Y_1^2,Y_2^2\rangle\) gives sextics even in each \(Y_i\); arbitrary nets allow the same conclusion without requiring three coordinate reflections. Every basepoint-free net has smooth members: a general pullback \(g_3(Q(Y))\) is a smooth plane sextic by Bertini, and its sum with a smooth plane sextic in \(X\) is smooth by the affine-cone gradient criterion.

::: remark quadratic-net-dimension Recovering the net

For the dimension of the family and the recovery of the net from a general equation, see [§14.1](14-coefficient-families.md#quadratic-nets-and-recovery-from-the-equation).

:::

The odd-cycle condition in [@pair-transfer] explains the degree restriction. For \(n=2\) the graph consists of one edge. The sum of the two entries annihilates the trace-free part. This occurs for the quadratic space
\[
\langle Y_0^2,Y_0\cdot Y_1,Y_1^2,Y_2^2\rangle,
\]
whose plane map has degree two onto a quadric cone.

A general four-dimensional space of ternary quadrics instead maps the plane birationally onto a quartic surface in \(\mathbb P^3\). On a general line in the \(Y\)-plane, its restrictions span the three binary quadrics. Eliminating their one linear relation leaves three weight-two coordinates with the quartic relation defining a conic. The resulting threefold is a weighted complete intersection of degrees \((4,6)\) in \(\mathbb P(1,1,1,2,2,2)\), with
\[
K=\mathcal O(4+6-9)=\mathcal O(1).
\]
It therefore supplies no Fano-fiber argument of the kind used above. Extending this construction to larger quadratic spaces requires a different incidence correspondence or a support theorem for these threefolds.
