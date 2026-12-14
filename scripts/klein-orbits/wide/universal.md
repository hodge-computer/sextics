# Extension to every auxiliary hyperplane

The [embedded deformation argument](curve.md) uses ranks checked for six whole curve sections. The following independent algebraic argument extends its lifting implication to every auxiliary hyperplane of each new period-three representative. Work over an algebraically closed residue field $`k`$ of characteristic five. Keep the sign convention $`F_0=\operatorname{Pf}(M)-qR`$.

## Every hyperplane gives the expected dimension

Let $`Y=V(q)\subset\mathbf P^5`$, $`Z=V(q,F_0)\subset Y`$. In the three cases under consideration $`Y`$ is a smooth quadric and $`Z`$ is a smooth complete intersection threefold by the [discriminant test](quadric.md). On $`Z`$, $`M`$ has rank four everywhere. Indeed rank at most two would force $`dF_0=-R\,dq`$, contradicting smoothness. Let $`K\subset\mathcal O_Z^6`$ denote its rank-two kernel, with the matrix viewed as a map to $`\mathcal O_Z(2)^6`$.

For $`j:Z\hookrightarrow Y`$ there is an exact sequence

$$
0\longrightarrow\mathcal O_Y(-2)^6
  \xrightarrow{M}\mathcal O_Y^6
  \longrightarrow j_*K^\vee\longrightarrow0.
$$

The first map is generically invertible. Its cokernel is killed by $`F_0|_Y`$ by the Pfaffian adjugate identity. Thus it equals its restriction to $`Z`$, extended by zero. On $`Z`$ the image of the skew matrix is the annihilator of $`K`$, proving the assertion. The quadric has no intermediate cohomology for its line bundles by the hypersurface sequence. Hence constant covectors map isomorphically to $`H^0(Z,K^\vee)`$, and $`H^0(Z,K^\vee(-a))=0`$ for every $`a>0`$.

Choose any hyperplane $`H`$ in the six-dimensional row space and write $`B`$ for the restriction of $`M`$ to $`H`$. On $`Y`$, the rank-at-most-two locus of $`B`$ lies in $`Z`$ by Pfaffian expansion in an adapted basis. Its underlying set consists of the points where $`K_z\subset H`$. Indeed the four-dimensional quotient by $`K_z`$ is symplectic and the image of $`H`$ in it has dimension three or four. The restricted form has rank two in the first case and four in the second.

Thus the underlying set is the zero locus of the section of $`K^\vee`$ defined by the equation of $`H`$, which is nonzero by the preceding cohomology computation. There is no divisorial zero. On the smooth threefold $`Z`$ every divisor is Cartier and by [SGA 2, Exposé XII, Corollaire 3.7](https://grothendiecksga.com/read/sga2/en/XII-3.html), $`\operatorname{Pic}(Z)=\mathbf Z[\mathcal O_Z(1)]`$. A nonempty effective divisor would have class $`\mathcal O_Z(a)`$, $`a>0`$, contradicting the vanishing for $`K^\vee(-a)`$.

The locus has projective dimension at least one. On the five-dimensional affine quadric cone take the graph of the ten entries of $`B`$ in affine space of dimension $`6+10`$. It meets the product of affine six-space and the cone of five-by-five skew matrices of rank at most two at the origin. This product has codimension three, so the intersection has local dimension at least two. Consequently the rank locus in $`Y`$ has dimension exactly one. Its matrix rank there is exactly two, since a zero restriction would force the full matrix to have rank at most two. On a skew pivot chart three equations suffice, so the scheme is locally a complete intersection in $`Y`$, including when singular.

## Every embedded tangent comes from varying the presentation

Put $`T=k[X,Y]/(q)`$, a Cohen–Macaulay graded domain, and $`P=(P_0,\ldots,P_4)^{\mathsf T}`$ the signed four-index Pfaffian column of $`B`$, with $`BP=0`$. The ideal $`(P)`$ in $`T`$ has height three. The alternating resolution over $`T`$ gives $`\ker B=T P`$, by the same rank and grade argument as in [the tested cases](curve.md). Its quotient $`A=T/(P)`$ is Cohen–Macaulay of dimension two. In particular it is saturated in the ambient polynomial presentation and represents the homogeneous sections of the whole curve.

We first establish a relation among the products $`P_iP_j`$. Consider the following graded free complex over $`T`$, where $`\mathrm{Alt}_5,\mathrm{Mat}_5,\mathrm{Sym}_5`$ denote the spaces of alternating, arbitrary and symmetric matrices of size five over $`k`$.

$$
0\to \mathrm{Alt}_5\otimes T(-12)
   \xrightarrow{L\mapsto BL}
   (\mathrm{Mat}_5/k\,\mathrm{Id})\otimes T(-10)
   \xrightarrow{D\mapsto DB+(DB)^{\mathsf T}}
   \mathrm{Sym}_5\otimes T(-8)
   \xrightarrow{S\mapsto P^{\mathsf T}SP} T .
$$

The middle free space is the quotient by the scalar matrices, without choosing a trace splitting. This distinction matters in characteristic five. The maps compose to zero since $`BLB`$ is alternating and $`BP=0`$.

Where $`B`$ has rank four the three maps have ranks $`10,14,1`$, respectively. To check the first rank, $`BL`$ scalar implies it is zero by rank. Hence the image of $`L`$ has dimension at most one, forcing $`L=0`$. For the middle map choose a basis in which $`B`$ is a nondegenerate four-by-four alternating block and a zero final row and column. The products $`DB`$ range over all matrices with zero last column. Their symmetrizations are all symmetric matrices with bottom right entry zero, since two is invertible. The last map has rank one since $`P\ne0`$. The basis change on $`B`$ is a congruence, and varying $`D`$ through all matrices preserves the rank computation. The requisite minor ideals therefore have grade at least three. The ranks add correctly at each positive term, so the [Buchsbaum–Eisenbud exactness criterion](https://eisenbud.github.io/papers/pdfs/1973-002.pdf) gives exactness in positive degrees.

Now let $`U\in A_4^5`$ be the five variations of $`P`$ induced by any embedded tangent, and $`V\in A_2`$ the variation of $`q`$. The identity $`BP=0`$ in the ambient polynomial ring forces $`BU=0`$ on the curve. Lift $`U`$ to degree four over $`T`$ and choose a matrix $`D`$ of quadrics over $`T`$ satisfying

$$
BU+DP=0 .
$$

Then $`P^{\mathsf T}DP=0`$. Exactness of the preceding complex in degree ten gives a constant matrix $`C_0`$ with

$$
D+D^{\mathsf T}= C_0 B+(C_0 B)^{\mathsf T}.
$$

Thus $`D'=D-C_0B`$ is alternating and $`BU+D'P=0`$. Differentiating the universal Pfaffian relation gives $`B\,dP_B(D')+D'P=0`$. Subtracting, $`U-dP_B(D')\in T P`$, so these two variations agree on the curve. Lift $`D'`$ to an alternating matrix of ordinary quadrics and lift $`V`$ independently to an ordinary quadric. These variations realize the given embedded tangent, as the six equations generate the ideal.

The proof depends only on the expected dimension, the specified Pfaffian identities and the characteristic being different from two. It permits singular sections.

## Consequence for the obstruction

Apply the square-zero induction and the prescribed last-column and quartic corrections in [`curve.md`](curve.md). For an arbitrary adapted basis, choose its determinant to be one and use a lift of determinant one. Undoing it at the end recovers the given initial presentation. The [unrestricted presentation obstruction](../tangent/rigidity.md) therefore excludes every flat embedded lift of every whole auxiliary section of the three new representatives in the prescribed sextic. Diagonal changes of coordinates transport the assertion with the corresponding transformed target. This conclusion does not extend automatically to an individual component of a reducible section, to a cycle with different specialization, or to other residue orbits.
