# A direct argument for arbitrary curve lifts

This is a second proof of the lifting implication in [the uniform argument](universal.md). It works directly over truncated valuation rings. It uses neither a normal tangent rank calculation for an individual hyperplane nor the symmetric-square complex.

Let $`C`$ be a whole expected-dimensional section associated to one of the residue representatives and an auxiliary hyperplane. All hyperplanes have this dimension by the first section of [`universal.md`](universal.md). In a determinant-one adapted basis, write $`B`$ for the five-by-five alternating block and $`p`$ for its column of signed maximal Pfaffians. Let $`q`$ be the correcting quadric. The identities in the residue field are

$$
Bp=0,\qquad I_C=(q,p_1,\ldots,p_5),\qquad F_{\rm red}=m^{\mathsf T}p-qR .
$$

We keep the given $`m,R`$ as prescribed reductions. Over $`T=k[z]/(q)`$ the height-three Pfaffian complex

$$
0\longrightarrow T(-10)\xrightarrow{p} T(-6)^5
 \xrightarrow{B} T(-4)^5 \xrightarrow{p^{\mathsf T}} T
$$

is exact in positive degrees by the [free-complex exactness criterion](https://eisenbud.github.io/papers/pdfs/1973-002.pdf). Indeed the required minors have grade at least three by the height of $`(p)`$ and the principal minors $`p_i^2`$. Its quotient is Cohen–Macaulay of dimension two, so the ideal is saturated and $`H^1(\mathcal I_C(d))=0`$ in every degree. In particular the five degree-four generators are independent modulo $`q`$.

## Arbitrary flat deformation of the curve

Let $`A=\mathcal O/(\pi^n)`$ for a discrete valuation ring over five, and suppose $`C_A`$ is a flat embedded lift. In each nonnegative degree, the graded ideal $`I_{A,d}`$ of forms vanishing on $`C_A`$ is free over $`A`$, reduces onto $`I_{C,d}`$, and has free quotient in $`A[z]_d`$. To see this, the ideal sheaf is flat because the structure sheaves of the ambient space and the curve are flat. The successive layers for its twists are copies of the special ideal sheaf. The $`H^1`$ vanishing yields surjectivity on sections at each step and length $`n\dim_k I_{C,d}`$. A lifted basis of the special sections is independent in the ambient free module, even a direct summand by a unit minor, and the length gives equality.

Choose a lift $`q'`$ in degree two, and a row $`P'`$ lifting $`p^{\mathsf T}`$ in degree four. They generate the ideal degreewise by Nakayama. Work in $`T'=A[z]/(q')`$, whose graded pieces are free by primitivity. Lift the resolution to

$$
0\longrightarrow T'(-10)\xrightarrow{p'}T'(-6)^5
 \xrightarrow{B'} T'(-4)^5 \xrightarrow{P'} T' .
$$

At this stage $`B'`$ need have no symmetry. Indeed the quotient by the ideal is free in each degree. Each successive kernel is degreewise free, and formation of that kernel commutes with reduction, by splitting each surjection over $`A`$. Lift the specified generators of each successive special kernel, then apply Nakayama in each degree. The leftmost map is injective by the same argument. The lifts reduce to the indicated maps, including $`p'\equiv p`$.

## Recovering the alternating matrix

For any one generator $`a=P'_i`$, choose its coordinate column $`h_0`$ so $`P'h_0=a`$. Exactness gives homogeneous matrices $`h_1,h_2`$ with

$$
aI-h_0P'=B'h_1,\qquad aI-h_1B'=p'h_2 .
$$

For the first identity multiply on the left by $`P'`$ and lift the columns from its kernel. For the second multiply on the left by $`B'`$ and use the first. Multiplying the second on the right by $`p'`$ and using injectivity gives $`a=h_2p'`$. Degree shows that $`h_2`$ is a row of constants. Stacking the five rows gives

$$
(P')^{\mathsf T}=U p',\qquad U\equiv I\pmod\pi
$$

by independence in degree four on the special fiber. In particular $`U`$ is invertible. Let $`L=B'U^{-1}`$. Then $`P'L=0`$ and $`L(P')^{\mathsf T}=0`$. The skew matrix

$$
B''=(L-L^{\mathsf T})/2
$$

still kills $`(P')^{\mathsf T}`$ and reduces to $`B`$.

The signed Pfaffian column of $`B''`$ lies in its degree-four kernel. This kernel is generated over $`A`$ by $`(P')^{\mathsf T}`$. Indeed its reduction lies in the special kernel $`kp`$. Subtract the corresponding multiple, then do the same on each $`\pi`$-adic layer, using freeness of $`T'_4,T'_6`$ to identify layers. Thus the Pfaffian column is a unit times $`(P')^{\mathsf T}`$, the unit reducing to one. Lift the skew quadratic entries from $`T'`$ to $`A[z]`$, taking care to reduce to the original entries of $`B`$ as polynomials by adjusting multiples of $`q'`$. Its Pfaffians and $`q'`$ generate exactly $`I_A`$.

## Prescribing the remaining column

If the deformed curve lies in a given sextic $`F_A`$, that sextic lies in the degree-six ideal just described. Choose any lifts of the original $`m,R`$. The discrepancy between $`F_A`$ and the resulting presentation lies in $`I_{A,6}`$ and reduces to zero. By the direct summand assertion it belongs to $`\pi I_{A,6}`$. Write it as a combination of the five lifted Pfaffians with quadratic coefficients and $`q'`$ with quartic coefficient, all divisible by $`\pi`$. Absorb them into the last column and the quartic while preserving their reductions. Undo the determinant-one change of basis, which lifts over $`A`$ by adjusting a unit on one row.

This reconstructs a corrected Pfaffian presentation with the prescribed reduction from *any* flat embedded lift of the whole curve. Taking $`n=\min(\nu(5),\nu(t))+1`$ contradicts the [unrestricted obstruction](../tangent/rigidity.md) on every one of the three new orbits. The argument does not require the lifting family itself to have any group symmetry.
