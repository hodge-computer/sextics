# Why the new whole curves cannot lift even as arbitrary embedded curves

Work in characteristic five at any of the three period-three representatives in the [quadric calculation](quadric.md), using either the coordinate hyperplane or the displayed sheared hyperplane. Let $`C\subset\mathbf P^5`$ denote the **whole** curve scheme, including its scheme structure. Write the matrix in that basis as

$$
M=\begin{pmatrix}B&m\\-m^{\mathsf T}&0\end{pmatrix},\qquad
 P_i=(-1)^i\operatorname{Pf}(B_{\widehat i}),\qquad
 F_0=m^{\mathsf T}P-qR .
$$

Indices start at zero. In the polynomial ring $`S=k[X_0,X_1,X_2,Y_0,Y_1,Y_2]`$ put $`I=(P_0,\ldots,P_4,q)`$ and $`A=S/I`$. The sheared hyperplane gives a smooth curve of degree 80 and arithmetic genus 241. The coordinate hyperplane gives a singular curve.

**Result.** Any flat embedded lift of $`C`$ contained in a prescribed lifting sextic would lift the original corrected Pfaffian presentation of that sextic, with the same reduction of the matrix, quadric and quartic. No symmetry or Pfaffian condition on the proposed curve lift is needed. Thus the separate *unrestricted presentation* obstruction applies even to these embedded curves. The conclusion also holds for a nonempty open of the auxiliary hyperplanes. The [uniform argument](universal.md) extends this to every auxiliary hyperplane. It does not concern independently chosen components or cycles that acquire extra components in the reduction.

## The tangent calculation

The ideal of the five Pfaffians has height three. It has height at least three since $`I`$ has height four. On a nonzero entry chart there are three local Pfaffian equations at a rank-two point, and rank zero on $`C`$ is impossible by height six of the full four-index ideal. The odd skew Pfaffian resolution for $`S/(P)`$ has ranks $`1,5,5,1`$ and shifts $`0,4,6,10`$. In this case exactness can also be checked directly by the free-complex exactness criterion. The complex has differentials $`P^{\mathsf T}, B, P`$, with the two compositions zero by the Pfaffian identity. The required ranks are $`1,4,1`$, and the four-row minors of $`B`$ include all $`P_i^2`$, so the three determinantal ideals have grade at least three. In particular $`S/(P)`$ is Cohen–Macaulay. Cutting by $`q`$ increases the height by one, so $`q`$ is a nonzerodivisor there. The mapping cone of multiplication by $`q`$ resolves $`A`$. Thus $`C`$ is arithmetically Cohen–Macaulay, $`I`$ is saturated and homogeneous sections in degrees 2, 4 and 6 are the corresponding pieces of $`A`$. Their dimensions are 20, 100 and 241.

An embedded tangent vector gives variations $`U_i\in A_4`$, $`V\in A_2`$ of the displayed five Pfaffians and the quadric, with $`BU=0`$ in $`A_6^5`$ by differentiating $`BP=0`$. These data determine the vector, since the displayed generators generate the ideal sheaf. For the present upper bound only the necessity of the relation is needed. The ranks computed by [`curve.py`](curve.py) apply to all six cases.

| Map | Rank |
|---|---:|
| $`A_4^5\to A_6^5,\ U\mapsto BU`$ | $`1651-1326=325`$ |
| $`S_2^{10}\to A_4^5,\ \delta B\mapsto dP_B(\delta B)`$ | $`305-130=175`$ |
| $`A_4^5\oplus A_2\to A_6^5\oplus A_6,\ (U,V)\mapsto(BU,m^{\mathsf T}U-RV)`$ | $`1841-1326=515`$ |

The first row bounds the dimension of embedded motions in projective space by $`500-325+20=195`$. The second row attains the entire space of $`U`$'s allowed by that bound. Arbitrary quadric variations give all twenty $`V`$'s. Thus *all* embedded motions are obtained by changing $`B,q`$. The third row gives precisely $`520-515=5`$ motions inside the fixed sextic.

The five directions from moving the auxiliary hyperplane are independent. For example, the derivative of the column of five Pfaffians when replacing the five basis vectors $`e_j`$ by $`e_j+\epsilon w_je_5`$ has $`i`$-th component a signed sum of $`w_j`$ times the complementary four-row Pfaffians with omitted indices $`i,j`$, $`j\ne i`$, by multilinearity. The fifteen four-row Pfaffians are independent modulo $`qS_2`$ for these matrices. Indeed, write $`J`$ for their ideal. The full presentation rank calculation gives $`\dim J_6=280`$, $`\dim(J_6+qS_4)=391`$, and $`\dim J_4=15`$ by the height-six Hilbert computation. Hence $`J_6\cap qS_4=qJ_4`$ by dimension. If $`0\ne ql\in J_4`$ for $`l\in S_2`$, then $`lS_2\subset J_4`$, impossible since 21 exceeds 15. The five Pfaffians omitting the last index are already in $`I_4`$, and the remaining ten therefore stay independent in $`A_4`$. Thus the five motions in the fixed sextic are all auxiliary.

## Lifting the embedded equations without a symmetry assumption

Let $`\mathcal O`$ be a complete discrete valuation ring with uniformizer $`\pi`$ and residue field extending the given field. We may pass to the completion of any proposed local lifting ring of this kind. Suppose there is a flat embedded lift $`\mathcal C\subset\mathbf P^5_{\mathcal O}`$ with special fiber $`C`$.

Start with $`B,q`$ modulo $`\pi`$. Suppose they have been lifted to define $`\mathcal C`$ modulo $`\pi^n`$. Lift the coefficients arbitrarily one order further. The new Pfaffian section is flat modulo $`\pi^{n+1}`$. Indeed its Pfaffian complex and the mapping cone are still complexes by polynomial identities. In each homogeneous degree these are finite free complexes reducing to exact complexes in positive degrees. Over a local Artinian ring one can split off unit pivots starting at the left end, leaving a free degree-zero cokernel. This proves flatness, also after passage to projective space.

The difference between this section and the prescribed $`\mathcal C`$ at order $`\pi^n`$ is an embedded tangent vector on $`C`$. Explicitly, on affine charts lift each common equation modulo $`\pi^n`$ to the two ideals and subtract. The difference is $`\pi^n`$ times a function whose class on $`C`$ is independent of the lifts, by flatness of the two quotients. The construction is linear over the ambient ring and factors through the special-fiber ideal, since changing a common equation by $`\pi`$ times another common equation changes the difference by zero at this order. Flatness identifies the reduction of the common ideal with the ideal of $`C`$. The classes glue and give a homomorphism from its ideal sheaf to $`\mathcal O_C`$. If this homomorphism vanishes then the two ideals agree, since their intersections with the layer $`\pi^n`$ are exactly $`\pi^n I_C`$ on each chart.

By the first two rank calculations this difference can be canceled by corrections $`\pi^n\delta B,\pi^n\delta q`$, with the sign chosen according to the order of subtraction. This proves the induction and gives compatible $`B_n,q_n`$ over all orders defining the prescribed lifted curve. Completeness lets us take the coefficientwise limit.

## Lifting the last column and the quartic with their reduction prescribed

Now suppose $`\mathcal C`$ lies on a sextic $`F`$ reducing to $`F_0`$. Begin with the original $`m,R`$. Given $`m_n,R_n`$ solving the presentation modulo $`\pi^n`$, lift them arbitrarily one order further to $`m',R'`$ and write

$$
F-{m'}^{\mathsf T}P(B_{n+1})+q_{n+1}R'=\pi^n E\pmod{\pi^{n+1}}.
$$

The left side vanishes on $`\mathcal C`$ modulo $`\pi^{n+1}`$. Flatness of its structure sheaf implies $`E|_C=0`$, by the identification of the last layer with $`\mathcal O_C(6)`$. Saturation of $`I`$ now gives

$$
E\in I_6=\sum_i P_i S_2+qS_4,\qquad E=\sum_i P_i b_i+qc .
$$

Replace $`m'`$ by $`m'+\pi^n b`$ and $`R'`$ by $`R'-\pi^n c`$, using any lifts of the indicated coefficients. This solves the identity one order further **without changing the initial last column or quartic**. No invertibility of $`R`$ or of any cofactor is required. The limits give a genuine presentation over $`\mathcal O`$. Undoing the initial determinant-one change of basis by its lifted shear restores precisely the original residue matrix. The argument works for arbitrary ramification.

The tangent hypotheses are open on a nonempty set of auxiliary hyperplanes. Near the smooth sheared section, smooth expected dimension persists by the rank condition and properness. The resolution gives constant dimensions in the relevant degrees. Rank at least 325 for the first map and at least 175 for the second are open conditions. Their ranks sum to at most 500 by $`BP=0`$ differentiated modulo $`I`$, so both ranks stay exact there. This suffices for the lifting argument on that open. A diagonal coordinate change also carries the argument to the corresponding translated curve and transformed target.

## Independent rank checks and replay

The script [`curve.py`](curve.py) uses monomials in the ambient polynomial ring. It appends columns of $`I_4`$ in each of five slots for the Pfaffian variation test, giving rank $`5(126-100)=130`$. It includes $`I_6`$ in each of six slots for the other tests, giving rank $`6(462-241)=1326`$. The sixth slot is unused in the first map. For the full sextic relation it adds variations of the five quartics, then the quadric, then all 66 invariant sextic monomials in the final slot, and finally all 462 sextics there. The cumulative ranks are $`1326,1821,1841,1850,1892`$. Thus among invariant sextic motions precisely $`66-(1850-1841)=57`$ can be absorbed by arbitrary embedded curve motions. For all sextics the analogous dimension is $`462-(1892-1841)=411`$, agreeing with the unrestricted presentation calculation.

A small C++17 helper [`zech.cpp`](zech.cpp) performs column elimination over the finite field of size $`5^6`$. It represents zero by 0 and $`g^j`$ by $`1+j`$. Python supplies the code for $`1+g^j`$ so that sums use $`g^a+g^b=g^b(1+g^{a-b})`$. Each pivot is normalized and reused to eliminate that coordinate. The executable is built in a temporary directory. Use the same dependencies as the height calculation, together with a C++17 compiler selected by CXX or c++.

~~~sh
python3 curve.py ../galois
~~~
