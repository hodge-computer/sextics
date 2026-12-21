# A degree-twelve pencil for three cubic decks

The three cube coordinates suggest a pencil on which a different symmetry is visible. On each fibre we need a rational divergence in **five** variables. We first produce one relation by moving a presentation of the equation as a sum of three products. Two classes of primes then propagate the relation to every required numerator. Specialization, pullback and pole reduction give `Submission.certificate` for [the prescribed sextic](instance.rec).

## The pencil

Write \((x,y,p,a,q,r)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). In these formulas \(q\) is a coordinate. The pole parameter in [the instance](instance.rec) is \(1\). Put

\[
 h=\frac{qr}{p^2},\qquad (X,Y,Z,U,V)=(qx,qy,qa,q^3,p^3).
\]

Over \(\mathbb C(h)\) take

\[
\begin{aligned}
 H={}&X^6+Y^6+Z^6+U^4+U^2V^2+h^6 V^4\\
 &+\tfrac57\big(XY^3Z^2+XYZ^4+XZ^2UV+Y^2ZU^2+h^3X^2ZV^2\big),\\
 P={}&X^3Z^3.
\end{aligned}
\]

These pull back to \(q^6F\) and \(q^6A\). The variables have weights \((2,2,2,3,3)\) and characters \((0,0,2,1,-1)\) modulo four. Thus \(H\) has bidegree \((12,0)\) and \(P\) has bidegree \((12,2)\).

The intermediate result used in [`DeckTarget.lean`](DeckTarget.lean) and [`DeckSeed.lean`](DeckSeed.lean) works for **every** nonzero \(H\) and every \(P\) of these bidegrees over a characteristic-zero field. It gives rational functions \(w_i\) in the five variables with

\[
 \sum_i\partial_i w_i=P/H^2.
\]

This includes singular members. For the required \(H\), nonvanishing follows by setting \(X=1\) and the other four spatial variables to zero.

## One moving presentation

Write \(z=(X,Y,Z,U,V)\) and let \(f\) be the universal linear combination of the 33 monomials of bidegree \((12,0)\), over the rational function field \(K\) of their coefficients. We use a curve of presentations

\[
 f=\mathcal Q(B)=B_0B_1+B_2B_3+B_4B_5
\]

with factor bidegrees \((4,0),(8,0),(6,0),(6,0),(6,2),(6,2)\). The concrete point and tangent of [`DeckSample.lean`](DeckSample.lean) are

\[
\begin{aligned}
 B_0&=2Z^2+2XY,& B_1&=2Z^4-2XYZ^2+2X^2Y^2,\\
 B_2&=2UV+2X^3+Y^3,& B_3&=2UV-2X^3-Y^3,\\
 B_4&=2U^2+2V^2,& B_5&=2U^2-4V^2,\\
 \dot B&=(0,0,6UV,6UV,-4V^2,-8V^2).
\end{aligned}
\]

Here \(\mathcal Q(B)=-4X^6-Y^6+4Z^6+4U^4-8V^4\), and \(d\mathcal Q_B(\dot B)=0\). The determinant with columns \(\partial_X B,\ldots,\partial_V B,\dot B\) is

\[
 18432Z V^2(XY-Z^2)(2U^2+V^2)(2X^3-Y^3).
\]

Its coefficient of \(X^3Z^3U^2V^2\) is \(-73728\). This monomial survives modulo the gradient ideal, which at this point is \((X^5,Y^5,Z^5,U^3,V^3)\).

### Passing to a curve over the generic equation

[`DeckDirections.lean`](DeckDirections.lean) supplies integer preimages of 24 times **each** of the 33 monomials under \(d\mathcal Q_B\). Taking the indicated homogeneous components and dividing by 24 gives 33 independent transverse directions. Adjoin \(\dot B\) and vary the presentation linearly in these 34 directions. The differential of the equation map in the transverse coordinates is the identity at the origin. Its 33 coefficients are therefore algebraically independent. The function field \(L\) of this slice is essentially of finite type over \(K\), with transcendence degree one.

For a varying presentation let \(T\) be the transverse derivative matrix and \(b\) the derivative column for \(\dot B\). The velocity \((\det T,-\operatorname{adj}(T)b)\), in the order tangent then transverse, kills the coefficients of \(f\) and specializes to the original tangent. This yields a \(K\)-derivation \(\delta\) on \(L\). See [`DeckSection.lean`](DeckSection.lean) and [`DeckFiber.lean`](DeckFiber.lean).

Write \(J=\det(\partial_X B,\ldots,\partial_V B,\delta B)\) over this field. We need \(J\notin(\partial_i f)\) even with coefficients in \(L\). A putative ideal representation could have poles at the displayed point. To avoid specializing it, put \(d=(5,5,5,3,3)\) and replace the monomial \(z^e\) by the word

\[
 W_e=\prod_i z_i^{e_i\bmod d_i}(\partial_i f)^{\lfloor e_i/d_i\rfloor}.
\]

In each bidegree the word matrix specializes to an invertible diagonal matrix. Normalize its columns by those diagonal entries. The Cramer coordinate of the reduced exponent \((3,0,3,2,2)\) specializes to the nonzero coefficient above. It annihilates every gradient multiple because multiplying a word by \(\partial_i f\) adds \(d_i\) to its index in position \(i\). This is [`DeckSurvival.lean`](DeckSurvival.lean).

## From the curve to a rational divergence

The universal gradient ideal has radical the origin ideal. Indeed, at a diagonal equation the words reduce to monomials up to nonzero constants. In high enough degree every word contains a partial, so the same basis argument puts high powers of all variables in the universal gradient ideal.

Apply `KoszulTrace.GradedNonexact.separate6` from [`GradedNonexact.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedNonexact.lean). The six-factor Koszul supertrace identity and the non-exactness theorem on a curve give a \(K\)-linear functional \(m:L\to K\) with \(m(\delta L)=0\) for which \(G=m(J)\) still survives modulo the gradient. The functional acts coefficientwise. The column degrees give \(G\) bidegree \((24,2)\).

To see why the same \(G\) gives a **rational divergence**, first note that \(B_0\ne0\) and \(B_0,B_2\) are relatively prime. A divisor of \(B_0\) is independent of \(U,V\) by weight. A common divisor would divide \(\partial_U\partial_V B_2\), a constant which is nonzero at our point. Consequently the ideal \((B_0,B_2)\) contains a nonzero element of \(K[z]\). Otherwise a prime over it disjoint from the nonzero base polynomials would have codimension at least two over \(L\) while retaining five algebraically independent coordinates over \(K\), impossible since \(\operatorname{trdeg}_K L=1\).

After inverting only nonzero elements of \(K[z]\), choose \(c_0B_0+c_2B_2=1\). Deform \(B_4\) to \(sB_4\), adding \((1-s)B_4B_5c_0\) to \(B_1\) and \((1-s)B_4B_5c_2\) to \(B_3\). This preserves \(\mathcal Q\). At \(s=0\) the Jacobian has a zero row. Differentiating the determinant in \(s\) gives the divergence of the cofactor current in the five spatial directions and \(\delta\). The current is tangent to \(f\) because the deformation fixes \(\mathcal Q\). Integrate the polynomial identity from zero to one and apply \(m\). All denominators are in the base, so projection commutes with the spatial derivatives and kills the sixth derivative. We obtain a five-component field \(v\) over \(K(z)\) with

\[
 \operatorname{div}v=G,\qquad v(f)=0,\qquad
 \operatorname{div}(v/f^3)=G/f^3.
\]

[`DeckCurrent.lean`](DeckCurrent.lean) proves this descent. The nonzero class of \(G\) supplies the initial relation needed below.

## Propagation to all required numerators

We give the details of the passage from one relation to the whole space. This step uses the universal family. The final specialization to the pencil comes afterwards.

### Reduction and a nonzero relation

Use the twist-one operators and normalized symbols

\[
 \nabla_D u=D u-uD(f)/f,\qquad [B]_j=j! B/f^j.
\]

A symbol is exact if it is a sum of \(\nabla_{\partial_i} u_i\). This is equivalent to ordinary rational divergence after division by \(f\), since \(\partial_i(u/f)=\nabla_{\partial_i}u/f\). In particular \([G]_2\) is exact. The identity

\[
 \nabla_D[B]_j=[DB]_j-[B\,Df]_{j+1}
\]

gives reduction for spatial derivatives and a connection on relations for coefficient derivatives. These operators commute when the derivations commute.

Use the normalized Fermat point \(f_0=\sum_i z_i^{d_i+1}/(d_i+1)\), taking the universal parameters relative to this origin. The word matrix of [`DeckNormal.lean`](DeckNormal.lean) now specializes to the identity. Expansion in words followed by reduction replaces a gradient factor by differentiation of its multiplier, lowering the pole index. Precisely the reduced exponents

\[
 0\le e_i<d_i,\qquad \deg(z^e)=(12j,2)
\]

are retained. There are 24 at each of \(j=1,2\), and none at other levels. These 48 symbols give the frame in [`DeckFrame.lean`](DeckFrame.lean). At level two the highest part of the reduction agrees with the original numerator modulo the gradient ideal. Since \(G\) survives, reducing its symbol and clearing coefficient denominators yields a nonzero polynomial vector giving an exact linear combination over the generic field.

Let \(W\subseteq\mathbb Q^{48}\) consist of values at the Fermat point of all such polynomial relations. The first vector could vanish at this point. Differentiate along a shortest list of coefficient directions for which some component has nonzero derivative there. In the connection formula all terms involving fewer differentiations of the coefficients then vanish at the origin. The resulting relation has nonzero value. In this argument the word reductions can be cleared using determinants with value one at the origin. Thus \(W\ne0\). See [`DeckReduction.lean`](DeckReduction.lean) and [`DeckRelations.lean`](DeckRelations.lean).

### Two classes of primes

For a deformation monomial \(z^e\) of bidegree \((12,0)\), differentiating a polynomial coefficient times a symbol differentiates the coefficient and subtracts the symbol with exponent shifted by \(e\) and pole index raised by one. The two operations commute. Iterate \(\ell\) times at a sufficiently large prime \(\ell\). The intermediate binomial coefficients vanish modulo \(\ell\), and the pure coefficient derivative vanishes by the degree bound. The surviving term is minus the Fermat reduction of the shift by \(\ell e\).

For clarity, the reduction of an exponent \(a\) has at most one output, indexed by the residues \(a_i\bmod (d_i+1)\) when reduced. Its multiplier is the product of the integers \(w_{d_i}(a_i)\) determined by

\[
 w_d(n)=1\quad(0\le n<d+1),\qquad
 w_d(n+d+1)=(n+1)w_d(n).
\]

If a residue equals \(d_i\), the output vanishes. Denote the resulting shift matrix by \(M_{\ell,e}\), with the input indexing its rows. For any \(v\in W\) and annihilator \(\lambda\in W^\perp\), [`DeckPropagation.lean`](DeckPropagation.lean) obtains

\[
 v^{\mathsf T} M_{\ell,e}\lambda=0\pmod{\ell}
\]

for all sufficiently large primes, using one fixed polynomial lift of \(v\). The bound controls the coefficient denominators, degrees and entries of \(\lambda\) before iteration.

[`DeckShifts.lean`](DeckShifts.lean) checks each progression of factors in \(w_d\). For \(\ell\equiv 1\pmod {12}\), the nonzero entries from \(a\) to \(b\) are exactly those with \(a+e=b\). For \(\ell\equiv-1\pmod {12}\), they are exactly those with \(b+e=a\). The essential point is that wrapping an exponent the wrong way introduces a factor divisible by \(\ell\). There are arbitrarily large primes in both classes.

Order the reduced exponents by an injective additive encoding. If \(a\) is the first nonzero coordinate of a vector in \(W\) and \(b=a+e\) were missing as such a pivot, the dual space would have a vector with last nonzero coordinate \(b\). The pairing above would have exactly one nonzero term for sufficiently large primes in the first class. This is impossible. The second class gives the reverse implication. The graph of these shifts is connected. Every lower vertex has a common upper neighbour with \((1,1,1,1,1)\), and every upper vertex has a lower neighbour, as checked in [`DeckGraph.lean`](DeckGraph.lean). Therefore every coordinate is a pivot and \(W=\mathbb Q^{48}\).

Lifting a basis gives a relation matrix with invertible specialization, hence invertible over the generic field. All frame symbols are exact. Reduction then gives exactness for every numerator of bidegree \((12j,2)\) at index \(j\).

## Specialization and pullback

[`DeckPencil.lean`](DeckPencil.lean) clears the generic identity and restricts it to a line joining the desired coefficients to a point where the cleared denominator is a nonzero polynomial. The latter point exists over any characteristic-zero coefficient field. The denominator can vanish at the target. The pole-removal theorem `TwistedDeRham.Specialization.specialize` from [`Specialization.lean`](../../formal/lean/HodgeComputer/Constructions/TwistedDeRham/Specialization.lean) specializes exactness provided the equation is nonzero there. At \(j=1\), dividing by the specialized equation gives the promised ordinary divergence.

The pullback can be checked directly. Let \(E_i\) be the following five fields, in the order \(X,Y,Z,U,V\).

\[
\begin{aligned}
 E_0&=q^5\partial_x,& E_1&=q^5\partial_y,& E_2&=q^5\partial_a,\\
 E_3&=\tfrac{q^3}{3}(-x\partial_x-y\partial_y-a\partial_a+q\partial_q-r\partial_r),\\
 E_4&=\tfrac{q^6}{3p^3}(p\partial_p+2r\partial_r).
\end{aligned}
\]

Each has zero divergence and kills \(h\). After dividing by \(q^6\) they are dual to the five spatial coordinates. Also \((p^2/q)\partial_r\) takes \(h\) to one, proving transcendence over the constants. Coordinate independence gives an embedding of the whole rational function field, so no denominator in \(w_i\) is lost. Denoting pullback by a bar, [`DeckChart.lean`](DeckChart.lean) and [`DeckBridge.lean`](DeckBridge.lean) give

\[
 \operatorname{div}\Big(\sum_i\overline{w_i}E_i\Big)
 =q^6\,\frac{q^6A}{(q^6F)^2}=\frac{A}{F^2}.
\]

## From arbitrary poles to the certificate

The new shared [`PoleReduction.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean) works for any prime sextic with a sextic numerator. Here [`DeckSextic.lean`](DeckSextic.lean) proves primality by viewing \(F\) as monic in \(x\) and specializing \(y=T+1,\ p=i,\ a=q=r=0\). The result \(x^6+(T+1)^6-1\) is Eisenstein at \(T\). The same file checks both degrees.

Work in the local ring at \((F)\). Euler's identity and the degree of the partials give a regular field \(u\) with \(u(F)=1\). Suppose \(W\) is the rational field with \(\operatorname{div}W=A/F^2\), and \(v=F^{m+2}W\) is regular for some \(m\ge0\). Then \(v(F)=F(\operatorname{div}v-F^m A)/(m+2)\). Add to \(W_i\) the correction

\[
 \frac{1}{m+1}\sum_j\partial_j
 \left(\frac{v_i u_j-u_i v_j}{F^{m+1}}\right).
\]

Its divergence vanishes by skew symmetry. Contraction with \(dF\) in the numerator gives \(v_i-u_i v(F)\), so the highest pole cancels. Iterate until \(FW\) is regular. Put \(e=\operatorname{div}(FW)\) and \(b=F(eu-W)\). The product rule gives

\[
 b(F)=A,\qquad \operatorname{div}b=F\operatorname{div}(eu).
\]

Both \(b\) and \(\operatorname{div}(eu)\) are regular at \((F)\). Clear them by a common polynomial away from \(F\) and apply the shared homogeneous normalization in [`Legal.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean). This gives a nonzero homogeneous denominator \(D\) relatively prime to \(F\), six homogeneous numerators \(N_i\) of degree \(\deg D+1\) and a polynomial \(Q\) with

\[
 N(F)=AD,\qquad D\operatorname{div}N-N(D)=FQ.
\]

Consequently \(AD^2-DN(F)+F(D\operatorname{div}N-N(D))=F^2Q\), exactly the required identity. [`Solution.lean`](Solution.lean) proves existence without choosing a denominator degree or exporting a witness.

## Credits

The instance and deck-sector analysis are due to `benediamond` and the project contributors. See [the motivation](why.md) and [the discussion of the K3 fibration](https://github.com/hodge-computer/sextics/discussions/339#discussioncomment-20583046). The pencil here fixes \(qr/p^2\) and works with a different generic fibre.

The method draws on [Chapter 3B](../../docs/03b-weighted-threefolds.md), the [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) construction from `fqlx`'s [`klein-conjugate-invariant`](../klein-conjugate-invariant/solution.md), and the propagation arguments of `fqlx` in [`cycle-q2`](../cycle-q2/solution.md) and `benediamond` in [`four-plus-two-residual`](../four-plus-two-residual/solution.md). The shared [`KoszulTrace`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md), [`TwistedDeRham`](../../formal/lean/HodgeComputer/Constructions/TwistedDeRham/README.md) and [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) libraries supply the separation, specialization and normalization results. The prime test adapts `fqlx`'s [`off-paired` proof](../off-paired/solution.md). The local pole argument draws on `kejace`'s [`quadric-contact-residual` proof](../quadric-contact-residual/solution.md). OpenAI Codex assisted with the mathematics, Lean implementation, checking and exposition.
