# A degree-twelve pencil for three cubic decks

This is the [three-deck pencil of §11.13](../../docs/11-weighted-threefolds.md#1113-a-degree-twelve-pencil-for-three-cubic-decks) with a numerator fixed by the three rotations. On each fibre we need a rational divergence in **five** variables. We first produce one relation by moving a presentation of the equation as a sum of three products. Two classes of primes then propagate the relation to every required numerator. Specialization, pullback and pole reduction give `Submission.certificate` for [the prescribed sextic](instance.rec).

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

The weighted divergence theorem of §11.13 treats every pole index. The case used in [`DeckTarget.lean`](DeckTarget.lean) and [`DeckSeed.lean`](DeckSeed.lean) works for **every** nonzero \(H\) and every \(P\) of these bidegrees over a characteristic-zero field. It gives rational functions \(w_i\) in the five variables with

\[
 \sum_i\partial_i w_i=P/H^2.
\]

This includes singular members. For the required \(H\), nonvanishing follows by setting \(X=1\) and the other four spatial variables to zero.

## One moving presentation

Write \(z=(X,Y,Z,U,V)\) and let \(f\) be the universal linear combination of the 33 monomials of bidegree \((12,0)\), over the rational function field \(K\) of their coefficients. We use the curve case of the [moving presentation criterion](../../docs/06-rational-propagation.md#the-moving-presentation-criterion), with five spatial columns and one vertical column. The presentations are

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

[`DeckDirections.lean`](DeckDirections.lean) supplies integer preimages of 24 times **each** of the 33 monomials under \(d\mathcal Q_B\). This is the computational counterpart of the factor-ideal calculation in §11.13. Taking the indicated homogeneous components and dividing by 24 gives 33 independent transverse directions. Adjoin \(\dot B\) and vary the presentation linearly in these 34 directions. The differential of the equation map in the transverse coordinates is the identity at the origin. Its 33 coefficients are therefore algebraically independent. The function field \(L\) of this slice is essentially of finite type over \(K\), with transcendence degree one.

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

At \((\alpha,s)=(1,0)\) the symbol \([B]_j=j!\cdot B/f^j\) represents the ordinary divergence problem for \(j!\cdot B/f^{j+1}\), since \(\partial_i(u/f)=(\partial_i u-u\cdot\partial_i f/f)/f\). Thus \([G]_2\) is exact. The degree-24 component after reduction is nonzero because \(G\) survives modulo the gradient.

Use the normalized Fermat point \(f_0=\sum_i z_i^{d_i+1}/(d_i+1)\). The words of [`DeckNormal.lean`](DeckNormal.lean) now specialize to monomials. The reduced frame in [`DeckFrame.lean`](DeckFrame.lean) has 24 vertices each at indices one and two, of character two modulo four. [`DeckReduction.lean`](DeckReduction.lean) and [`DeckRelations.lean`](DeckRelations.lean) lower gradient multiples and take a least-order nonzero derivative of the relation vector at \(f_0\). This gives a nonzero space of specialized relations even if the original vector vanished there.

Use the [connected translation criterion of §6.1](../../docs/06-rational-propagation.md#two-prime-p-curvature-simplicity) in base-five order. [`DeckPropagation.lean`](DeckPropagation.lean) applies the prime iterate in [`PrimeMoments.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PrimeMoments.lean) to the specialized coefficient recurrence. [`DeckShifts.lean`](DeckShifts.lean) combines the one-variable tests of periods six and four in [`FermatShifts.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/FermatShifts.lean). For large primes congruent to \(1,-1\) modulo twelve, the surviving terms give forward and reverse translations respectively. The argument in [`PivotTranslation.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PivotTranslation.lean) gives the same pivot status at both ends of every edge.

Every lower vertex has a common upper neighbour with \((1,1,1,1,1)\), and every upper vertex has a lower neighbour, as checked in [`DeckGraph.lean`](DeckGraph.lean). Hence all 48 positions are pivots. Lifting a basis gives a matrix of relations invertible at Fermat and therefore generically invertible. Reduction gives exactness for every numerator of bidegree \((12j,2)\) at index \(j\).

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

We use [pole reduction on the cone](../../docs/01-support-and-certificates.md#from-a-rational-divergence-to-a-certificate) at \(q=1\). [`DeckSextic.lean`](DeckSextic.lean) proves primality by viewing \(F\) as monic in \(x\) and specializing \(y=T+1,\ p=i,\ a=q=r=0\). The result \(x^6+(T+1)^6-1\) is Eisenstein at \(T\). The same file checks both degrees.

The shared [`PoleReduction.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean) removes higher poles by skew corrections without changing the divergence. Once \(F\cdot W\) is regular at \((F)\), choose a regular \(u\) with \(u(F)=1\) and set
\[
 e=\operatorname{div}(F\cdot W),\qquad b=F\cdot(e\cdot u-W).
\]
Then \(b(F)=A\) and \(\operatorname{div} b=F\cdot\operatorname{div}(e\cdot u)\). Clear the regular entries and use homogeneous normalization in [`Legal.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean).

This gives a nonzero homogeneous denominator \(D\) relatively prime to \(F\), six homogeneous numerators \(N_i\) of degree \(\deg D+1\) and a polynomial \(Q\) with

\[
 N(F)=AD,\qquad D\operatorname{div}N-N(D)=FQ.
\]

Consequently \(AD^2-DN(F)+F(D\operatorname{div}N-N(D))=F^2Q\), exactly the required identity. [`Solution.lean`](Solution.lean) proves existence without choosing a denominator degree or exporting a witness.

## Credits

The instance and deck-sector analysis are due to `benediamond` and the project contributors. See [the motivation](why.md) and [the discussion of the K3 fibration](https://github.com/hodge-computer/sextics/discussions/339#discussioncomment-20583046). The pencil here fixes \(qr/p^2\) and works with a different generic fibre.

The method draws on [Chapter 11](../../docs/11-weighted-threefolds.md), the [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) construction from `fqlx`'s [`klein-conjugate-invariant`](../klein-conjugate-invariant/solution.md), and the propagation arguments of `fqlx` in the original proof of `cycle-q2` and `benediamond` in [`four-plus-two-residual`](../four-plus-two-residual/solution.md). The shared [`KoszulTrace`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md), [`TwistedDeRham`](../../formal/lean/HodgeComputer/Constructions/TwistedDeRham/README.md) and [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) libraries supply the separation, specialization and normalization results. The prime test adapts `fqlx`'s [`off-paired` proof](../off-paired/solution.md). The local pole argument draws on `kejace`'s [`quadric-contact-residual` proof](../quadric-contact-residual/solution.md). OpenAI Codex assisted with the mathematics, Lean implementation, checking and exposition.
