# A strict rational certificate by division along a line

The [three-page supplement](../../dihedral/rational.tex) gives the paper argument. Its first two sections adapt the homogeneous strictification theorem of [Chapter 5](../../../../../docs/05-computation.md). The last section descends the coefficients to the rationals and imposes the block sign.

The protected [existence proof](../KleinCertificate.lean) already suffices for the solve contract. The theorem [`KleinRational.strict_rational`](KleinRational.lean) strengthens that result. It gives a rational homogeneous denominator $E$ and six rational homogeneous numerators $R_i$ with

$$
\operatorname{Verify}(F,Q^3,6,1,E,R,0),\qquad
R(F)=Q^3 E,\qquad E\operatorname{div}R=R(E).
$$

The two equations hold over $\mathbb Q$. The verification statement uses the images of the same polynomials over $\mathbb C$ and the protected input. Thus the residual polynomial can be taken to be zero. The denominator is constant in the direction $(1,1,0,0,0,0)$. The proof uses the original assertion existentially and works without an expanded polynomial tuple or a degree bound.

## Why a line suffices

Let $\delta=\partial_0+\partial_1$. Define the degree of a nonzero polynomial in this direction to be the largest $n$ for which $\delta^n p\ne0$. It exists since differentiation lowers total degree. By the product rule,

$$
\delta^{m+n}(pq)=\binom{m+n}{m}\delta^m p\,\delta^n q
$$

when $p,q$ have directional degree at most $m,n$. Thus degrees of nonzero products add. For a homogeneous sextic $F$, Euler's identity gives $\delta^6 F=6!\,F(1,1,0,0,0,0)$. The point value here is one, so the directional degree of $F$ is six. See [KleinOrder](KleinOrder.lean) and [KleinAxis](KleinAxis.lean).

### Changing the denominator

Starting with a legal homogeneous denominator $D$, choose a nonzero element $g$ of least directional degree in $(F,D)$. Suppose that degree is positive. Pseudo-division of $F$ and $D$ by $g$ gives remainders of smaller degree still in the ideal, hence zero. In detail, for a dividend $x$ of degree $m$ and divisor $g$ of degree $n\le m$, put $y=gX_0^{m-n}$. The new dividend

$$
(\delta^m y)x-(\delta^m x)y
$$

has smaller degree. The multipliers of the original dividend are nonzero and killed by $\delta$. Consequently $g$ divides $aF$ and $bD$ for some nonzero $a,b$ killed by $\delta$. Relative primality implies $g\mid ab$, contradicting positive degree. Thus $g=uF+vD$ has directional degree zero. This argument is [KleinDivision.eliminate](KleinDivision.lean).

Apply the same division to each $vN_i$ modulo $F$, combining the six multipliers. We get a nonzero denominator $E$ killed by $\delta$ and six polynomials $R_i$ with $\delta^6 R_i=0$ and

$$
D R_i\equiv E N_i\pmod F.
$$

Take any nonzero homogeneous part of $E$, say of degree $j$, and the parts of degree $j+1$ of the $R_i$. The congruences persist by homogeneity of $D,N_i,F$, and the directional degree bounds persist because $\delta$ lowers ordinary degree by one. See [KleinCut](KleinCut.lean).

### Killing the defect

Write $\Delta(E,R)=AE^2-ER(F)+F(E\operatorname{div}R-R(E))$. The identities

$$
\Delta(HE,HR)=H^2\Delta(E,R),\qquad
\Delta(E,R+FV)=\Delta(E,R)+F^2(E\operatorname{div}V-V(E))
$$

show that $F^2$ divides $\Delta(E,R)$ by comparison at the common denominator $DE$ and cancellation of $D^2$. Its directional degree is at most eleven. A nonzero multiple of $F^2$ has directional degree at least twelve. Therefore $\Delta(E,R)=0$ by [KleinDefect.vanish](KleinDefect.lean).

Finally put $H=E\operatorname{div}R-R(E)$, of degree $2j$. Replace the denominator by $6E^2$ and the numerators by $6ER_i-HX_i$. Vanishing of the defect and Euler's identity for $F$ give the normal equation. Euler's identity for $H$ and the fact that the radial field has divergence six give zero divergence for the rational field. This is [KleinRadialCorrection.corrected](KleinRadialCorrection.lean). The new denominator still has directional degree zero, so the prime sextic cannot divide it.

The theorem [`KleinStrict.strict_complex`](KleinStrict.lean) concludes this part of the argument over $\mathbb C$.

## Descending the coefficients to the rationals

The strict equations and the condition $\delta E=0$ are polynomial in the coefficients. Nonvanishing is the only open condition we need to preserve. The [change of coefficients lemmas](KleinCoeffMap.lean) work over commutative rings.

1. **Specialize to a number field.** Generate a $\mathbb Q$-algebra inside $\mathbb C$ by the coefficients of $E,R$ and the inverse of one nonzero coefficient of $E$. The equations hold in this subring by injectivity. Take a maximal ideal and pass to the residue field. The selected coefficient is a unit and remains nonzero. By Zariski's lemma the residue field $K$ is a finite extension of $\mathbb Q$. This is [KleinSpecializeCoefficients](KleinSpecializeCoefficients.lean).
2. **Find a rational denominator.** Algebraicity of $K[\mathbf X]$ over $\mathbb Q[\mathbf X]$ supplies a nonzero rational polynomial $p=Eq$. For example, take a nonzero constant term in a polynomial relation for $E$. Since $\delta E=0$, the last nonzero directional derivative of $p$ is still divisible by $E$ and is itself killed by $\delta$. Write this derivative as $Eq'$. For any nonzero degree-$s$ component $H$ of $q'$, the product $EH$ is a nonzero homogeneous component of that derivative. It is rational and killed by $\delta$. Replace $E,R$ by $EH,HR$. Both strict identities are preserved. See [KleinMultiple](KleinMultiple.lean).
3. **Project the six numerators.** With the denominator rational, both identities are linear over $\mathbb Q$ in the numerators. A $\mathbb Q$-linear map $K\to\mathbb Q$ sending one to one acts coefficientwise, commutes with partial differentiation and preserves multiplication by every rational polynomial. Applying it to the six numerators keeps the equations and homogeneity. This step reuses [KleinProjection](../KleinProjection.lean) in [KleinRationalProjection](KleinRationalProjection.lean).

Finally [KleinRational](KleinRational.lean) identifies the scalar extensions of the two rational input forms with `HodgeSubmission.F` and `HodgeSubmission.A`. The line degree proves relative primality over $\mathbb C$, which also gives relative primality over $\mathbb Q$ since a rational polynomial becoming a unit over $\mathbb C$ is a unit already. The final theorem packages both strict equations over $\mathbb Q$ together with the original verifier applied to the same data over $\mathbb C$.

## An even denominator

One can also impose the block sign $\tau(X,Y)=(X,-Y)$. Write $T$ for its diagonal matrix and set $S(R)=T(R\circ\tau)$. We have $F\circ\tau=F$ and $A\circ\tau=-A$. Since the chosen direction only involves the first block, $\tau$ preserves the condition $\delta D=0$.

Start with a strict rational pair $D,N$. Pass to the common denominator $B=(D\circ\tau)D$ and numerators $R=(D\circ\tau)N$. Then $B\circ\tau=B$. The chain rule gives $S(R)(F)=-AB$ and zero divergence for $S(R)/B$. Therefore the pair

$$
E=2B,\qquad M=R-S(R)
$$

satisfies the strict equations and $S(M)=-M$. Its first three numerators are odd in $Y$, and its last three are even. The degree of $E$ is twice the degree of $D$. No numerical bound is used.

[KleinSign](KleinSign.lean) proves the transformation rules and [KleinAverage](KleinAverage.lean) gives the averaging argument. [`KleinParity.even_denominator`](KleinParity.lean) checks the signs of the protected inputs and concludes the rational and complex statements for this pair.

## Replay

From the repository root with the [pinned project](../README.md#replay) prepared, run

```sh
python3 scripts/klein-orbits/paper/lean/replay_lean.py --strict
```

The solve exporter includes only the 85 modules proving the protected theorem. The supplement is downstream of that theorem and is checked separately by this option. Prepared with OpenAI Codex.
