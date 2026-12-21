# A complementary double-octic pencil with a moving numerator

For [the given sextic](instance.rec), put \(Q=X^tY\), \(k(X)=X_0^3X_1+X_1^3X_2+X_2^3X_0\) and \(K=k(X)-k(Y)\). The specified numerator is \(A=QK\). We prove the existence of a certificate for \(q=1\).

The key choices are to take the ratio of the two **sums** as the pencil parameter and to keep the two **differences** as coordinates. This makes the branch a degree-eight polynomial. There is one more issue. As we move normally to the sextic, \(K\) varies. Its derivative contributes a term to the divergence. A mixed identity involving the angular derivatives of \(F\) and \(K\) absorbs this term into the required odd octic.

## The chart and its density

Choose a complex root \(h\) of \(h^3+h^2-2h-1=0\). For a symmetric matrix let \([a,b,c,d,e,f]\) list its upper triangle row by row. For the coordinates of [§3B.13](../../docs/03b-weighted-threefolds.md#3b13-double-octic-threefolds-matrix-factorizations-and-deck-involution-descent) used here, take

\[
\begin{aligned}
 R&=[h^2+3h+4,\,2h^2-h-6,\,2-3h^2-2h,\\
   &\qquad 9-3h^2-2h,\,h^2+3h-3,\,2h^2-h+1],\\
 S&=[5h^2+h-8,\,3h^2+2h-2,\,3-h^2-3h,\\
   &\qquad 3-h^2+4h,\,6-2h^2+h,\,5-4h^2-5h],\\
 T&=[h^2-h-2,\,h-2,\,h^2-4,\,h^2+2h-1,\,-h^2-h-1,\,3-2h^2-h].
\end{aligned}
\]

Write \(a=X^tRX,\ b=Y^tRY,\ c=Y^tRX,\ U=X^tSX,\ V=Y^tSY,\ m=Y^tTX\). Define the quadratic coordinates by

\[
 x=-2(a+b),\quad y=U+V,\quad L=b-a,\quad W=U-V,\quad u=4c,\quad v=14Q-c .
\]

The relation \(ab=c^2\) gives \(x^2=u^2+4L^2\). Use coordinates \(Z=(s,\ell,p)=(F,y/x,L,W,u,v)\). Let \(M\) be the six-by-six Jacobian of \(Z\) in the original variables, and let \(J=\det M\). The angular derivation \(\omega=(TX,-TY)\cdot\nabla\) kills \(Q,x,y,L,W,u,v\). Put \(f_1=\omega F,\ k_1=\omega K,\ k_2=\omega^2K\).

The signed minors in [`KleinRadial.lean`](KleinRadial.lean) give the Jacobian of \((F,a,b,U,V,14Q)\) as \(-4\cdot14^3cmf_1\). Differentiate \(ab=c^2\) to obtain \(dc=(b\,da+a\,db)/(2c)\). The determinant of the remaining change is \(-8(a+b)/(2cx)=2/c\). Consequently

\[
 J=-8\cdot14^3 m f_1,\qquad \omega=f_1\partial_s,\qquad f_1\partial_s A=Qk_1 .
\]

Here \(\partial_s\) is the first inverse-Jacobian derivation. [`KleinChart.lean`](KleinChart.lean) proves the determinant and the derivation identity by inverting the matrix on the angular vector.

## Two octics on the pencil

Use \(D_2=2v^2-y^2+W^2\), \(C=256\cdot14^3\) and \(c_0=1024\cdot14^6/7\). The following formulas are in the original quadratic coordinates.

\[
\begin{aligned}
 P_3={}&8x^3-200x^2y+540xy^2+520y^3\\
 &-26xu^2+320xuv-1600xv^2+180yu^2-320yuv-640yv^2\\
 &+4W\big(L(60x+220y)-W(225x+90y)\big),\\
 \kappa={}&7(3W+5L),\qquad C_2=20Wu-(19W+5L)v,\\
 A_2={}&20yu+(5x-2y)v,\\
 B_3={}&20W(xy+8uv)+(20L+68W)y^2-320(L+W)v^2-4\kappa W^2,\\
 E_6={}&7\big(4 B_3^2+128D_2(4\kappa v C_2-A_2^2)\big).
\end{aligned}
\]

The common angular calculation in [`KleinAngular.lean`](KleinAngular.lean) gives

\[
 D_2=14m^2,\qquad (CF-P_3)^2+E_6=c_0 f_1^2.
\]

The [mixed term of §3B.13](../../docs/03b-weighted-threefolds.md#proof-of-the-dihedral-sector-theorem) predicts the quintic. The characteristic polynomial of \(T\) is \(t\cdot(t^2-28)\). On the two nonzero angular pieces of \(F,K\) the eigenvalues of \(\omega\) thus have square \(4^2\cdot28=448\). Direct differentiation gives \(\omega^3 K=448\cdot\omega K\), and differentiating the squared identity above gives \(F_0=F-\omega^2 F/448=P_3/C\). Since \(Q\) is constant in this direction, the mixed term after removing \(Q\) is
\[
 F_0\cdot K+\frac{f_1\cdot k_1-F\cdot k_2}{448}.
\]
Multiplication by \(112\cdot7\cdot C\) clears the scale. The identity in [`KleinCross.lean`](KleinCross.lean) concerns the expression

\[
 B_5=112\left(7P_3K+4\cdot14^3(f_1 k_1-F k_2)\right).
\]

It is a quintic in the quadratic coordinates which uses \(x,y\) only through the two products \(i=xy,\ j=y^2\). More precisely, it equals

\[
 i\big(I_3+j(100W-1880L)\big)+j\big(J_3+j(1018W-1490L)\big)+Z_5 ,
\]

where

\[
\begin{aligned}
 I_3={}&304L^3+88L^2W+1920LW^2-740W^3\\
 &+v^2(5120L-1440W)+uv(960W-800L)+u^2(64L+3W),\\
 J_3={}&1320L^3-7080L^2W+1980LW^2-596W^3\\
 &+v^2(2480L-1968W)+uv(960L+1200W)-u^2(210L+840W),\\
 Z_5={}&360L^3W^2+5400L^2W^3-64L^5-672L^4W-490LW^4-294W^5\\
 &+v^2(3200L^3+9600L^2W-2800LW^2-1232W^3)-v^4(3360L+224W)\\
 &-uv(640L^3+1920L^2W+2240v^2W+560W^3)\\
 &+u^2(20L^3-60L^2W+90LW^2+1350W^3)\\
 &+u^2(L+3W)(800v^2-160uv+9u^2).
\end{aligned}
\]

These are polynomial identities modulo the cubic for \(h\). One can check them by expanding and reducing the powers of \(h\) to \(1,h,h^2\). The proof in [`KleinCheck.lean`](KleinCheck.lean) uses [`PolynomialEncoding`](../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/README.md) after dehomogenizing at \(Y_2=1\). For the mixed identity the original degree is ten. Eleven grid values in one variable and a bounded integer encoding in the other four give an exact check.

Put \(r=u^2+4L^2\). In the following expressions replace \(y\) by \(\ell x\) and \(x^2\) by \(r\).

\[
 H=\frac{D_2}{32}(P_3^2+E_6),\qquad
 G=\frac{D_2}{2}(u+4v)B_5.
\]

Every occurrence of \(x\) cancels in pairs. In particular, \(P_3\) is \(x\) times a quadratic and \((i,j)=(\ell r,\ell^2r)\). Hence \(H,G\) are octics in \(p=(L,W,u,v)\) over \(\mathbb C(\ell)\). Under \((u,v)\mapsto(-u,-v)\), \(H\) is even and \(G\) is odd. [`KleinBranch.lean`](KleinBranch.lean) proves the two gradings and the evaluation formulas.

## Why the first derivative matters

Let \(a_s=\partial_s A\). The comparison in [`KleinMatch.lean`](KleinMatch.lean) uses the remainders

\[
 R_J=\frac{D_2}{32}(C^2s-2CP_3),\qquad
 R_A=\frac{D_2Q}{32}(C^2K-2c_0 k_2)+2R_Ja_s.
\]

They give both identities needed to first order,

\[
 J^2=H+sR_J,\qquad A R_J+2(G-Ha_s)=sR_A.
\]

The first follows by squaring the determinant. For the second, replace \(H\) by \(D_2 c_0 f_1^2/32-sR_J\), use \(f_1a_s=Qk_1\) and \(u+4v=56Q\), and substitute the mixed identity for \(B_5\). The terms in \(P_3K\) and \(f_1 k_1\) cancel. The term \(-F\cdot k_2\) completes the angular cancellation before restriction and contributes to \(R_A\) after division by \(F\).

[`KleinInput.lean`](KleinInput.lean) checks both homogeneous degrees, the exact target polynomials, and primality of \(F\). On the plane \(X_0=1,\ Y=0\), the restriction is \(z^5-5t^2z^2+t^5z+t\) in \(z=X_1,\ t=X_2\). It is Eisenstein at \(t\), and the line \(z=t\) retains degree six. Thus a nonconstant factor cannot specialize to a unit.

At \(z_*=(0,0,1,0,0,2)\), \(F=0\) and \(\partial_{X_1}F=1\). The values in [`KleinOpen.lean`](KleinOpen.lean) are

\[
\begin{aligned}
 x&=-10(2h^2-h+1),& c&=2(2h^2-h+1),\\
 m&=2(3-2h^2-h),& f_1&=63(h^2+h+1).
\end{aligned}
\]

Each value is nonzero by a Bézout identity with the cubic for \(h\). Thus \(x,c,J\) are units in the local ring at the prime \((F)\). All coordinates and entries of \(M^{-1}\) are regular there. Ordinary derivations preserve this local ring, so \(a_s,R_J,R_A\) are regular too. Reducing \(J^2=H+sR_J\) modulo \(F\) shows that \(H\) is nonzero.

## The field and the polynomial certificate

The shared [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) theorem `DoubleOctic.Octic.first` gives a rational field \(w\) in the four variables over \(\mathbb C(\ell)\) satisfying

\[
 2H\operatorname{div}_p w-w(H)=-2G.
\]

Only the two gradings and the nonvanishing of \(H\) are needed. The theorem applies even to a reducible branch. The field embedding `DoubleOctic.Tower.embed` is regular at \((F)\) and respects differentiation in \(p\), with its image killed by \(\partial_s\).

In the new coordinates use \(V_*=(A,0,w)\). Since \(H\) is independent of \(s\),

\[
 2H\operatorname{div}_Z V_*-V_*(H)=-2(G-Ha_s).
\]

The moving-numerator lift of [§3B.13](../../docs/03b-weighted-threefolds.md#dihedral-quotients-deck-involution-descent-and-squared-jacobian-pullback) is implemented by `DoubleOctic.MovingLift.of_chart` in [`MovingLift.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/MovingLift.lean). [`KleinCriterion.lean`](KleinCriterion.lean) supplies the branch, the field embedding and the two regular remainders.

The six entries of the field \(b=M^{-1}V_*\) are regular at \((F)\) and \(b(F)=A\). The change-of-variables formula for divergence yields

\[
\begin{aligned}
 2J^2\operatorname{div} b
 &=2J^2\operatorname{div}_Z V_*-V_*(J^2)\\
 &=s\big(2R_J\operatorname{div}_Z V_*-V_*(R_J)-R_A\big).
\end{aligned}
\]

Thus \(\operatorname{div} b=F\eta\) with \(\eta\) regular at the same prime. Clear the seven entries \(b_i,\eta\) by a common denominator \(d\) avoiding \(F\). The six polynomials \(n_i=db_i\) satisfy \(n(F)=Ad\) and \(d\operatorname{div} n-n(d)=F d(d\eta)\). These are the normalized data for [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md), using the nonvanishing partial at \(z_*\).

The homogenization theorem `ResidueCalculus.hasCertificate_of_normalized` supplies a nonzero homogeneous denominator \(D\) coprime to \(F\), six homogeneous numerators \(N_i\) of degree \(\deg D+1\), and the quotient \(Q_*\) from \(D\operatorname{div}N-N(D)=FQ_*\), with \(N(F)=AD\). Combining gives precisely

\[
 AD^2-DN(F)+F\big(D\operatorname{div}N-N(D)\big)=F^2 Q_* .
\]

[`Solution.lean`](Solution.lean) proves `Submission.certificate` with the generated \(F,q,A\). The proof is existential. It does not require expanding a denominator or specifying its degree in advance.

## Credits

The complementary pencil and normal derivative are described by `benediamond` in [the exchange-fixed discussion](https://github.com/hodge-computer/sextics/discussions/342#discussioncomment-20582678) and [§3B.13](../../docs/03b-weighted-threefolds.md#3b13-double-octic-threefolds-matrix-factorizations-and-deck-involution-descent). The dihedral coordinates, common angular checks, signed minors, and plane argument come from the [`klein-conjugate-invariant` solution](../klein-conjugate-invariant/solution.md) by `fqlx`. The shared octic argument builds on [`cycle-q2`](../cycle-q2/solution.md) by `fqlx` and [`four-plus-two-residual`](../four-plus-two-residual/solution.md) by `benediamond`. The present proof adapts those Lean calculations to the sum ratio and adds the mixed polynomial, normal derivative and moving-numerator lift. Prepared with OpenAI Codex assistance.
