# Three singular conics on the permutation quotient

The two permutation groups reduce the sextic equation to a conic over a three-dimensional base. The two discriminants supply a second conic through the generic point of the first. We construct a field by summing over the three singular members of their pencil.

## The quotient

Put \(a=\sum_i X_i\), \(b=\sum_i Y_i\), and let \(Q,W\) be the second elementary symmetric functions in the two triples. Write
\[
 S=a^2,\quad T=b^2,\quad X=S-2Q,\quad Y=T-2W,\qquad
 x=X+\frac{X_0X_1X_2}{a},\quad y=Y+\frac{Y_0Y_1Y_2}{b}.
\]
Here \(X,Y\) without subscripts denote linear forms on the quotient base. Newton's identities give
\[
 \begin{aligned}
 F&=3\cdot(Sx^2+Ty^2+H),\qquad abA=ST\cdot(x-X)(y-Y),\\
 3H&=h(S,Q)+h(T,W)+\tfrac57 QW\cdot(Q+2W),\\
 h(s,q)&=-2s^3+6s^2q-3sq^2-2q^3 .
 \end{aligned}
\]
The two discriminants complete squares in the same variables. If \(\Delta_X,\Delta_Y\) are the Vandermondes, put
\[
 \chi=5S-9Q,\quad\psi=5T-9W,\qquad R=5\chi/27,\quad N=5\psi/27.
\]
Then
\[
 D_X=-\Delta_X^2/27=S\cdot(x-R)^2-4(S-3Q)^3/729,\qquad
 D_Y=-\Delta_Y^2/27=T\cdot(y-N)^2-4(T-3W)^3/729 .
\]

## The field

Work on \(W=1\). The [permutation quotient](../../docs/03b-weighted-threefolds.md#two-permutation-blocks) gives weight \(ST\cdot D_XD_Y\) up to a constant. Thus the equation, weight and numerator have exactly the form of the [three-conic formula](../../docs/03b-weighted-threefolds.md#the-three-singular-conics-of-a-pencil). We spell out how to evaluate it here.

Freeze \(k=-D_X/D_Y\) at the marked point. The second conic is \(D_X+kD_Y=0\). Adding \(t\) times its equation to \(Sx^2+Ty^2+H=0\) gives the pencil. Set \(U=1+t,\ V=1+kt\) and
\[
 \begin{aligned}
 e&=(A_c U+B_c V+C)UV+D V+E U,\\
 A_c&=-4(S-3Q)^3,\qquad B_c=-4(T-3W)^3,\\
 D&=-25S\chi^2,\qquad E=-25T\psi^2,\qquad C=729H-A_c-B_c-D-E .
 \end{aligned}
\]
The three roots of \(g=e/729\) in \(t\) select the singular conics. At each root keep \(U,V\) fixed and view \(g\) as a cubic in \(S,Q,T\). Apply the [directional resultant](../../docs/02-explicit-constructions.md#a-directional-resultant) to this cubic with source
\[
 m=(UX-tR)\cdot(VY-ktN).
\]
This gives a base field \(z_m\) with \(d_Zg(z_m)=m\) and zero divergence at fixed parameters. Let \(L\) be the lift in the three-conic formula, and write
\[
 \delta=Sx\cdot\partial_y-Ty\cdot\partial_x,\quad
 \mathcal E=x\cdot\partial_x+y\cdot\partial_y,\quad P_0=Sx^2+Ty^2.
\]
The field for \(F\) is
\[
 6p=T\cdot(y-Y)\cdot\partial_x-SX\cdot\partial_y+
 \frac{STXY}{P_0}\cdot\mathcal E+\frac{\delta}{1-k}
 +\frac12\sum_{g=0}\frac{L(z_m)}{t\cdot g_t}.
\]
The factor of three in \(F\) accounts for the normalization. In particular, \(p(F)=abA\), \(p(k)=0\), and the weighted divergence vanishes on the hypersurface.

## Nonvanishing and descent

At \((S,Q,T,x,y)=(1,0,1,-1,0)\) the slope is \(-25/4\). The cubic has nonzero leading coefficient and discriminant, and its roots avoid \(tUV=0\). [`PencilRoots.lean`](PencilRoots.lean) transfers these tests from this point to the generic conic.

There is also a simultaneous test for the three directional fields. In the cubic algebra take the two tangent directions \((-g_T,0,g_S)\) and \((-g_Q,g_S,0)\). Restrict the quadratic and cubic Taylor terms to their span. If the pivot \(g_S\) vanishes then the directions are dependent and the binary resultant vanishes. It therefore suffices to show that the norm of the resultant is nonzero. [`FrameCircuit.lean`](FrameCircuit.lean) clears the scalar denominators and evaluates a multiple of this norm by quadratic pseudo-division. [`FrameNorm.lean`](FrameNorm.lean) identifies the determinant and [`PencilFrame.lean`](PencilFrame.lean) relates the two directions to the normalized tangent frame. The test is nonzero at the same point.

[`CubicDiv.lean`](CubicDiv.lean) and [`CubicSurface.lean`](CubicSurface.lean) compute the divergence at fixed \(U,V\). To account for motion of the roots, [`ThreeConics.lean`](ThreeConics.lean) proves an interpolation identity over a commutative ring and [`ConicVariation.lean`](ConicVariation.lean) applies it over the dual numbers at fixed slope. The resulting divergence cancels that of the elementary correction in [`Pencil.lean`](Pencil.lean).

The sum is symmetric in the roots. [`PencilLift.lean`](PencilLift.lean) descends the three base components by normalized trace and recovers the last free component from the slope equation. This proves the weighted residue equation [`Pencil.primitive_eq` in `Solution.lean`](Solution.lean).

## Return to the ordered coordinates

Restore \(W\) by homogeneity, with zero velocity in that coordinate. The Jacobian of the quotient map is a constant times \(\Delta_X\Delta_Y\), so the square root of the weight is a constant times \(ab\) times this Jacobian. The Piola pullback thus divides the normal component by \(ab\) after constant rescaling. In [`SymmetricPiola.lean`](SymmetricPiola.lean) we choose polynomial fractions for the free components and solve the normal equation for the remaining one. The resulting rational field \(v\) satisfies
\[
 v(F)=A,\qquad \operatorname{div}v=0\pmod F.
\]
All divisions are legal at the generic point of the sextic. In particular the two Vandermondes and the normal derivative are nonzero there.

Clear the six fractions over a common denominator. The [finite homogeneous extraction](../../docs/02-explicit-constructions.md#clearing-a-residue-primitive) gives a homogeneous denominator \(D_0\) nonzero modulo \(F\) and a tuple \(M\) of degree \(\deg D_0+1\) satisfying
\[
 dF(M)=A D_0,\qquad D_0\operatorname{div}M-dD_0(M)=F B
\]
for a polynomial \(B\). The first equation cancels the normal term in the cleared defect and the second makes the defect \(F^2 B\). Irreducibility of \(F\), proved in [`PhysicalField.lean`](PhysicalField.lean), gives coprimality with \(D_0\). This proves [`Submission.certificate` in `Solution.lean`](Solution.lean).

The quotient reduction and formalization are due to `benediamond` with AI assistance. The three-conic construction was developed with OpenAI Codex.
