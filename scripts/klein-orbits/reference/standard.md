# Order-seven equivariant Pfaffians with a diagonal correction

Consider the protected Klein sextic, either at $`t=5`$ or over the geometric generic point in characteristic zero. This note treats a distinct-row alternating matrix of quadrics for the order-seven action alone, with $`q=\sum q_i X_iY_i`$ and $`F_t=\operatorname{Pf}(M)+qR`$. The chosen nonzero $`q`$ may have zero coefficients. The case of no correction is included by taking $`R=0`$.

**Result.** There is no such representation with exactly one nonzero mixed coefficient among the six off-diagonal entries in the upper-right three-by-three block. The result allows arbitrary mixing in both diagonal three-by-three blocks and arbitrary weight-zero entries of the upper-right block. No claim of nonexistence is made here when two or more are nonzero.

## General reduction

Fix variable and row weights $`(1,4,2,6,3,5)\bmod 7`$. Each entry has the sum of its row weights. A twist can be absorbed by adding a constant to all row weights, since 2 is invertible modulo seven. With distinct weights and invariant Pfaffian the six weights sum to zero, so the only missing weight is zero. Permutations of rows can be compensated for by a sign. All subscripts are cyclic modulo three with $`j=i+1,k=i+2`$. Denote positions $`(j,k),(3+j,3+k),(i,3+j),(i,3+k),(i,3+i)`$ by $`A_i,B_i,C_i,D_i,E_i`$ respectively. These are directed positions in the skew matrix.

The monomials $`X_k^5X_j,Y_j^5Y_i`$ each occur in exactly one signed matching and have coefficient one. This forces the following normalization with all $`u_i,v_i,a_i,c_i`$ nonzero.

$$
\begin{aligned}
 A_i&=u_i(X_jX_k+a_iY_j^2+b_iX_iY_k),\\
 B_i&=v_i(Y_jY_k+c_iX_j^2+d_iX_kY_i),\\
 C_i&=(X_k^2+e_iY_iY_k+f_iX_iY_j)/(u_iv_jc_j),\\
 D_i&=(Y_j^2+g_iX_jX_k+h_iX_iY_k)/(u_iv_ka_i),\\
 E_i&=L_i/(u_i v_i),\quad L_i\in \operatorname{span}\{X_lY_l\}_{l=0}^2 .
\end{aligned}
$$

Write $`z=1/\prod u_i v_i`$, $`Z=z/\prod c_i`$, $`W=z/\prod a_i`$. Monomials without any matched pair $`X_lY_l`$ cannot receive correction terms. The resulting 20 equations are the six already normalized, two pure equations

$$
5+\sum_i c_k g_i/a_i-Z-W\prod_i g_i=0,\qquad
 5+\sum_i a_i e_i/c_j-W-Z\prod_i e_i=0,
$$

and twelve others, displayed after using the first row to simplify the second.

$$
\begin{aligned}
 a_j+b_i c_k h_i/a_i&=t, & c_k+a_i d_j f_i/c_j&=t,\\
 Z f_i e_k&=t b_i/a_i+c_k h_i, & W h_i g_k&=t d_k/c_k+a_j f_j .
\end{aligned}
$$

Thus when $`f_i=h_i=0`$ for all $`i`$, every $`b_i,d_i`$ vanishes too. In this subcase setting $`L_i=0`$ preserves the sign-even part of the Pfaffian since the terms removed contain one or three such odd entries. Taking the sign-even part of the target equation then gives a sign-equivariant system. For general mixed entries these formulas are exact necessary conditions, with no cancellation of a possibly zero mixed coefficient.

## Exactly one mixed coefficient

A simultaneous rotation of the triples and block exchange preserve the target. The latter exchanges the two types $`C_i,D_j`$ up to sign. It suffices to take $`f_0=s\ne0`$, and every other $`f_i,h_i=0`$. Put $`A=1+s^2`$. The displayed equations force

$$
a=(t,t,t),\quad c=(t,t,tA),\quad b=(Ze_2s,0,0),\quad d=(0,-st,0),\quad W=AZ.
$$

In particular $`A\ne0`$. The two pure equations reduce to

$$
Ag_0+g_1+g_2+5-Z-ZA g_0g_1g_2=0,\qquad
 e_0+e_1/A+e_2+5-AZ-Z e_0e_1e_2=0.\tag{1}
$$

Let $`y_i`$ be the vectors represented by $`X_iY_i`$ in their three-dimensional span modulo $`q`$. Set $`U_i=[L_i]/s`$ in this two-dimensional space. Each invariant quartic monomial with no matched pair gives one linear equation in this space by comparing its three multiples by matched pairs. Indeed each resulting sextic has exactly one matched pair, so the correction contributes a scalar multiple of $`q`$. Indexing the variables by $`0,1,2,3,4,5`$, the pure quartics $`0001,0222,1112,3334,3555,4445`$, in order, give

$$
\begin{aligned}
 A U_2+Z g_2 U_0&=(g_2+Z)y_1/t-e_2g_0ZA y_2/t,\\
 U_1+AZg_1 U_2&=-e_2 Z y_2/t,\\
 U_0+AZg_0 U_1&=0,\\
 U_2+Ze_1 U_0&=y_0,\\
 U_1+AZe_0 U_2&=-e_0 e_2 Z y_0/t^2,\\
 U_0+AZe_2 U_1&=\left(e_0+e_1e_2 Z/t-e_2 Z/t^2-1/t\right)y_0 .
\end{aligned}\tag{2}
$$

Put $`r=4t-1/t`$. For mixed quartics $`1223,1335,2344`$, all $`U`$ terms vanish. The three rows of the following matrix must therefore be multiples of $`(q_0,q_1,q_2)`$.

$$
H=\begin{pmatrix}
 -ZA g_0 g_1+t g_2+4t+1&-Z e_1+g_0/t+2t&e_0-r\\
 g_2-r&-Z e_0 e_1+t e_2+4t+1&e_0/t-ZA g_0+2t\\
 e_1/(tA)-ZA g_1+2t&g_0-r&t e_0-Z e_1e_2+4t+1
 \end{pmatrix}.\tag{3}
$$

One more quartic, $`0115`$, contributes a linear combination of $`y_0,y_2,U_0`$ plus $`(e_2-r)y_1`$.

### The chart with $`q_1=0`$

Column 1 of (3), counting from zero, vanishes. Therefore $`g_0=r, Ze_1=H_*=r/t+2t`$, and $`e_0 H_*=t e_2+4t+1`$. If $`e_2\ne g_0`$, rows 3 and 6 of (2) force $`U_1`$ and then $`U_0`$ into the span of $`y_0`$. As $`y_1`$ is independent of the span of $`y_0,y_2`$, quartic $`0115`$ gives $`e_2=r=g_0`$, a contradiction. Thus $`e_2=g_0=r`$ in all cases. Put $`w=(tr+4t+1)/H_*`$, so $`e_0=w`$. Comparing rows 3 and 6 of (2) gives

$$
(w+H_*r/t-r/t^2-1/t)y_0=0.
$$

The multiplier is nonzero at five and hence generically. Thus $`q`$ is proportional to $`X_0Y_0`$ and column 2 of (3) vanishes as well, forcing $`w=r`$. This is false at five and generically.

### The chart with $`q_1\ne0, e_2\ne0`$

Now $`y_0,y_2`$ are independent. Row 2 of (2) forces $`U_2`$ outside the line through $`y_0`$, since rows 4 and 5 otherwise put all three $`U`$ in this line. Rows 3 and 4 also put $`U_1`$ outside that line. Hence rows 3 and 6 imply

$$
g_0=e_2,\quad e_0+e_1e_2 Z/t-e_2 Z/t^2-1/t=0 .
$$

Substituting row 5 into rows 3 and 4 gives

$$
(1+A^2 g_0 e_0 e_1 Z^3)U_2+
 (A g_0 e_0 e_1 e_2 Z^3/t^2-1)y_0=0.
$$

Both coefficients vanish. Consequently $`g_0=e_2=-t^2 A`$. Put $`S=AZ, B=e_0`$, both nonzero. Then $`e_1=1/(t^2 S^3 B)`$. The scalar equation above and the second pure equation in (1) give

$$
P=tS^2 B(B+S)-S^2B-1=0,\qquad
 Q=A(B-t^2 A+5-S)t^2 S^3B+At^2SB+1=0 .
$$

### The chart with $`q_1\ne0, e_2=0`$

Here $`q_2\ne0`$, since otherwise the last column of (3) gives $`e_0=r`$ and $`tr+4t+1=0`$. The latter is impossible. In (2), $`U_2\ne0`$ by rows 2, 3 and 4. Comparing rows 2 and 5 gives $`e_0=g_1`$. Rows 6 and 4 imply $`U_0=(e_0-1/t)y_0`$ and $`U_2`$ lies in this line. Row 1 and independence of $`y_0,y_1`$ then force $`g_2=-Z`$ and $`A U_2=Z^2 U_0`$. By rows 2 and 3, $`A g_0 e_0 Z^3=1`$. Use $`S=Z, B=e_0`$, both nonzero, so $`g_0=1/(A B S^3)`$. By (1), $`e_1=A(AS-B-5)`$. The first pure equation and row 4 of (2) now give

$$
P=1+B S^3(B+5-2S)+BS^2=0,\qquad
 Q=(S^2+A^2(AS-B-5)S)(tB-1)-tA=0 .
$$

## Elimination and replay

In each of the latter two charts, take each of the three two-row minors of the final two columns of (3). First clear their entries by the common factor $`At^2S^2B`$ or $`tABS^3`$, respectively. For each minor $`M`$ compute $`\operatorname{Res}_A(Q,M)`$, then take its resultant with $`P`$ in $`B`$. Monomial factors in $`A,B,S,t`$ are units throughout and are stripped at every stage. The three polynomials of $`S,t`$ have gcd 1, and their specializations at $`t=5`$ have gcd 1 in $`S`$ as well. The former excludes a common root in the algebraic closure of $`\mathbb Q(t)`$ by Gauss's lemma. The latter excludes a complex root at five. No assumption of constant degree under specialization is needed for necessity of the resultant identities.

Run `python3 standard.py` with Python 3.11, python-flint 0.9.0, assertions enabled, and the checked-in [instance record](../../../data/klein-conjugate-invariant/instance.rec). The script checks the signed expansion and scalar cancellations, the leading normalization, the compulsory equations, the rows used in (1)–(3), the exceptional constants, and the two exact elimination checks. The hand deductions from these equations are external to Lean. This is a partial exclusion in one presentation type, not a certificate.
