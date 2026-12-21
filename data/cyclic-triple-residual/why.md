The [cyclic triple-cover density target](../cyclic-triple-fano/why.md) uses \(Z=X_2^3\) to reach a weighted Fano quotient. Its explicit free line and nonsingular six-variable incidence provide polynomial primitives on that quotient. This companion retains the exact same sextic and changes only the source to \(A=X_0^3\cdot Y_0^3\). It asks what can be done outside the cubic density sector.

For \(X_2\mapsto\zeta_3X_2\), the residue volume has character \(\zeta_3\). The served numerator \(X_0X_2^2Y_0^3\) cancels that character; the present numerator is invariant, so its residue is not. In polynomial terms, cubic pullback supplies sources of the form

\[
X_2^2\cdot B(X_0,X_1,X_2^3,Y_0,Y_1,Y_2).
\]

Every monomial in such a source has \(X_2\)-exponent congruent to two modulo three. The proposed source has exponent zero. No change of polynomial \(B\) repairs this mismatch. Dividing by \(X_2^2\) instead would move the problem outside the proved polynomial-source integration theorem and introduce a nontrivial covering-field character as well as poles; neither is handled by that polynomial-source theorem.

This is a different test from finding another curve on the Fano quotient: its free-line geometry is already available. A solution might construct a primitive with the required nontrivial cyclic character, use branch geometry to transfer support between characters, or replace the quotient by a correspondence that reaches this residue class. The [weighted-Fano density theorem](../../docs/03-geometric-support.md) alone supplies no existence conclusion for it.

The [all-target cyclic-six theorem](../../docs/04-known-locus-and-frontier.md#a-cyclic-six-family-and-complementary-quotients) uses a different geometric input: an action fixing one whole parity block whose third power is the global involution. Its cover and exchange serve complementary characters. An order-three action on one coordinate does not supply those hypotheses, so the cube map here still leaves the stated character problem.

The [three-deck pencil](../../docs/03b-weighted-threefolds.md#3b15-a-degree-twelve-pencil-for-three-cubic-decks) reaches the complementary character when two more independent cubes are present. Even its weaker product-kernel hypothesis fails here in either block orientation. It would give an order-three rotation on one block alone with eigenvalues \(1,\omega,\omega^{-1}\), where \(\omega=\exp(2\pi\cdot i/3)\). In eigen-coordinates \((a,b,c)\) the invariant quadrics span \(\langle a^2,b\cdot c\rangle\), with no common factor. Here the spaces of quadrics obtained as coefficients of quartics in the opposite block are
\[
 \langle Y_0\cdot Y_1,Y_1\cdot Y_2\rangle,
 \qquad \langle X_0^2,X_0\cdot X_1\rangle .
\]
Both have dimension two and a common linear factor, a property preserved by block coordinate changes.

Exact curation checks find no coordinate reflection, no linear direct-sum decomposition, no subset Euler construction, and no serving junior element among the eighteen projective diagonal symmetries \(G_{18}\cong C_6\times C_3\). Under \(G_{18}\), the target residue lies in a complex eigenspace of Hodge numbers \((0,41,119,26,0)\) (rational conjugate pair \((0,67,238,67,0)\)) and is fixed by an order-six subgroup whose nontrivial fixed strata all have age at least one.

On this fixed fourfold a divisor supporting the target must already carry **all \(67\) top directions of the pair**. To see this, use [§3.7](../../docs/03-geometric-support.md#37-divided-frobenius-and-support-on-a-fixed-fourfold) with \(f=7F\). For an odd sextic monomial of exponent \(m\), put \(e=m+\mathbf1\), indexed from zero in the order \(X_0,X_1,X_2,Y_0,Y_1,Y_2\). The two residue characters are distinguished by
\[
 (e_2,e_1+e_3+e_4+2e_5)\equiv(1,2),\ (2,1)\pmod3 .
\]
In the first space \(45\) monomials lose four Jacobian pivots and in the second \(28\) lose two. Eliminate the fifth powers using the partials times opposite-block coordinates, with pivot \(42\), and order the rest by increasing exponent tuple. At \(31\) the first \(41\) columns starting with \(A\) and iterating \(C_{31}\) have determinant \(7\) in the first space. At \(11\) the odd iterates \(C_{11}A,\ldots,C_{11}^{51}A\) have determinant \(1\) in the second. Both reductions are smooth by reducing the partials on the six charts with last nonzero coordinate one. The deck group preserves the target line, so these are complementary bounds on the same supported subspace. The calculation leaves the construction of that support open.
