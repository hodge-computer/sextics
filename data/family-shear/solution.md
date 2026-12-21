# Opposite weights on a product

Put
\[
T=X_0^5+2X_0^3\cdot Y_0^2+3X_0\cdot Y_0^4+X_2^5,\qquad
\Phi=(X_0,T,X_1^2,Y_0,Y_1,Y_2).
\]
Call the six target coordinates \(s,t,b,y_0,y_1,y_2\). Then \(F=G(\Phi)\), where
\[
G=s\cdot t+H,\qquad H=b^3+y_0^6+y_1^6+y_2^6.
\]
Use the field
\[
P=\frac{y_1}{6}\cdot(s,-t,2b,y_0,y_1,y_2).
\]
The first two weights cancel on \(s\cdot t\), so \(P(G)=P(H)=y_1\cdot H\). The weights sum to \(5\), and differentiating the multiplier contributes one more unit. Thus \(\operatorname{div}P=y_1\).

Now \(\det(d\Phi)=-10X_1\cdot X_2^4\). By [cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport), the polynomials
\[
N=\operatorname{adj}(d\Phi)\cdot P(\Phi),\qquad D=H(\Phi)=X_1^6+Y_0^6+Y_1^6+Y_2^6
\]
satisfy \(N(F)=N(D)=A\cdot D\) and \(\operatorname{div}N=A=-10X_1\cdot X_2^4\cdot Y_1\). The sextic \(D\) is coprime to \(F\) since \(F\) is monic in \(X_0\) and \(D\) is independent of \(X_0\). The degree-seven components in [`witness.json`](witness.json) give the zero-quotient certificate in [`Solution.lean`](Solution.lean).
