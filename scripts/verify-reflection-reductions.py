#!/usr/bin/env python3
"""Exact faithful scalar reduction for reflection-coupled-residual.

This checks identities, not existence of a rational primitive.
Requires SymPy and PyYAML.
The fixed cubic is obtained by X0=1, X1=x, X2=v, Y=t(1,y,z), s=t^2.
Run from the repository root: python3 scripts/verify-reflection-reductions.py
"""
from pathlib import Path

import sympy as S
import yaml


def zero(expr):
    assert S.cancel(expr) == 0


def remainder_zero(expr, variable, modulus):
    numerator = S.fraction(S.cancel(expr))[0]
    assert S.rem(numerator, modulus, variable).expand() == 0


x, v, y, z, k, t, s = S.symbols('x v y z k t s')
coef = S.Rational(5, 7)
a0 = 1 + y**6 + k**3
b0 = coef*x*(y+(1+2*y**2)*k+v*y**3)
c0 = coef*y*(x+3*v**3+2*x**3*v)
d0 = 1+x**6+v**6
fixed = a0*s**3+b0*s**2+c0*s+d0
# Bind the calculation to the protected record, including its exact source.
repo = Path(__file__).resolve().parents[1]
record = yaml.safe_load((repo/'data/reflection-coupled-residual/instance.rec').read_text())
physical = S.symbols('X0 X1 X2 Y0 Y1 Y2')
names = dict(zip(('X0','X1','X2','Y0','Y1','Y2'),physical))
Fphysical = S.sympify(record['F'], locals=names, rational=True)
Aphysical = S.sympify(record['A'], locals=names, rational=True)
chart = dict(zip(physical,(1,x,v,t,t*y,t*z)))
F = Fphysical.subs(chart, simultaneous=True)
assert record['q'] == 1
zero(Aphysical.subs(chart, simultaneous=True)-t**3)
zero(F-fixed.subs({k:z**2,s:t**2}))

# The normal density in the reflection chart is the one in the question.
u,BB,CC,AA=S.symbols('u BB CC AA')
normal_equation=z**6+BB*z**2+CC
normal_density=-AA*S.diff(normal_equation,z,2)/S.diff(normal_equation,z)**3
zero(normal_density+AA*(15*z**4+BB)/(4*z**3*(3*z**4+BB)**3))
Bphysical=S.Rational(5,7)*physical[0]*physical[1]*(physical[3]**2+2*physical[4]**2)
zero(S.Poly(Fphysical,physical[5]).coeff_monomial(physical[5]**2)-Bphysical)

# Universal cubic and its residue.
a,b,c,d,T,p,q,eta,H,R=S.symbols('a b c d T p q eta H R')
g=a*s**3+b*s**2+c*s+d
gp=S.diff(g,s)
residue=s*(b*s+c)/gp**3
zero((s*gp-s**2*S.diff(gp,s)/2)/gp**3-residue)
Db=lambda f: S.diff(f,b)-s**2/gp*S.diff(f,s)
zero(residue+Db(1/gp)/2)

# Trace-zero basis and exact 2x2 connection.
Delta=4*p**3+27*q**2
monic=T**3+p*T+q
basis=S.Matrix([T,T**2+S.Rational(2,3)*p])
Mp=S.Matrix([[2*p**2,-6*p*q],[9*q,4*p**2]])/Delta
Mq=S.Matrix([[9*q,4*p**2],[-6*p,18*q]])/Delta
for parameter,M,root_deriv in ((p,Mp,-T/(3*T*T+p)),
                               (q,Mq,-1/(3*T*T+p))):
    for j in range(2):
        derivative=S.diff(basis[j],parameter)+S.diff(basis[j],T)*root_deriv
        remainder_zero(derivative-(basis.T*M[:,j])[0],T,monic)
alpha=S.Matrix([-9*q,6*p])/(a*Delta)
remainder_zero((basis.T*alpha)[0]*a*(3*T*T+p)-1,T,monic)

curvature=Mp.diff(q)-Mq.diff(p)+Mq*Mp-Mp*Mq
assert all(S.cancel(e)==0 for e in curvature)

# Actual source column, without replacing spatial derivations by Db.
gamma=S.Matrix([
    (54*eta*p*p*q-(81*q*q-6*p**3)*(eta*eta-p/3))/(a*a*Delta**2),
    ((81*q*q-24*p**3)*eta+81*p*q*(eta*eta-p/3))/(a*a*Delta**2)])
pb=-2*eta/a
qb=(eta**2-p/3)/a
assert all(S.cancel(e)==0 for e in gamma+(pb*(alpha.diff(p)+Mp*alpha)+qb*(alpha.diff(q)+Mq*alpha))/2)
source_numerator=(T-eta)*(3*a*eta*(T-eta)+a*(p+3*eta**2))
remainder_zero((basis.T*gamma)[0]*(a*(3*T*T+p))**3-source_numerator,T,monic)

# The discriminant is genuinely quadratic on the actual rational base.
special=fixed.subs({x:1,v:1,y:1})
disc=S.factor(S.discriminant(special,s))
expected=-S.Rational(3,2401)*(194481*k**6-396900*k**4+859824*k**3
                           +121500*k*k-757800*k+750724)
zero(disc-expected)
disc_poly=S.Poly(disc,k)
assert disc_poly.degree()==6 and S.gcd(disc_poly,disc_poly.diff()).degree()==0

# Cardano splitting: H=-q/2+sqrt(q^2/4+p^3/27).
qH=p**3/(27*H)-H
TH=R-p*R**2/(3*H)  # R^{-1}=R^2/H
remainder_zero(TH**3+p*TH+qH,R,R**3-H)
e2H=p*p*R/(9*H)+R**2
remainder_zero(TH**2+2*p/3-e2H,R,R**3-H)
GH=gamma.subs(q,qH)
Splus=S.factor(GH[0]+p*p*GH[1]/(9*H))
Sminus=S.factor(-p*GH[0]/3+H*GH[1])
Hconj=-p**3/(27*H)
zero(qH.subs(H,Hconj)-qH)
zero(Sminus+p*Splus.subs(H,Hconj)/3)
lam=9*H/(a*(p**3+27*H**2))
remainder_zero(lam*(R+p*R**2/(3*H))*a*(3*TH*TH+p)-1,R,R**3-H)

# Check rank-one twist and conjugacy in symbolic independent directions.
dp,dH,dk=S.symbols('dp dH dk')
h_twist=k**3/H**2
zero(-S.Rational(1,6)*(S.diff(h_twist,H)*dH+S.diff(h_twist,k)*dk)/h_twist
     -(dH/(3*H)-dk/(2*k)))
zero((S.diff(Hconj,p)*dp+S.diff(Hconj,H)*dH)/(3*Hconj)
     -(dp/p-dH/(3*H)))

# Direct coefficient coordinates lose the reflection character under trace.
coef_functions=[a0.subs(k,z*z),b0.subs(k,z*z),c0,d0]
coordinates=[x,v,y,z]
M=S.Matrix(coef_functions).jacobian(coordinates)
J=S.factor(M.det(method='domain-ge'))
assert all(S.expand(f-f.subs(z,-z))==0 for f in coef_functions)
zero(J+J.subs(z,-z))
point={x:1,v:1,y:1,z:1}
assert J.subs(point)==S.Rational(28800,49)
Vb=M.subs(point).inv()[:,1]
logJ=(S.Matrix([S.diff(J,w).subs(point) for w in coordinates]).T*Vb)[0]/J.subs(point)
assert S.factor(logJ)==-S.Rational(175,64)

# Genus-one source character: the implicit source variation has the additional
# sign from epsilon -> -epsilon. The parameter directions are invariant.
sigmaY={physical[3]:-physical[3],physical[4]:-physical[4]}
zero(Fphysical.xreplace(sigmaY)-Fphysical)
zero(Aphysical.xreplace(sigmaY)+Aphysical)
zero(S.diff(Fphysical,physical[4]).xreplace(sigmaY)
     +S.diff(Fphysical,physical[4]))
alpha0,alpha1,alpha4,B,C,dB,dC=S.symbols('alpha0 alpha1 alpha4 B C dB dC')
ginfinity=6*alpha4**5+S.Rational(20,7)*alpha0*alpha1*alpha4
zero(ginfinity.subs(alpha4,-alpha4)+ginfinity)
zroot=-C/B
dzroot=(-dC*B+C*dB)/B**2
root_sign={B:-B,C:-C}
zero(zroot.xreplace(root_sign)-zroot)
zero(dzroot.xreplace(root_sign)+dzroot)
coordinate_matrix=S.Matrix(4,4,S.symbols('j0:16'))
velocity=S.Matrix(S.symbols('v0:4'))
sign_matrix=S.diag(1,1,1,-1)
assert sign_matrix*coordinate_matrix*(-velocity)==-sign_matrix*coordinate_matrix*velocity
zero((sign_matrix*coordinate_matrix).det()+coordinate_matrix.det())

# Expand L(h2/ell) by the quotient rule, including the derivative of ell.
h0,h2,k0,k2,Lh2,Lk2,ell,Lell=S.symbols('h0 h2 k0 k2 Lh2 Lk2 ell Lell')
Rstar=h0-k0-((Lh2-Lk2)*ell-(h2-k2)*Lell)/ell**2
Rstar_sigma=Rstar.xreplace({h0:-h0,h2:-h2,Lh2:-Lh2})
Rbase=h0-(Lh2*ell-h2*Lell)/ell**2
zero((Rstar-Rstar_sigma)/2-Rbase)
zero((Rstar+Rstar_sigma)/2-(-k0+(Lk2*ell-k2*Lell)/ell**2))

# General gauge identities and the invariants of the twisted binary quartic.
xi=S.symbols('xi')
hh,dd,vv=(S.Function(name)(xi) for name in ('h','d','v'))
twist=S.symbols('twist')
power=S.symbols('power',integer=True)
def nabla(poly,exponent,value):
    return S.diff(value,xi)-exponent*S.diff(poly,xi)*value/poly
assert S.simplify(nabla(hh,twist,hh**power*vv)
                  -hh**power*nabla(hh,twist-power,vv))==0
assert S.simplify(nabla(hh*dd**2,S.Rational(1,2),dd*vv)
                  -dd*nabla(hh,S.Rational(1,2),vv))==0
pq,qq,rq,W=S.symbols('pq qq rq W')
def quartic_invariants(a4,a3,a2,a1,a0):
    return (12*a4*a0-3*a3*a1+a2**2,
            72*a4*a2*a0+9*a3*a2*a1-27*a4*a1**2-27*a3**2*a0-2*a2**3)
Iquartic,Jquartic=quartic_invariants(1,0,pq,qq,rq)
Itwisted,Jtwisted=quartic_invariants(W,0,W*pq,W*qq,W*rq)
zero(Itwisted-W**2*Iquartic)
zero(Jtwisted-W**3*Jquartic)

# Same bidegree and character do not suffice for rational numerators.
x0,x1,s1,X,s0,lam,mu,ratio=S.symbols('x0 x1 s1 X s0 lam mu ratio',nonzero=True)
Hexample=x0**12*s0**12
Gexample=2*x0**18*s0**17/((x1**2-x0**2)*s1*X)
scaling={x0:lam*x0,x1:lam*x1,s1:mu*s1,X:lam**4*mu**4*X,s0:mu*s0}
zero(Hexample.subs(scaling,simultaneous=True)-lam**12*mu**12*Hexample)
zero(Gexample.subs(scaling,simultaneous=True)-lam**12*mu**12*Gexample)
zero(Gexample.subs({x1:-x1,s1:-s1},simultaneous=True)+Gexample)
density=S.cancel((Gexample/Hexample).subs(s0,1)/x0**6)
dlog_density=S.diff((x1-x0)/(x1+x0),x1)/((x1-x0)/(x1+x0))/(x0*s1*X)
zero(density-dlog_density)
# x1=x0*ratio has Jacobian x0.
iterated=S.cancel(density.subs(x1,x0*ratio)*x0)
for coordinate,point_value in ((X,0),(s1,0),(ratio,1),(x0,0)):
    iterated=S.residue(iterated,coordinate,point_value)
assert iterated==1

print('PASS: fixed target substitution and cubic source residue')
print('PASS: trace-zero connection and actual source column')
print('PASS: degree-six squarefree discriminant specialization')
print('PASS: Cardano splitting, conjugate source, and twist alpha=1/6')
print('PASS: coefficient-map Jacobian 28800/49 and reflection-odd trace')
print('PASS: derivative correction V_b(log J)=-175/64 at (1,1,1,1)')
print('PASS: genus-one source signs, moving root, and remainder projection')
print('PASS: gauge identities and twisted quartic invariants')
print('PASS: rational-numerator bidegree, parity, and iterated residue 1')
print('No rational primitive or certificate is asserted.')
