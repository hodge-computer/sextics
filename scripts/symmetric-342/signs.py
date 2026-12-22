"""Check the floating-point tracer against integer norms on rounded mesh points."""
from pathlib import Path
import json
import subprocess


def norm_ratio(s, q, t, w, n, d):
    """Compute with integer triples in the monic cubic algebra."""
    def block(x, y):
        return 7*(143*x**3-828*x*x*y+1404*x*y*y-594*y**3)

    a, b = -28*(s-3*q)**3, -28*(t-3*w)**3
    c = block(s, q)+block(t, w)+1215*q*w*(q+2*w)
    D, E = -175*s*(5*s-9*q)**2, -175*t*(5*t-9*w)**2
    L, h = n*(d*a+n*b), d-n
    r0 = -D*d*h*L**2
    r1 = -(b*h*h+c*d*h+D*d*n+E*d*d)*L
    r2 = -((d*a+2*n*b)*h+c*d*n)

    class T:
        def __init__(self, x, y=0, z=0):
            self.v = x, y, z

        def __neg__(self):
            return T(*(-x for x in self.v))

        def __add__(self, other):
            if isinstance(other, int):
                other = T(other)
            return T(*(x+y for x, y in zip(self.v, other.v)))

        __radd__ = __add__

        def __sub__(self, other):
            return self + -other

        def __rsub__(self, other):
            return -self + other

        def shift(self):
            x, y, z = self.v
            return T(r0*z, x+r1*z, y+r2*z)

        def __mul__(self, other):
            if isinstance(other, int):
                return T(*(x*other for x in self.v))
            x, y, z = other.v
            return self*x + self.shift()*y + self.shift().shift()*z

        __rmul__ = __mul__

        def __pow__(self, k):
            if k == 0:
                return T(1)
            if k == 1:
                return self
            y = self**(k//2)
            return y*y if k % 2 == 0 else y*y*self

        def norm(self):
            x, y, z = self.v
            p, q, r = self.shift().v
            l, m, n = self.shift().shift().v
            return x*(q*n-m*r)-y*(p*n-l*r)+z*(p*m-l*q)

    u, v = T(0, 1), T(h*L, n)
    def cubic(i, j, k, l):
        return ((-28*(i-3*j)**3*d*u - 28*(k-3*l)**3*v +
                 (block(i,j)+block(k,l)+1215*j*l*(j+2*l))*d*L)*u*v
                - 175*i*(5*i-9*j)**2*d*L**2*v - 175*k*(5*k-9*l)**2*d*d*L**2*u)

    # Use finite differences, independently of the trilinear polarization.
    def line(i, j, k):
        plus = cubic(s+i, q+j, t+k, w)
        minus = cubic(s-i, q-j, t-k, w)
        top = cubic(i, j, k, 0)
        return plus-minus-2*top, plus+minus, top

    f, g, h = (line(*e)[0] for e in [(1,0,0),(0,1,0),(0,0,1)])
    _, q0, c0 = line(-h, 0, f)
    _, qp, cp = line(-h-g, f, f)
    _, qm, cm = line(g-h, -f, f)
    _, q2, c3 = line(-g, f, 0)
    q0, q1, q2 = 2*q0, qp-qm, 2*q2
    c0, c1, c2, c3 = 2*c0, cp-cm-2*c3, cp+cm-2*c0, 2*c3
    v0 = q2*q2*c0 - q0*(q2*c2-q1*c3)
    v1 = q2*q2*c1 - q2*q0*c3 - q1*(q2*c2-q1*c3)
    num = (q2*v0**2-q1*v0*v1+q0*v1**2).norm()
    den = (q2**2*f**6*u**2*v**5).norm()
    den *= d**45*L**54*n**12*(n-d)**5*(a*d+b*n)**3
    den *= w**18*s**3*(5*s-9*q)**12*(5*t-9*w)**6
    return num, den


def check(z, sign):
    a,b,c,d,e,f = z
    s, q = (a+b+c)**2, a*b+b*c+a*c
    t, w = -(d+e+f)**2, -(d*e+e*f+d*f)
    n = -((a-b)*(b-c)*(a-c))**2
    m = -((d-e)*(e-f)*(d-f))**2
    A,B = norm_ratio(s,q,t,w,n,m)
    if not A or not B or (1 if (A>0)==(B>0) else -1) != sign:
        raise ValueError(z)


if __name__ == '__main__':
    trace = Path(__file__).with_name('trace.cjs')
    points = json.loads(subprocess.check_output(['node', str(trace), 'check']))
    for z, sign in points:
        check(z,sign)
    print(len(points),'signs agree with exact integer norms')
