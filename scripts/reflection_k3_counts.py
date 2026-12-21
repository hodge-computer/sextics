"""Frobenius on the odd part of the reflected double plane. See reflection-k3-swap."""
import numpy as np
import sympy as s


def trace(coeff, p, n):
    """Sum the twisted character over rational directions, using one x per orbit.

    The three coefficient lists in ascending x order are the binary forms
    of degrees 6, 4 and 2 multiplying 1, z^2 and z^4. The z^6 coefficient is one.
    """
    q = p**n
    m = q - 1
    # Search for a relation T^n = rel mod p giving one cycle of all
    # nonzero residues. Base p digits represent polynomials of degree < n.
    for rel in range(1, q):
        if rel % p == 0:
            continue
        log, a = {}, 1
        while a not in log:
            log[a] = len(log)
            k, a = a // (q//p), a*p % q
            if k:
                a = sum(((a//p**i + k*(rel//p**i)) % p)*p**i for i in range(n))
        if len(log) == m:
            break
    assert len(log) == m
    log[0] = m
    # Exponents 0,...,m-1, with m as the sentinel for the zero element.
    plus_one = np.array([log[a//p*p + (a+1) % p] for a in log], np.int32)

    def add(i, j):
        k = plus_one[(i-j) % m]
        v = np.where(k == m, m, (k+j) % m)
        return np.where(i == m, j, np.where(j == m, i, v))

    def mul(i, j):
        return np.where((i == m) | (j == m), m, (i+j) % m)

    reps, sizes = [], []
    for i in range(q):
        orbit = {i*pow(p, j, m) % m for j in range(n)} if i < m else {m}
        if i == min(orbit):
            reps.append(i)
            sizes.append(len(orbit))
    assert sum(sizes) == q
    x = np.array(reps, np.int32)
    weights = np.array(sizes + [1], np.int64)

    def binary(v):
        res = np.full(len(x), m, np.int32)
        for c in reversed(v):
            res = add(mul(res, x), log[c % p])
        return np.append(res, np.int32(log[v[-1] % p]))  # [1:0]

    a, b, c = map(binary, coeff)
    chi = np.array([1, -1]*(m//2) + [0], np.int32)
    u = np.arange(m, dtype=np.int32)
    total = 1  # vertex
    for i in range(0, len(a), 64):
        j = np.s_[i:i+64, None]
        # For t nonzero divide t*g by t^2. Evaluate t^2 + c*t + b + a/t.
        val = add(add((2*u) % m, mul(c[j], u)), add(b[j], mul(a[j], -u % m)))
        total += int(weights[i:i+64] @ chi[val].sum(axis=1))
    return total


def verify(coeff):
    x, t = s.symbols("x t")
    result = {}
    for p, aux, symbol in [(3, 23, 1), (5, 79, -1)]:
        tr = [trace(coeff, p, n) for n in range(1, 7)]
        c = [s.Integer(1)]
        for n in range(1, 7):
            c.append(-sum(c[n-i]*tr[i-1]/p**i for i in range(1, n+1))/n)
        for sign in (-1, 1):
            P = sum(a*(t**i-sign*t**(13-i)) for i, a in enumerate(c))
            Q = s.Poly(s.cancel(P/(1-sign*t)), t)
            rem = Q.as_expr()
            R = 0
            for i in range(6, -1, -1):
                a = rem.coeff(t, 6+i)
                R += a*x**i
                rem -= s.expand(a*t**6*(t+1/t)**i)
            assert rem == 0
            R = s.Poly(R, x)
            assert R.is_sqf and (R.count_roots(-2, 2) == 6) == (sign == 1)
        den, integral = Q.clear_denoms(convert=True)
        assert den == p and integral.set_modulus(aux).is_irreducible
        disc = Q(1)*Q(-1)
        assert s.legendre_symbol(disc.p*disc.q, 11) == symbol
        result[str(p)] = dict(traces=tr, irreducibleModulo=aux, determinant=str(disc))
    return result
