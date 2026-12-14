from hashlib import sha256
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
RECORD = HERE.parents[2] / "data" / "klein-conjugate-invariant" / "instance.rec"
raw = RECORD.read_bytes()
assert (
    sha256(raw).hexdigest()
    == "0a742b1f67d1d97d84f73d5d14e598d3e0f0f7c3c409789011216c78b65771c3"
)
source = next(s[3:] for s in raw.decode().splitlines() if s.startswith("F: "))
F = {}
for term in re.findall(r"[+-]?\s*[^+-]+", source):
    coeff = -1 if "-" in term else 1
    indices = []
    for atom in term.strip("+- ").replace("**", "^").split("*"):
        if atom.isdecimal():
            coeff *= int(atom)
        else:
            a, b, n = re.fullmatch(r"([XY])([012])(?:\^([1-6]))?", atom).groups()
            indices.extend([int(b) + (3 if a == "Y" else 0)] * int(n or 1))
    m = tuple(sorted(indices))
    assert len(m) == 6 and m not in F
    F[m] = coeff
wt = (2, 8, 4, 5, 13, 3)


def weight(m):
    return sum(wt[i] for i in m) % 7


assert len(F) == 32 and all(weight(m) == 0 for m in F)


def partitions(m):
    """All signed perfect matchings, with the Pfaffian expansion sign."""
    if not m:
        yield 1, ()
        return
    for j in range(1, len(m)):
        for s, rest in partitions(m[1:j] + m[j + 1 :]):
            yield s * (-1) ** (j + 1), ((m[0], m[j]),) + rest


pairs = list(partitions(tuple(range(6))))
assert len(pairs) == 15
quadrics = list(multisets(range(6), 2))
rows = (2, 8, 4, 12, 6, 10)


def ij(i, j):
    return tuple(sorted((i, j)))


entries = {}
I = range(3)
base = {}
for i in I:
    j, k = (i + 1) % 3, (i + 2) % 3
    for a, b, L, m1, m2 in [
        (j, k, "A", ij(j, k), ij(3 + j, 3 + j)),
        (j + 3, k + 3, "B", ij(3 + j, 3 + k), ij(j, j)),
        (i, 3 + j, "C", ij(k, k), ij(3 + i, 3 + k)),
        (i, 3 + k, "D", ij(3 + j, 3 + j), ij(j, k)),
        (i, 3 + i, "E", ij(0, 3), ij(1, 4)),
    ]:
        name = L + str(i)
        possibilities = {m for m in quadrics if weight(m) == (rows[a] + rows[b]) % 7}
        assert {m1, m2} <= possibilities and len(possibilities) == 3
        base[name] = (m1, m2, (possibilities - {m1, m2}).pop())
        entries[ij(a, b)] = (1 if a < b else -1, name)


def name(a):
    return a[0] + a[1] + str(a[2])


terms = {}
pf = {}
for s, matching in pairs:
    names = []
    for e in matching:
        sign, n = entries[e]
        s *= sign
        names.append(n)
    pf[tuple(sorted(names))] = s
    for which in product(range(3), repeat=3):
        m = tuple(sorted(sum((base[n][w] for n, w in zip(names, which)), ())))
        terms.setdefault(m, []).append(
            (s, tuple(sorted((n + str(w) for n, w in zip(names, which)))))
        )
assert len(terms) == 66


def compulsory(m):
    return all(not (i in m and i + 3 in m) for i in I)


from flint import fmpq_mpoly_ctx
from functools import reduce
from itertools import combinations


def pp(vals, one):
    for item in vals:
        one = one * item
    return one


def collect(R, a, b, c, d, e, f, g, h, z, t):
    """Coefficients of pf-F with scalar factors stripped and denominator prod(a_i c_i) cleared.
    For monomials with at most one matched pair retain three formal E variables if needed."""
    one = R.constant(1)
    pol = {}
    for i in I:
        pol[f"A{i}"] = (one, a[i], b[i])
        pol[f"B{i}"] = (one, c[i], d[i])
        pol[f"C{i}"] = (one, e[i], f[i])
        pol[f"D{i}"] = (one, g[i], h[i])
        pol[f"E{i}"] = (one, one, one)
    den = pp(a + c, one)
    out = {}
    for m, group in terms.items():
        count = sum(min(m.count(i), m.count(i + 3)) for i in I)
        if count > 1:
            continue
        src = F.get(m, 0)
        if m[0] < 3 <= m[-1]:
            assert src % 5 == 0
            src = (src // 5) * t
        Y = [-src * den] + [R.constant(0)] * 3
        for s, pair in group:
            inds = {n[0]: int(n[1]) for n in pair}
            col = 0
            remove_a = []
            remove_c = []
            term = one * s
            # Check cancellation of all u_i,v_i front scalars, exactly z iff no A.
            u = [0, 0, 0]
            v = [0, 0, 0]
            for n in pair:
                term *= pol[n[:2]][int(n[2])]
                i = int(n[1])
                if n[0] == "A":
                    u[i] += 1
                if n[0] == "B":
                    v[i] += 1
                if n[0] == "D":
                    remove_a.append(i)
                    u[i] -= 1
                    v[(i + 2) % 3] -= 1
                if n[0] == "C":
                    remove_c.append((i + 1) % 3)
                    u[i] -= 1
                    v[(i + 1) % 3] -= 1
                if n[0] == "E":
                    assert count == 1 and col == 0
                    col = i + 1
                    u[i] -= 1
                    v[i] -= 1
                    assert int(n[2]) == next(k for k in I if k in m and k + 3 in m)
            assert u == v == [0 if "A" in inds else -1] * 3
            assert len(set(remove_a)) == len(remove_a) and len(set(remove_c)) == len(
                remove_c
            )
            if "A" not in inds:
                term *= z
            for i in I:
                if i not in remove_a:
                    term *= a[i]
                if i not in remove_c:
                    term *= c[i]
            Y[col] += term
        out["".join(map(str, m))] = Y
    return den, out


def key(x):
    return "".join(map(str, sorted(x)))


def check_general():
    R = fmpq_mpoly_ctx.get([f"{l}{i}" for l in "abcdefgh" for i in I] + ["z", "t"])
    a, b, c, d, e, f, g, h = [R.gens()[i : i + 3] for i in range(0, 24, 3)]
    z, t = R.gens()[-2:]
    one = R.constant(1)
    P, Q = pp(a, one), pp(c, one)
    den, out = collect(R, a, b, c, d, e, f, g, h, z, t)
    assert (
        len(out) == 56 and len([m for m in out if compulsory(list(map(int, m)))]) == 20
    )
    for i in I:
        j, k = (i + 1) % 3, (i + 2) % 3
        assert terms[tuple(sorted([k] * 5 + [j]))] == [
            (1, (f"A{i}0", f"B{j}1", f"C{i}0"))
        ]
        assert terms[tuple(sorted([j + 3] * 5 + [i + 3]))] == [
            (1, (f"A{i}1", f"B{k}0", f"D{i}0"))
        ]
        aeq = a[j] * den + b[i] * c[k] * h[i] * (den / a[i]) - t * den
        ceq = c[k] * den + a[i] * d[j] * f[i] * (den / c[j]) - t * den
        assert out[key([i] * 4 + [k + 3] * 2)][0] == aeq
        assert out[key([j + 3] * 4 + [i] * 2)][0] == ceq
        assert (
            out[key([i] * 3 + [j + 3] * 2 + [k + 3])][0]
            == b[i] * (ceq + t * den) / a[i] + c[k] * h[i] * den - z * f[i] * e[k] * P
        )
        assert (
            out[key([k + 3] * 3 + [i] * 2 + [j])][0]
            == d[k] * (aeq + t * den) / c[k] + a[j] * f[j] * den - z * h[i] * g[k] * Q
        )
    for perm in [(1, 2, 0, 4, 5, 3), (3, 4, 5, 0, 1, 2)]:
        assert {tuple(sorted(perm[i] for i in m)): v for m, v in F.items()} == F
    print(
        "General diagonal correction: 15 signed matchings, 20 compulsory coefficients and front scalings checked."
    )


def check_sparse():
    R = fmpq_mpoly_ctx.get(["s", "t", "Z", "e0", "e1", "e2", "g0", "g1", "g2"])
    s, t, Z, e0, e1, e2, g0, g1, g2 = R.gens()
    A = 1 + s * s
    zero = R.constant(0)
    den, out = collect(
        R,
        [t] * 3,
        [Z * e2 * s, zero, zero],
        [t, t, t * A],
        [zero, -s * t, zero],
        [e0, e1, e2],
        [s, zero, zero],
        [g0, g1, g2],
        [zero] * 3,
        Z * A * t**3,
        t,
    )
    assert den == A * t**6
    assert out["001122"][0] == den * (A * g0 + g1 + g2 + 5 - Z - Z * A * g0 * g1 * g2)
    assert out["334455"][0] == (den / A) * (
        A * (e0 + e2 + 5 - Z * A - Z * e0 * e1 * e2) + e1
    )
    for m, r in out.items():
        if m not in ("001122", "334455") and compulsory(list(map(int, m))):
            assert not any(r)

    def row(m):
        c = [out[key(tuple(map(int, m)) + (j, j + 3))] for j in I]
        assert c[0][1:] == c[1][1:] == c[2][1:]
        return [p[0] for p in c] + [v * s for v in c[0][1:]]

    # The pure quartic rows use E_i=s*U_i. Each is t*s times a linear form.
    O = R.constant(1)

    def line(m, v):
        assert row(m) == [(den / t) * s * x for x in v], (m, row(m), v)

    line("0001", [0, -(g2 + Z) * t, e2 * g0 * Z * A * t, Z * g2 * t**2, 0, A * t**2])
    line("0222", [0, 0, e2 * Z * t, 0, t**2, A * Z * g1 * t**2])
    line("1112", [0, 0, 0, t**2, A * Z * g0 * t**2, 0])
    line("3334", [-(t**2), 0, 0, Z * e1 * t**2, 0, t**2])
    line("3555", [e0 * e2 * Z, 0, 0, 0, t**2, A * Z * e0 * t**2])
    line(
        "4445",
        [-e0 * t**2 - e1 * e2 * Z * t + e2 * Z + t, 0, 0, t**2, A * Z * e2 * t**2, 0],
    )

    def mixed(m, v):
        assert row(m) == [(den / (A * t)) * x for x in v] + [0] * 3, (m, row(m), v)

    a = 4 * t * t - 1
    mixed(
        "1223",
        [
            A * t * (-Z * A * g0 * g1 + t * g2 + 4 * t + 1),
            A * (-Z * e1 * t + g0 + 2 * t * t),
            A * (e0 * t - a),
        ],
    )
    mixed(
        "1335",
        [
            A * (g2 * t - a),
            A * t * (-Z * e0 * e1 + t * e2 + 4 * t + 1),
            A * (e0 - Z * A * g0 * t + 2 * t * t),
        ],
    )
    mixed(
        "2344",
        [
            e1 - Z * A * A * g1 * t + 2 * t * t * A,
            A * (g0 * t - a),
            A * t * (t * e0 - Z * e1 * e2 + 4 * t + 1),
        ],
    )
    assert row("0115")[1] == (den / t) * (e2 * t - a)
    assert row("0115")[4:] == [0, 0]
    print(
        "Single odd entry: all compulsory coefficients, six pure quartic rows and mixed rows checked."
    )


def clear(f):
    """Remove monomial factors. Every variable in this elimination is a unit."""
    E = f.to_dict()
    assert E
    mins = tuple(map(min, zip(*E)))
    return f.context().from_dict(
        {tuple(i - j for i, j in zip(a, mins)): c for a, c in E.items()}
    )


def exclude(P, Q, cols, label):
    targets = []
    for (x, y), (u, v) in combinations(cols, 2):
        W = clear(x * v - y * u)
        W = clear(Q.resultant(W, 0))
        W = clear(P.resultant(W, 1))
        assert W.degrees()[:2] == (0, 0)
        targets.append(W)
    g = reduce(lambda a, b: a.gcd(b), targets)
    g5 = reduce(lambda a, b: a.gcd(b), [i.subs({"T": 5}) for i in targets])
    assert g == 1 and g5 == 1
    print(
        label,
        "degrees in S",
        [v.degrees()[2] for v in targets],
        "gcd over Q[S,T]",
        g,
        "gcd at five",
        g5,
    )


def elimination():
    R = fmpq_mpoly_ctx.get(("A", "B", "S", "T"))
    A, B, S, T = R.gens()
    P = T * S**2 * B * (B + S) - S**2 * B - 1
    Q = A * (B - T * T * A + 5 - S) * T**2 * S**3 * B + A * T**2 * S * B + 1
    # S=A Z, e2=g0=-A*T², e0=B, e1=1/(T²*S³*B), Z=S/A.
    D = A * T**2 * S**2 * B
    x1 = -1 + D * (-A * T + 2 * T)
    y1 = D * B - A * T * S**2 * B * (4 * T**2 - 1)
    x2 = -B + D * (-A * T**3 + 4 * T + 1)
    y2 = A * T * S**2 * B**2 + D * (A * S * T**2 + 2 * T)
    x3 = -D * A * T**2 - A * T * S**2 * B * (4 * T**2 - 1)
    y3 = D * (T * B + 4 * T + 1) + A * T**2
    exclude(P, Q, [(x1, y1), (x2, y2), (x3, y3)], "e2 nonzero")
    # S=Z, e2=0, g1=e0=B, g0=1/(A*B*S³), g2=-S.
    P = 1 + B * S**3 * (B + 5 - 2 * S) + B * S**2
    Q = (S**2 + A**2 * (A * S - B - 5) * S) * (T * B - 1) - T * A
    e1 = A * (A * S - B - 5)
    D = T * A * B * S**3
    a = (4 * T**2 - 1) * A * B * S**3
    x1 = D * (-S * e1 + 2 * T) + 1
    y1 = D * B - a
    x2 = D * (-S * B * e1 + 4 * T + 1)
    y2 = A * B**2 * S**3 - T * A * S + D * 2 * T
    x3 = T - a
    y3 = D * (T * B + 4 * T + 1)
    exclude(P, Q, [(x1, y1), (x2, y2), (x3, y3)], "e2 zero")
    from fractions import Fraction as Fr

    T = Fr(5)
    a = 4 * T - 1 / T
    b = a / T + 2 * T
    w = (T * a + 4 * T + 1) / b
    assert b and w != a and w + b * a / T - a / T**2 - 1 / T and T * a + 4 * T + 1
    print("Remaining exceptional constants checked at five.")


if __name__ == "__main__":
    assert __debug__
    check_general()
    check_sparse()
    elimination()
