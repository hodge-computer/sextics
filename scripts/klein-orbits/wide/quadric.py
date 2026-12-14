"""All full diagonal quadrics whose orbit has Frobenius period at most three.

The orbit is the orbit of the projective quadric alone. It is not an orbit
of a Pfaffian presentation. The companion note proves the counts in every
extension and the consequences for possible Pfaffian motions.
"""

from collections import Counter
from itertools import product
from flint import fq_default_ctx

assert __debug__


def constraint(a, b):
    # Coordinates a = h^5 / m, b = h m^4 for q = (1,h,m)
    return (b - a) * a**5 + (a - 1) * b + (1 - b) * a * b**5


def nodal(u):
    return -(u**5) * (1 + u), (1 + u) ** 6 / u


def classify(n):
    K = fq_default_ctx(5, n, "x")
    g = K(2) if n == 1 else K.gen()
    units = {g**e for e in range(5**n - 1)}
    assert len(units) == 5**n - 1 and 0 not in units
    special = (K(1), K(1))
    pairs = list(product(units, repeat=2))
    image = {nodal(u) for u in units if u != -1}
    sing = {(a, b) for a, b in pairs if constraint(a, b) == 0}
    assert sing == image | {special}
    assert sum(nodal(u) == special for u in units if u != -1) == (
        6 if n % 3 == 0 else 0
    )
    assert len(sing) == 5**n - 1 - (6 if n % 3 == 0 else 0)
    stats = Counter()
    for a, b in pairs:
        key = 1 if (a**5, b**5) == (a, b) else n
        if (a, b) in sing and (a, b) != special:
            # Closed-form inverse away from the exceptional orbit.
            assert b != 1
            u = (1 - a) / (b - 1)
            assert u != 0 and u != -1 and nodal(u) == (a, b)
        count = 756 if (a, b) == special else 126 if (a, b) in sing else 0
        stats[key, count] += 1
    for period in sorted(set(p for p, _ in stats)):
        print(
            "F_5^%d, period %d: smooth %d, 126 nodes %d, 756 nodes %d"
            % (n, period, stats[period, 0], stats[period, 126], stats[period, 756])
        )
    assert (stats[1, 0], stats[1, 126], stats[1, 756]) == (12, 3, 1)
    if n == 2:
        assert (stats[2, 0], stats[2, 126], stats[2, 756]) == (540, 20, 0)
    if n == 3:
        assert (stats[3, 0], stats[3, 126], stats[3, 756]) == (15246, 114, 0)


if __name__ == "__main__":
    for n in [1, 2, 3]:
        classify(n)

    # Independent length counts, including the affine origin.
    import subprocess

    for h, m, nodes in [(1, 1, 756), (2, 3, 126), (1, 2, 0)]:
        query = f"""ring R=5,(a,b,c,d,e,f),dp;
ideal J=b^5-d,c^5-{h}*e,a^5-{m}*f,e^5-a,f^5-{h}*b,d^5-{m}*c,a*d+{h}*b*e+{m}*c*f;
print(vdim(std(J)));quit;
"""
        proc = subprocess.run(
            ["Singular", "-q", "--no-shell", "--no-rc"],
            input=query,
            text=True,
            capture_output=True,
            timeout=30,
            check=True,
        )
        assert not proc.stderr and proc.stdout.strip() == str(nodes * 4 + 1)
        print(f"Quadric (1,{h},{m}), affine gradient-system length {nodes * 4 + 1}")
