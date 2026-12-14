"""Build the full quotient coefficient table from the signed Pfaffian."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "reference"))
from grading import *

Z = z / C
W0 = z / A
rx = [c[(i + 2) % 3] * g[i] / a[i] / Z for i in I] + [W0 * g[0] * g[1] * g[2] / Z]
ry = [a[i] * e[i] / c[(i + 1) % 3] / W0 for i in I] + [Z * e[0] * e[1] * e[2] / W0]
for m, s, ratios in [((0, 0, 1, 1, 2, 2), Z, rx), ((3, 3, 4, 4, 5, 5), W0, ry)]:
    assert entry(m, 3) == {s: 4, **{t * s: v for t, v in zip(ratios, [1, 1, 1, 4])}}
    assert all(sum(t[6:12]) == 0 for t in ratios)
from pathlib import Path


def raw(w):
    return [entry(tuple(sorted(w + (0, 3))), k) for k in I] + [
        entry(tuple(sorted(w + (j, j + 3))), 3) for j in I
    ]


M0 = [raw(w) for w in W]


def first(i, j):
    return next(iter(M0[i][j]))


cols = [None] * 6
cols[0] = one
cols[2] = first(0, 2) / first(0, 0)
cols[1] = first(3, 1) / first(3, 2) * cols[2]
for j, i, k in [(3, 0, 0), (4, 5, 1), (5, 3, 2)]:
    cols[j] = first(i, j) / first(i, k) * cols[k]
rows = [
    first(i, j) / cols[j] for i, j in enumerate([0, 0, 1, 2, 2, 1, 2, 0, 1, 0, 2, 1])
]
N = [
    [{t / rows[i] / cols[j]: p for t, p in r.items()} for j, r in enumerate(row)]
    for i, row in enumerate(M0)
]
indices = [0, 3, 5, 9, 10, 11, 1, 2, 4, 6, 7, 8]
A1 = fmpz_mat(
    [v[:13] for v in rx + ry] + [v[:13] for i in indices for c0 in N[i] for v in c0]
)
X1 = A1 * basis.inv()
X = fmpz_mat([[int(a) for a in line] for line in X1.tolist()])
assert X * basis == A1
R = fmpz_mat(X.tolist()[:8])
H, T = R.transpose().hnf(transform=True)
assert H == T * R.transpose() and abs(T.det()) == 1
H = H.tolist()
assert all(H[i][i] == 1 for i in range(7)) and H[7][7] == 2
assert not any(any(r) for r in H[8:])


def cpp(data):
    return (
        "{"
        + ",".join(cpp(t) if isinstance(t, (list, tuple)) else str(t) for t in data)
        + "}"
    )


D = X * T.transpose()
assert D.tolist()[0:8] == fmpz_mat(H).transpose().tolist()
E = D.tolist()[8:]
unique = []
table = []
ki = 0
for i in indices:
    row = []
    for j, cell in enumerate(N[i]):
        line = []
        for t, coeff in cell.items():
            assert coeff in (1, 4)
            exp = tuple(int(k % 24) for k in E[ki]) + (12 if coeff == 4 else 0,)
            if exp not in unique:
                unique.append(exp)
            line.append(unique.index(exp))
            ki += 1
        row.append(line)
    table.append(row)
with open("data.inc", "w") as out:
    print("const int H[8][8]=" + cpp([r[:8] for r in H[:8]]) + ";", file=out)
    print("const int T[13][13]=" + cpp(T.tolist()) + ";", file=out)
    print("const int E[][14]=" + cpp(unique) + ";", file=out)
    print("constexpr int N=sizeof(E)/sizeof(*E);", file=out)
with open("eval.inc", "w") as out:
    for i, row in enumerate(table):
        print(f"case {i}:", file=out)
        for j, gp in enumerate(row):

            def code(arr):
                if not arr:
                    return "0"
                if len(arr) == 1:
                    k = arr[0]
                    if not any(unique[k][:13]):
                        return "1" if unique[k][13] == 0 else "4"
                    return f"power[p[{k}]+q[{k}]]"
                m = len(arr) // 2
                return f"plusF[{code(arr[:m])}][{code(arr[m:])}]"

            print(f" x[{j}]={code(gp)};", file=out)
        print(" break;", file=out)
print("distinct terms", len(unique))


def turn(x, i, s):
    if s:
        x = x[3:6] + x[:3] + x[10:12] + x[9:10] + x[8:9] + x[6:8] + x[12:]
    return [x[(j // 3) * 3 + (j + i) % 3] for j in range(12)] + x[12:]


L = fmpz_mat(
    [
        [int(x) for x in r.split()]
        for r in (Path(__file__).resolve().parent.parent / "sieve" / "H.txt")
        .read_text()
        .splitlines()
    ]
)


def normalized(v):
    y = v * basis.inv()
    z = fmpz_mat([[int(x) for x in r] for r in y.tolist()])
    assert z * basis == v
    return z


def pairs(i, s):
    U = fmpz_mat([turn(r, i, s) for r in L.tolist()])
    M = normalized(fmpz_mat(L.tolist() + U.tolist()))
    H, V = M.hnf(transform=True)
    return M, H, V


M, H, V = pairs(1, 1)
assert V * M == H and abs(V.det()) == 1
assert all(int(H[i, j]) == int(i == j) for i in range(18) for j in range(13))
# u = T.transpose() * v. v consists of eight HNF parameters and five free coordinates.
C0 = T.transpose().inv() * fmpz_mat(V.tolist()[:13])
F = fmpz_mat([[int(x) for x in row] for row in C0.tolist()])
assert T.transpose() * F * M == fmpz_mat(
    [[int(i == j) for i in range(13)] for j in range(13)]
)


def red(X):
    return [[int(k % 24) for k in row] for row in X]


with open("joins.inc", "w") as f:
    print("const int KEY[5][18]=" + cpp(red(V.tolist()[13:])) + ";", file=f)
    print("const int MAP[13][18]=" + cpp(red(F.tolist())) + ";", file=f)
