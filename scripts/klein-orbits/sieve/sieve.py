"""Seven-row sieve on quotient characters of order dividing 24."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, os, subprocess
from flint import fmpz_mat
from model import W, I, entry, pure_rows, image

assert __debug__
HERE = Path(__file__).resolve().parent


def read(name):
    return fmpz_mat(
        [
            [int(k) for k in line.split()]
            for line in (HERE / name).read_text().splitlines()
        ]
    )


H = read("H.txt")
T = read("transform.txt")
assert H.rank() == 9 and abs(T.det()) == 1
for generator in [image(1, 0), image(0, 1)]:
    assert all(
        int(a) % 126 == 0 for a in (H * fmpz_mat([generator]).transpose()).entries()
    )
right = H.transpose() * (H * H.transpose()).inv()


def logs(d):
    f = fmpz_mat([d])
    w = fmpz_mat([[int(t) for t in (f * right).entries()]])
    assert w * H == f
    return tuple(int(t) for t in w.entries())


def transformed(d):
    return tuple(int(t) for t in (fmpz_mat([logs(d)]) * T).entries())


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


pure = entry(pure_rows[0], 3)
assert list(pure.values()) == [1, 1, 4, 1, 4]
for idx, d in enumerate(list(pure)[1:]):
    assert transformed(minus(d, next(iter(pure)))) == tuple(
        int(i == idx) for i in range(9)
    )

rows = [0, 1, 2, 3, 4, 5, 11]
cols = [0, 1, 2, 4, 5]
table = [
    [entry(tuple(sorted(w + (0, 3))), k) for k in I]
    + [entry(tuple(sorted(w + (j, j + 3))), 3) for j in I]
    for w in W
]
table = [[table[i][j] for j in cols] for i in rows]

# Choose nonzero monomial row and column multipliers along a spanning tree.
left = {0: (0,) * 13}
rs = {}
while len(left) + len(rs) < 12:
    _, i, j = min(
        (len(cell), i, j)
        for i, row in enumerate(table)
        for j, cell in enumerate(row)
        if cell and ((i in left) != (j in rs))
    )
    d = next(iter(table[i][j]))
    if i in left:
        rs[j] = minus(d, left[i])
    else:
        left[i] = minus(d, rs[j])


def normalized(i, j, d):
    t = list(transformed(minus(minus(d, left[i]), rs[j])))
    # Additional row and column scalings to sparsify the pivots.
    if j in (1, 4):
        t[4] -= 1
    if i in (1, 2, 3):
        t[4] += 1
    if i == 2:
        t[7] += 1
    return tuple(t)


M = [
    [{normalized(i, j, d): u for d, u in cell.items()} for j, cell in enumerate(row)]
    for i, row in enumerate(table)
]
assert fmpz_mat(
    [
        logs(minus(minus(d, left[i]), rs[j]))
        for i, row in enumerate(table)
        for j, cell in enumerate(row)
        for d in cell
    ]
).hnf().tolist()[:9] == [[int(i == j) for i in range(9)] for j in range(9)]
assert M[0][0] == M[3][1] == M[0][2] == {(0,) * 9: 1} and not M[0][1] and not M[3][0]
for i, row in enumerate(M):
    for j, cell in enumerate(row):
        for d in cell:
            # x occurs in exactly two cells of rows 0,1,2,3,5.
            if i in (0, 1, 2, 3, 5) and d[8]:
                assert (i, j) in ((1, 4), (2, 3)) and d[4:] == (0, 0, 0, 0, 1)
            if i in (0, 3, 5):
                if j < 3:
                    assert not any(d[4:])
                if j == 3:
                    assert not any(d[6:])
                if j == 4:
                    assert d[4:6] == (0, 0) and not d[8]
            if i == 1 and j < 4:
                assert not any(d[6:])
            if i == 2 and j != 3:
                assert d[4:6] == (0, 0) and not d[8]


def make(path):
    expr = {}
    factors = {}
    for i, row in enumerate(M):
        for j, cell in enumerate(row):
            vals = []
            for t, v in cell.items():
                assert v in (1, 4)
                mon = t[:4] + (int(v == 4) * 12,)
                if mon not in factors:
                    factors[mon] = "C" + str(len(factors))
                vars = []
                for disp, z in enumerate(t[4:]):
                    if z:
                        name = "abckx"[disp]
                        if z < 0:
                            name = "i" + name
                        vars += [name] * abs(z)
                val = factors[mon]
                for w in vars:
                    val = "M(" + val + "," + w + ")"
                vals.append(val)
            val = vals[0] if vals else "0"
            for u in vals[1:]:
                val = "A(" + val + "," + u + ")"
            expr[i, j] = val
    with open(path, "w") as f:
        print(
            "constexpr int HLOG[9][9]={"
            + ",".join(
                "{" + ",".join(str(int(x) % 24) for x in row) + "}"
                for row in T.tolist()
            )
            + "};",
            file=f,
        )
        print("#define PRODUCE \\", file=f)
        for row, label in factors.items():
            print(
                "const int "
                + label
                + "=P[("
                + str(row[4])
                + "+"
                + "+".join(f"{int(d) % 24}*p{i}" for i, d in enumerate(row[:4]))
                + ")%24]; \\",
                file=f,
            )
        print("", file=f)
        for (i, j), s in expr.items():
            print("#define Z" + str(i) + str(j) + " (" + s + ")", file=f)

        for i, j in ((1, 4), (2, 3)):
            [(d, v)] = [(d, u) for d, u in M[i][j].items() if d[8]]
            print(
                "#define SLOPE" + str(i) + str(j),
                factors[d[:4] + (int(v == 4) * 12,)],
                file=f,
            )


def emit_check(path):
    cells = [[(logs(minus(d, next(iter(pure)))), s) for d, s in pure.items()]]
    for i, row in enumerate(table):
        for j, cell in enumerate(row):
            cells.append(
                [(logs(minus(minus(d, left[i]), rs[j])), s) for d, s in cell.items()]
            )
    with open(path, "a") as file:
        print("constexpr int offsets[]={", file=file)
        k = 0
        for cell in cells:
            print(k, end=",", file=file)
            k += len(cell)
        print(k, "};", file=file)
        print("constexpr int direct[][10]={", file=file)
        for cell in cells:
            for d, s in cell:
                print(
                    "{" + ",".join(str(z % 24) for z in d) + "," + str(s) + "},",
                    file=file,
                )
        print("};", file=file)


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "out", type=Path, help="Output directory for hits0.bin through hits5.bin"
    )
    parser.add_argument(
        "--jobs", type=int, default=2, help="Concurrent sieve processes (up to six)"
    )
    args = parser.parse_args()
    assert args.jobs > 0
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    counts = (HERE / "counts.txt").read_text().splitlines()
    expected = (HERE / "digests.txt").read_text().splitlines()
    with TemporaryDirectory() as path:
        path = Path(path)
        make(path / "eval.inc")
        emit_check(path / "eval.inc")
        exe = path / "sieve"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                "-I",
                str(path),
                str(HERE / "sieve.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )

        def part(k):
            shard = out / f"hits{k}.bin"
            temporary = path / shard.name
            proc = subprocess.run(
                [str(exe), str(k), str(temporary)],
                capture_output=True,
                text=True,
                check=True,
            )
            assert proc.stdout.strip() == counts[k]
            data = temporary.read_bytes()
            digest = sha256(data).hexdigest()
            assert f"{digest}  {shard.name}" == expected[k]
            assert len(data) == 9 * int(counts[k].split()[-1])
            if shard.exists():
                assert shard.read_bytes() == data
            else:
                shard.write_bytes(data)
            return counts[k]

        with ThreadPoolExecutor(max_workers=min(args.jobs, 6)) as pool:
            for line in pool.map(part, range(6)):
                print(line, flush=True)
    print("All 7,319,181 outputs rechecked against the pure equation and 7 by 5 table.")


if __name__ == "__main__":
    run()
