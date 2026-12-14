from itertools import product


def image(u, v):
    x = [u, 25 * u, -5 * u]
    y = [v, 25 * v, -5 * v]
    a, c, f, h = [[] for _ in range(4)]
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        a.append(2 * y[j] - x[j] - x[k])
        c.append(2 * x[j] - y[j] - y[k])
        f.append(x[i] + y[j] - 2 * x[k])
        h.append(x[i] + y[k] - 2 * y[j])
    return tuple(r % 126 for r in a + c + f + h + [-2 * sum(x + y)])


def perm(g, s, sw):
    # Rotation, optionally composed with swapping both triples.
    a, c, f, h = [g[i : i + 3] for i in (0, 3, 6, 9)]

    def shift(v, r):
        return [v[(i + r) % 3] for i in range(3)]

    if sw:
        a, c, f, h = c, a, shift(h, 1), shift(f, 2)
    return tuple(shift(a, s) + shift(c, s) + shift(f, s) + shift(h, s) + [g[-1]])


G = {image(u, v) for u, v in product(range(126), repeat=2)}


def scale(g, h, a=1, b=1):
    return tuple((a * x + b * y) % 126 for x, y in zip(g, h))


assert len(G) == 378
