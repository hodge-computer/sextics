"""Validate compact, exact polynomial formulas used only for surface shading."""

from fractions import Fraction
import math


def witness_program(denominator):
    """Compile sparse witness terms into the same program used by factored displays."""
    terms = denominator["terms"]
    nodes = [["variable", j] for j in range(6)]

    def emit(*instruction):
        nodes.append(list(instruction))
        return len(nodes) - 1

    def times_monomial(value, powers):
        for j, power in enumerate(powers):
            if power:
                factor = j if power == 1 else emit("pow", j, power)
                value = emit("mul", value, factor)
        return value

    # Keep coordinate factors visible to the tracer, including those of even multiplicity.
    common = [min(e[j] for _, e in terms) for j in range(6)]
    total = None
    for coefficient, exponents in terms:
        term = times_monomial(emit("rational", coefficient),
                              [e - c for e, c in zip(exponents, common)])
        total = term if total is None else emit("add", total, term)
    output = times_monomial(total, common)
    return {"kind": "polynomial-program", "degree": denominator["degree"],
            "nodes": nodes, "output": output}


def colored_product(programs, palettes):
    """Concatenate the programs, rebasing only references to previous nodes."""
    colors = ['pink', 'cyan', 'gold', 'green']
    nodes, layers = [], {}
    output = None
    for program, palette in zip(programs, palettes, strict=True):
        offset = len(nodes)
        for op, *args in program['nodes']:
            if op == 'grid':
                args[0] = [[i + offset, *e] for i, *e in args[0]]
            if op in ('add', 'mul', 'pow'):
                args[0] += offset
            if op in ('add', 'mul'):
                args[1] += offset
            nodes.append([op, *args])
        root = program['output'] + offset
        layers[root] = 1 + colors.index(palette['color'])
        for index, color in palette.get('factors', {}).items():
            layers[int(index) + offset] = 1 + colors.index(color)
        if output is not None:
            nodes.append(['mul', output, root])
            root = len(nodes) - 1
        output = root
    return {'kind': 'polynomial-program', 'degree': sum(p['degree'] for p in programs),
            'nodes': nodes, 'output': output, 'layers': layers}


def validate_slice_identity(data, denominator, surface, render, folder):
    """Prove the identity before rounding any algebraic constant for the worker."""
    import sympy as sp

    def require(ok, message):
        if not ok:
            raise ValueError(f"{folder.name}: divisor slice identity: {message}")

    require(data.get("kind") == "polynomial-program", "expected a polynomial program")
    identity = data.get("sliceIdentity", {})
    power = identity.get("power")
    modulo_f = identity.get("moduloF", False)
    require(type(modulo_f) is bool, "invalid surface reduction flag")
    require(type(power) is int and 1 <= power <= 8, "invalid power")
    require(data["degree"] * power == denominator["degree"] <= 64, "unsupported degree")
    variables = sp.symbols("X0 X1 X2 Y0 Y1 Y2")
    generator = sp.Dummy("a")
    relation = None
    compiled = data["nodes"].copy()
    nodes = []
    for op, *args in data["nodes"]:
        if op == "variable":
            value = variables[args[0]]
        elif op == "rational":
            value = sp.Rational(args[0])
        elif op == "sqrt":
            value = sp.sqrt(args[0])
        elif op == "realRoot":
            coefficients, index = args
            require(relation is None, "use a single algebraic generator")
            relation = sp.Poly.from_list(coefficients, generator, domain=sp.QQ)
            require(relation.is_irreducible, "expected a minimal polynomial")
            roots = relation.real_roots(radicals=False)
            require(0 <= index < len(roots), "no such real root")
            compiled[len(nodes)] = ["rational", str(roots[index].evalf(18))]
            value = generator
        elif op == "add":
            value = nodes[args[0]] + nodes[args[1]]
        elif op == "mul":
            value = nodes[args[0]] * nodes[args[1]]
        elif op == "pow":
            value = nodes[args[0]] ** args[1]
        nodes.append(value)
    displayed = nodes[data["output"]]

    def expression(poly):
        return sum(
            sp.Rational(c) * sp.prod(x**e for x, e in zip(variables, exponents))
            for c, exponents in poly["terms"]
        )

    original = expression(denominator)
    residual = sp.expand(original - displayed**power)
    if relation is not None:
        residual = sp.rem(residual, relation.as_expr(), generator)
    if modulo_f:
        residual = sp.reduced(residual, [expression(surface)], *variables)[1]
    u = sp.symbols("u0:4")
    # Interpret the stored decimal coefficients exactly; no tolerance can turn
    # a merely nearby curve into an authorized replacement for D = 0.
    coordinates = [
        (sp.I if sign < 0 else 1) * sum(sp.Rational(str(b)) * v for b, v in zip(row, u))
        for row, sign in zip(render["planeMatrix"], render["phaseSigns"])
    ]
    substitution = dict(zip(variables, coordinates))
    residual = residual.subs(substitution, simultaneous=True)
    require(sp.expand(residual) == 0, "displayed polynomial does not power to D on this section")
    # One nonzero restriction to a coordinate ray suffices. Otherwise check
    # the whole plane, retaining the algebraic generator until the end.
    restricted = displayed.xreplace(substitution)
    ray = restricted.xreplace(dict(zip(u, (1, 0, 0, 0))))

    def nonzero(value):
        value = sp.expand(value)
        if relation is not None:
            value = sp.rem(value, relation.as_expr(), generator)
        return value != 0

    require(nonzero(ray) or nonzero(restricted), "denominator vanishes identically on this slice")
    return {**data, "nodes": compiled}


def square_grid(rows):
    """Exact bivariate convolution by Kronecker substitution into a decimal integer."""
    from decimal import Decimal, localcontext, Inexact

    # A leading guard digit separates signed coefficients. The stride
    # prevents either x exponents or decimal digits carrying between rows.
    stride = 2 * max(map(len, rows)) - 1
    values = [v for row in rows for v in row + [0] * (stride - len(row))]
    digits = len(str(max(map(abs, values)))) + 1
    width = 2 * digits + len(str(len(values))) + 2
    with localcontext() as ctx:
        ctx.prec = ctx.Emax = width * 2 * len(values)
        ctx.traps[Inexact] = True
        def pack(items):
            return Decimal("".join(str(v).zfill(width) for v in reversed(items)))

        number = pack([v + 10**digits for v in values]) - pack([10**digits] * len(values))
        guard = 10**(width - 1)
        packed = str(number**2 + pack([guard] * (2 * len(values))))
    assert len(packed) == width * 2 * len(values)
    coefficients = [int(packed[i:i+width]) - guard for i in range(0, len(packed), width)]
    coefficients.reverse()
    return [coefficients[i:i+stride] for i in range(0, len(coefficients), stride)]


def compile_grid(axes, parts, degrees, require):
    """A grid is a sum of bivariate polynomials or their squares,
    each multiplied by a polynomial in the row variable. Expand before
    rounding so cancellation between squares never costs precision."""
    from base64 import b64decode
    from collections import defaultdict

    require(isinstance(axes, list) and 1 <= len(axes) <= 8, "invalid grid variables")
    for item in axes:
        require(isinstance(item, list) and len(item) == 4
                and all(type(t) is int and abs(t) <= 4096 for t in item), "invalid grid powers")
        index = item[0]
        require(0 <= index < len(degrees) and degrees[index] is not None, "invalid grid reference")
    require(isinstance(parts, list) and 1 <= len(parts) <= 8, "invalid grid")
    terms = defaultdict(int)
    for power, multiplier, encoded in parts:
        require(type(power) is int and power in (1, 2) and isinstance(multiplier, list)
                and 1 <= len(multiplier) <= 16 and all(type(c) is int for c in multiplier),
                "invalid grid multiplier")
        require(isinstance(encoded, list) and 1 <= len(encoded) <= 256
                and all(isinstance(s, str) for s in encoded), "invalid grid rows")
        # Space-separated signed big-endian integers encoded in Base64,
        # with the single character 0 reserved for a zero coefficient.
        rows = [[0 if t == "0" else int.from_bytes(b64decode(t, validate=True), "big", signed=True)
                 for t in s.split()] for s in encoded]
        require(all(1 <= len(row) <= 256 and all(abs(v) < 10**150 for v in row)
                    for row in rows), "invalid grid input")
        if power == 2:
            rows = square_grid(rows)
        for j, row in enumerate(rows):
            for i, v in enumerate(row):
                if v:
                    for k, c in enumerate(multiplier):
                        terms[i, j+k] += v*c
    terms = {k: v for k, v in terms.items() if v}
    require(terms and max(max(t) for t in terms) < 256, "invalid grid dimensions")
    degree = None
    width = 1 + max(i for i, j in terms)
    rows = [[0] * width for _ in range(1 + max(j for i, j in terms))]
    for (i, j), value in terms.items():
        weight = 0
        for index, base, step_i, step_j in axes:
            exponent = base + i*step_i + j*step_j
            require(exponent >= 0, "negative grid exponent")
            weight += exponent * degrees[index]
        require(degree in (None, weight), "inhomogeneous grid")
        degree = weight
        require(abs(value) < 10**240, "grid coefficient out of range")
        rows[j][i] = float(value)
    return degree, rows


def validate_program(data, root):
    def require(ok, message):
        if not ok:
            raise ValueError(f"Display divisor: {message}")

    require(data.get("schemaVersion") == 1, "unknown version")
    # A positive weight on the slice can raise the degree of the evaluator.
    if "denominatorDegree" in data:
        d = data["denominatorDegree"]
        require(type(d) is int and type(data.get("degree")) is int
                and 0 < d < data["degree"] and "sliceIdentity" not in data,
                "invalid denominator degree")
    source = data.get("source", {})
    path = (root / source.get("path", "")).resolve()
    require(path.is_relative_to(root.resolve()) and path.is_file(), "missing local source")
    require(
        isinstance(source.get("definition"), str) and source["definition"],
        "missing source definition",
    )
    require(data.get("kind") == "polynomial-program" and "curves" not in data, "unknown format")
    nodes = data.get("nodes")
    require(isinstance(nodes, list) and 0 < len(nodes) <= 4096, "invalid program size")
    degrees, grids = [], set()
    compiled = nodes.copy()
    for node in nodes:
        require(isinstance(node, list) and len(node) in (2, 3), "invalid instruction")
        op, *args = node
        if op == "rational":
            require(len(args) == 1 and isinstance(args[0], str), "invalid rational")
            value = Fraction(args[0])
            require(math.isfinite(float(value)), "non-finite coefficient")
            degree = None if value == 0 else 0
        elif op == "sqrt":
            require(
                len(args) == 1 and type(args[0]) is int and 0 < abs(args[0]) <= 1000, "invalid radical"
            )
            degree = 0
        elif op == "realRoot":
            require(
                "sliceIdentity" in data and len(args) == 2 and type(args[1]) is int
                and isinstance(args[0], list) and 2 <= len(args[0]) <= 7
                and all(type(c) is int and abs(c) <= 10**9 for c in args[0])
                and args[0][0] != 0,
                "invalid real root",
            )
            degree = 0
        elif op == "grid":
            require(len(args) == 2 and "sliceIdentity" not in data, "invalid grid instruction")
            degree, rows = compile_grid(*args, degrees, require)
            require(all(index not in grids for index, *_ in args[0]), "nested grid")
            grids.add(len(degrees))
            compiled[len(degrees)] = [op, args[0], rows]
        elif op == "variable":
            require(
                len(args) == 1 and type(args[0]) is int and 0 <= args[0] < 6, "invalid variable"
            )
            degree = 1
        else:
            require(op in ("add", "mul", "pow") and len(args) == 2, "invalid operation")
            references = args[:1] if op == "pow" else args
            require(
                all(type(i) is int and 0 <= i < len(degrees) for i in references),
                "invalid reference",
            )
            # Grids are normalized as standalone factors. Sums must never
            # combine them with factors at a different normalization.
            if any(i in grids for i in references):
                require(op != "add", "grid must be a factor")
                grids.add(len(degrees))
            a = degrees[args[0]]
            if op == "pow":
                require(type(args[1]) is int and 1 <= args[1] <= 100, "invalid exponent")
                degree = None if a is None else a * args[1]
            else:
                b = degrees[args[1]]
                if op == "add":
                    require(a is None or b is None or a == b, "inhomogeneous sum")
                    degree = b if a is None else a
                else:
                    degree = None if a is None or b is None else a + b
        degrees.append(degree)
    output = data.get("output")
    require(type(output) is int and 0 <= output < len(nodes), "invalid output")
    require(
        type(data.get("degree")) is int and data["degree"] == degrees[output], "incorrect degree"
    )
    if "sliceIdentity" in data:
        require(max(d or 0 for d in degrees) <= 15, "slice identity program is too large")
    root = data.get("normalization", {}).get("signedRoot", 1)
    require(type(root) is int and 1 <= root <= 100, "invalid display normalization")
    gradient = data.get("normalization", {}).get("gradient", False)
    require(
        type(gradient) is bool and (not gradient or root == 1), "invalid gradient normalization"
    )
    return {**data, "nodes": compiled}
