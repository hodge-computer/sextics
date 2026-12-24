"""Validate compact, exact polynomial formulas used only for surface shading."""

from fractions import Fraction
import math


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


def validate_quadratic_norm(data, degrees, require):
    """Check a sparse polynomial evaluated at both roots of R² = h.

    A group is c (u + v R)^i R^j x^(2k) times a sum of monomials
    in four more coordinates, with binary forms as coefficients.
    """
    norm = data["quadraticNorm"]
    inputs = norm.get("inputs", [])
    require("output" not in data and "sliceIdentity" not in data, "multiple outputs")
    require(
        len(inputs) == 10 and all(type(i) is int and 0 <= i < len(degrees)
                                and degrees[i] is not None for i in inputs),
        "invalid norm inputs",
    )
    h, u, v, x, *rest = (degrees[i] for i in inputs)
    require(h == 2*x and u == v + x and rest[-1] == rest[-2], "invalid norm grading")
    groups = norm.get("groups", [])
    require(0 < len(groups) <= 4096, "invalid number of norm groups")
    weight = None
    count = 0

    def power(n):
        return type(n) is int and 0 <= n <= 256

    def coefficient(c):
        return type(c) is int and abs(c) < 2**53

    for i, j, k, c, rows in groups:
        require(all(map(power, (i, j, k))) and coefficient(c) and rows, "invalid norm group")
        if weight is None:
            weight = i + j + 2*k
        require(i + j + 2*k == weight > 0, "invalid norm scaling weight")
        for s, t, p, q, terms in rows:
            exponents = (s, t, p, q, len(terms) - 1)
            require(all(map(power, exponents)) and all(map(coefficient, terms)), "invalid norm row")
            count += len(terms)
            degree = i*u + (j + 2*k)*x + sum(e*d for e, d in zip(exponents, rest))
            require(2*degree == data["degree"], "incorrect norm degree")
    require(count <= 100000, "norm table too large")



def validate_program(data, root, instance):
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
    if data.get("kind") == "pfaffian-incidence":
        require(instance == "quadric-contact-residual" and data.get("sample") is True
                and "degree" not in data and data.get("curves") == f"meshes/{instance}.bin.gz"
                and source == {"path": "scripts/qcr_curves.py", "definition": "Tracer.residual"},
                "invalid Pfaffian sample")
        return data
    require("sample" not in data, "unknown sampling method")
    traces = {
        "symmetric-pencil": ("symmetric-sextic-residual", 342,
                             "scripts/symmetric_curves.py", "norm_ratio"),
        "weighted-sections": ("cyclic-triple-fano", 492,
                              "scripts/fano_curves.py", "direction_equations"),
    }
    if data.get("kind") in traces:
        target, degree, script, definition = traces[data["kind"]]
        require(instance == target and data.get("degree") == degree
                and data.get("curves") == f"meshes/{instance}.bin.gz"
                and source == {"path": script, "definition": definition},
                "invalid saved trace")
        return data
    require(data.get("kind") == "polynomial-program" and "curves" not in data, "unknown format")
    nodes = data.get("nodes")
    require(isinstance(nodes, list) and 0 < len(nodes) <= 4096, "invalid program size")
    degrees = []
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
    descriptor = data.get("quadraticNorm", data)
    if "branchProbe" in descriptor:
        probe = descriptor["branchProbe"]
        require(type(probe) is int and 0 <= probe < len(degrees) and (degrees[probe] or 0) > 0,
                "invalid branch sampling polynomial")
    if "quadraticNorm" in data:
        validate_quadratic_norm(data, degrees, require)
        return data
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
    return data
