"""Read only the integer polynomials of the protected Klein record."""

import ast
from pathlib import Path


def read_record(ring, inputs, path=None):
    here = Path(__file__).resolve().parent
    root = (here / "../../../..").resolve()
    record = Path(path) if path else root / "data/klein-conjugate-invariant/instance.rec"
    data = dict(line.split(": ", 1) for line in record.read_text().splitlines()
                if line.startswith(("F: ", "A: ", "q: ", "id: ")))
    assert data["id"] == "klein-conjugate-invariant" and data["q"] == "1"
    variables = dict(zip(("X0", "X1", "X2", "Y0", "Y1", "Y2"), inputs))

    def parse(node):
        if isinstance(node, ast.Name):
            return variables[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return ring.constant(node.value)
        if isinstance(node, ast.BinOp):
            h = parse(node.left)
            if isinstance(node.op, ast.Pow) and isinstance(node.right, ast.Constant):
                return h**node.right.value
            k = parse(node.right)
            if isinstance(node.op, ast.Add):
                return h + k
            if isinstance(node.op, ast.Sub):
                return h - k
            if isinstance(node.op, ast.Mult):
                return h * k
        raise ValueError(ast.dump(node))
    return tuple(parse(ast.parse(data[field], mode="eval").body) for field in ("F", "A"))
