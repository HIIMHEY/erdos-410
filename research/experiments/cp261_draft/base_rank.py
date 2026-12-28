"""Readable version of the exact one-line rank diagnostic in SINGULAR.md."""
import ast
from pathlib import Path

import sympy as s

rows = ast.literal_eval(
    Path("research/experiments/cp256/routes.py")
    .read_text(encoding="utf-8").split("out=")[1].split("w=")[0].strip()
)
matrix = s.Matrix(20, 20, lambda i, j: int(j in rows[i]))
left = matrix[:8, 8:]
right = matrix[8:, :8]
print([left.rank(), right.rank(), (left*right).rank(),
       (right*left*right).rank(), ((left*right)**2).rank()])
print((left*right).charpoly().as_expr())
print((left*right).T.nullspace())
