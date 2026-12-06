"""Pytest suite including strict AST zero-float audit on src/verify_zero_float.py."""
from __future__ import annotations

import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf


FORBIDDEN_NAMES = {"float", "evalf", "N", "mpf", "float64", "float32", "Decimal"}
FORBIDDEN_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}


def test_ast_zero_float_audit():
    target = ROOT / "src" / "verify_zero_float.py"
    tree = ast.parse(target.read_text(encoding="utf-8"), filename=str(target))
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_MODULES:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_MODULES:
                violations.append(f"Line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            violations.append(f"Line {node.lineno}: forbidden name {node.id}")
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_NAMES:
            violations.append(f"Line {node.lineno}: forbidden attribute .{node.attr}")
    assert not violations, "Zero-float AST audit failed:\n" + "\n".join(violations)


def test_lemma_2_1_all24():
    res = vzf.verify_lemma_2_1_all24()
    assert res["permutations_verified"] == 24


def test_architecture_polynomial_and_islands():
    res = vzf.verify_architecture_polynomial_and_islands()
    assert res["A_max"] == "320/81"
    assert res["q_min"] == "-79/81"
    assert res["max_spin_with_mirror_island"] == "3"
    assert res["min_spin_without_mirror_island"] == "7/2"


def test_quadrature_moments():
    res = vzf.verify_exact_quadrature_moments(4)
    assert len(res) == 4
    assert res["j=2"]["conditioned_frames"] == 45
    assert res["j=2"]["oblivious_frames"] == 405


def test_finite_frames_matrix_j_half():
    res = vzf.verify_exact_finite_frames_matrix_j_half()
    assert res["eq15_ztorus_exact"] is True
    assert res["eq16_oblivious_non_ztorus_exact"] is True


def test_expansions_and_asymptotics():
    res = vzf.verify_expansions_and_asymptotics()
    assert res["eq23_eq24_ranks_verified"] == 6
    assert res["prop9_1_cex_j1_z14"]["lambda_1"] == "-1/3"
    assert res["prop9_1_cex_j1_z14"]["lambda_2"] == "1/5"
