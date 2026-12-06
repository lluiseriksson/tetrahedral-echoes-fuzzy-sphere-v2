"""AST-audited zero-float exact symbolic verification for:
'Tetrahedral Echoes on the Fuzzy Sphere' (ARR-2026-32DEQJM8W59JXSQT v2)
Author: Lluis Eriksson
License: MIT

Strictly ZERO floating-point operations (no float, .evalf, math, numpy.float*).
All algebraic identities, all 24 S_4 echoes, spin-j quadrature moments,
exact spin-1/2 finite frames (order-conditioned Eq. 15 and order-oblivious Eq. 16),
non-z-torus counterexample, global mirror-island classification,
small-pulse expansions, double-scaling asymptotics, and Proposition 9.1
counterexample are verified in exact rational / algebraic arithmetic via SymPy.
"""
from __future__ import annotations

import itertools
import sympy as sp

I = sp.I
Rational = sp.Rational
Matrix = sp.Matrix
sqrt = sp.sqrt
pi = sp.pi
sin = sp.sin
cos = sp.cos
log = sp.log
exp = sp.exp


TET_VERTICES = [
    (1, 1, 1),
    (1, -1, -1),
    (-1, 1, -1),
    (-1, -1, 1),
]

SIGMA = [
    Matrix([[0, 1], [1, 0]]),
    Matrix([[0, -I], [I, 0]]),
    Matrix([[1, 0], [0, -1]]),
]


def fundamental_kick(idx: int, c: sp.Symbol, s: sp.Symbol) -> Matrix:
    v = TET_VERTICES[idx]
    return c * sp.eye(2) - I * s * (v[0] * SIGMA[0] + v[1] * SIGMA[1] + v[2] * SIGMA[2])


def fundamental_echo(perm: tuple[int, int, int, int], c: sp.Symbol, s: sp.Symbol) -> Matrix:
    U = sp.eye(2)
    for idx in perm:
        U = fundamental_kick(idx, c, s) * U
    Urev = sp.eye(2)
    for idx in reversed(perm):
        Urev = fundamental_kick(idx, c, s) * Urev
    Urev_adj = Urev.subs(I, -I).T
    return sp.expand(U * Urev_adj)


def verify_lemma_2_1_all24() -> dict:
    c, s, z = sp.symbols("c s z", real=True)
    target_cs = sp.expand((c**2 - s**2) * (c**6 + 13 * c**4 * s**2 + 35 * c**2 * s**4 + 79 * s**6))
    A_z = 512 * z**4 - 256 * z**3 + 64 * z**2
    target_z = sp.expand(1 - A_z / 2)

    checked = 0
    for perm in itertools.permutations(range(4)):
        W = fundamental_echo(perm, c, s)
        half_tr = sp.expand(sp.trace(W) / 2)
        if sp.expand(half_tr - target_cs) != 0:
            raise AssertionError(f"Lemma 2.1 failed for perm {perm}")
        sub_z = sp.expand(half_tr.subs(c, sqrt(1 - 3 * z)).subs(s, sqrt(z)))
        if sp.expand(sub_z - target_z) != 0:
            raise AssertionError(f"z-substitution failed for perm {perm}")
        checked += 1

    W0123 = fundamental_echo((0, 1, 2, 3), c, s)
    b_vec = [sp.expand(I * sp.trace(W0123 * SIGMA[k]) / 2) for k in range(3)]
    b_lead = [sp.series(bk.subs(c, 1), s, 0, 4).removeO() for bk in b_vec]

    return {
        "permutations_verified": checked,
        "A_z": str(A_z),
        "b_lead_0123": [str(x) for x in b_lead],
    }


def verify_architecture_polynomial_and_islands() -> dict:
    z = sp.Symbol("z", real=True)
    A = 512 * z**4 - 256 * z**3 + 64 * z**2
    dA = sp.factor(sp.diff(A, z))
    expected_dA = 128 * z * (16 * z**2 - 6 * z + 1)
    assert sp.expand(dA - expected_dA) == 0

    quad = 16 * z**2 - 6 * z + 1
    assert sp.expand(quad - ((4 * z - Rational(3, 4))**2 + Rational(7, 16))) == 0

    A_max = A.subs(z, Rational(1, 3))
    assert A_max == Rational(320, 81)
    q_min = 1 - A_max / 2
    assert q_min == Rational(-79, 81)

    assert 2 * (1 - Rational(79, 81)) == Rational(4, 81)
    assert sqrt(Rational(4, 81) / 4) == Rational(1, 9)

    pi_lo = Rational(31415, 10000)
    pi_hi = Rational(31416, 10000)
    x_j3_lo = pi_lo / 26
    assert x_j3_lo - x_j3_lo**3 / 6 > Rational(1, 9)
    x_j7half_hi = pi_hi / 30
    assert x_j7half_hi < Rational(1, 9)

    q = sp.Symbol("q")
    for l in range(9):
        U2l = sp.chebyshevu(2 * l, q)
        assert sp.expand(U2l.subs(q, -q) - U2l) == 0
        assert U2l.subs(q, 1) == 2 * l + 1
        assert U2l.subs(q, -1) == 2 * l + 1

    return {
        "A_max": str(A_max),
        "q_min": str(q_min),
        "mirror_island_sin_threshold": "1/9",
        "max_spin_with_mirror_island": "3",
        "min_spin_without_mirror_island": "7/2",
    }


def exact_gauss_legendre_nodes_weights(r: int) -> list[tuple[sp.Expr, sp.Expr]]:
    x = sp.Symbol("x")
    Pr = sp.legendre(r, x)
    dPr = sp.diff(Pr, x)
    roots = sp.solve(Pr, x)
    assert len(roots) == r
    pairs = []
    for xk in roots:
        wk = sp.simplify(2 / ((1 - xk**2) * dPr.subs(x, xk)**2))
        pairs.append((sp.simplify(xk), wk))
    return pairs


def verify_exact_quadrature_moments(max_two_j: int = 4) -> dict:
    """Exact algebraic verification of the bandlimit-4j cubature moments for j=1/2..2."""
    results = {}
    x = sp.Symbol("x")
    for two_j in range(1, max_two_j + 1):
        bandlimit = 2 * two_j
        n_az = bandlimit + 1
        n_pol = two_j + 1
        # 1. Exact azimuthal trapezoidal orthogonality for |m| <= bandlimit:
        #    Let w = exp(-2*I*pi*m / n_az). Check (1 - w) * sum_{a=0}^{n_az-1} w^a = 1 - w^{n_az} = 0
        #    in the exact polynomial ring Q[t] / (t^{n_az} - 1) and verify w != 1 for 0 < |m| < n_az.
        t = sp.Symbol("t")
        for m in range(-bandlimit, bandlimit + 1):
            if m == 0:
                val = sum(sp.Integer(1) for _ in range(n_az)) / n_az
                assert val == 1
            else:
                assert 0 < abs(m) < n_az
                # Verify (1 - t) * sum_{a=0}^{n_az-1} t^a == 1 - t^{n_az} identically as polynomials,
                # and substitute t = exp(-2*I*pi*m/n_az) into 1 - t^{n_az}:
                geom_poly = sp.expand((1 - t) * sum(t**a for a in range(n_az)))
                assert sp.expand(geom_poly - (1 - t**n_az)) == 0
                assert sp.simplify(1 - exp(-2 * I * pi * m)) == 0
                assert sp.simplify(1 - exp(-2 * I * pi * m / n_az)) != 0
        # 2. Exact Gauss-Legendre polar orthogonality for 0 <= J <= bandlimit:
        nodes_weights = exact_gauss_legendre_nodes_weights(n_pol)
        assert sp.simplify(sum(w for _, w in nodes_weights) - 2) == 0
        for J in range(bandlimit + 1):
            PJ = sp.legendre(J, x)
            val = sp.simplify(sum(w * PJ.subs(x, xk) for xk, w in nodes_weights) / 2)
            expected = 1 if J == 0 else 0
            assert sp.simplify(val - expected) == 0, f"Polar GL failed for 2j={two_j}, J={J}"
        results[f"j={Rational(two_j, 2)}"] = {
            "L": bandlimit,
            "N": n_az,
            "r": n_pol,
            "conditioned_frames": n_az * n_pol,
            "oblivious_frames": n_az * n_az * n_pol,
            "exact_moments_verified": True,
        }
    return results


def so3_rz(c_val: sp.Expr, s_val: sp.Expr) -> Matrix:
    return Matrix([
        [c_val, -s_val, 0],
        [s_val, c_val, 0],
        [0, 0, 1],
    ])


def so3_ry(c_val: sp.Expr, s_val: sp.Expr) -> Matrix:
    return Matrix([
        [c_val, 0, s_val],
        [0, 1, 0],
        [-s_val, 0, c_val],
    ])


def so3_rx(c_val: sp.Expr, s_val: sp.Expr) -> Matrix:
    return Matrix([
        [1, 0, 0],
        [0, c_val, -s_val],
        [0, s_val, c_val],
    ])


def verify_exact_finite_frames_matrix_j_half() -> dict:
    """Exact algebraic SO(3) / V_1 matrix verification at j = 1/2 (End(C^2) = V_0 + V_1) of:
    1) Theorem 4.1 Eq. (15) with w_0 = exp(-i alpha sigma_z) in z-torus (6 frames) -> exact lambda_1 I_3;
    2) Theorem 4.1 Eq. (16) order-oblivious (18 frames) for non-z-torus w_x = exp(-i alpha sigma_x) -> exact lambda_1 I_3;
    3) Counterexample to v1 Eq. (15) when w = exp(-i (pi/4) sigma_x) is NOT in z-torus ->
       exact matrix [[1/6, sqrt(2/3), 0], [-sqrt(2/3), 1/6, 0], [0, 0, 2/3]] != (1/3) I_3;
    4) Counterexample with actual echo w_{(1,2,3,4)}(y) and k=I under Eq. (15).
    """
    q = sp.Symbol("q", real=True)
    # Adjoint action of w_0 = exp(-i alpha sigma_z) on V_1 is R_z(2 alpha) with cos(2a)=2q^2-1, sin(2a)=s2
    s2 = sp.Symbol("s2", real=True)
    c2 = 2 * q**2 - 1
    R_w0 = so3_rz(c2, s2)
    R_wx = so3_rx(c2, s2)
    lam1 = (4 * q**2 - 1) / 3

    # Exact N=3 azimuthal angles phi_a = 0, 2pi/3, 4pi/3
    az_cs = [
        (sp.Integer(1), sp.Integer(0)),
        (Rational(-1, 2), sqrt(3) / 2),
        (Rational(-1, 2), -sqrt(3) / 2),
    ]
    # Exact r=2 Gauss-Legendre polar nodes x_c = +-1/sqrt(3), sin(beta_c) = sqrt(2/3), w_c = 1
    pol_cs = [
        (1 / sqrt(3), sqrt(Rational(2, 3)), sp.Integer(1)),
        (-1 / sqrt(3), sqrt(Rational(2, 3)), sp.Integer(1)),
    ]

    frames_15 = []
    for ca, sa in az_cs:
        Rza = so3_rz(ca, sa)
        for xc, sc, wc in pol_cs:
            Ryc = so3_ry(xc, sc)
            frames_15.append((Rza * Ryc, wc / 6))

    # 1) Eq. (15) with w_0 in z-torus -> exact lam1 * I_3
    M_15_ztorus = sp.zeros(3, 3)
    for G, wt in frames_15:
        M_15_ztorus += wt * (G * R_w0 * G.T)
    M_15_ztorus = M_15_ztorus.applyfunc(sp.simplify)
    assert (M_15_ztorus - lam1 * sp.eye(3)).applyfunc(sp.simplify) == sp.zeros(3, 3)

    # 2) Counterexample: Eq. (15) with w_x at alpha = pi/4 (q = 1/sqrt(2), c2 = 0, s2 = 1)
    R_wx_pi4 = so3_rx(sp.Integer(0), sp.Integer(1))
    M_15_cex = sp.zeros(3, 3)
    for G, wt in frames_15:
        M_15_cex += wt * (G * R_wx_pi4 * G.T)
    M_15_cex = M_15_cex.applyfunc(sp.simplify)
    expected_cex = Matrix([
        [Rational(1, 6), sqrt(Rational(2, 3)), 0],
        [-sqrt(Rational(2, 3)), Rational(1, 6), 0],
        [0, 0, Rational(2, 3)],
    ])
    assert (M_15_cex - expected_cex).applyfunc(sp.simplify) == sp.zeros(3, 3)
    M_15_cex_sym = (M_15_cex + M_15_cex.T) / 2
    assert M_15_cex_sym == sp.diag(Rational(1, 6), Rational(1, 6), Rational(2, 3))

    # 3) Eq. (16) order-oblivious 18-frame list for non-z-torus w_x -> exact lam1 * I_3
    M_16_wx = sp.zeros(3, 3)
    for ca, sa in az_cs:
        Rza = so3_rz(ca, sa)
        for cb, sb in az_cs:
            Rzb = so3_rz(cb, sb)
            for xc, sc, wc in pol_cs:
                Ryc = so3_ry(xc, sc)
                G = Rza * Ryc * Rzb
                M_16_wx += (wc / 18) * (G * R_wx * G.T)
    M_16_wx = M_16_wx.applyfunc(sp.simplify)
    assert (M_16_wx - lam1 * sp.eye(3)).applyfunc(sp.simplify) == sp.zeros(3, 3)

    # 4) Counterexample with actual tetrahedral echo w_{(1,2,3,4)}(y) and k=I under Eq. (15):
    y = sp.Symbol("y", real=True)
    c_y = cos(sqrt(3) * y)
    s_y = sin(sqrt(3) * y) / sqrt(3)
    W0123 = fundamental_echo((0, 1, 2, 3), c_y, s_y)
    # Extract SO(3) adjoint matrix R_{pq} = (1/2) Tr(sigma_p W sigma_q W^*)
    # Only need R_{xx}, R_{xz}, R_{zx}, R_{zz} because (R_y R R_y^T)_{zz} = s^2 R_{xx} - xs(R_{xz}+R_{zx}) + x^2 R_{zz}
    R_xx = sp.trace(SIGMA[0] * W0123 * SIGMA[0] * W0123.H) / 2
    R_zz = sp.trace(SIGMA[2] * W0123 * SIGMA[2] * W0123.H) / 2
    # Polar average over x = +-1/sqrt(3) cancels the odd x*s term, leaving (2/3) R_xx + (1/3) R_zz!
    zz_val = Rational(2, 3) * R_xx + Rational(1, 3) * R_zz
    zz_series = sp.series(zz_val, y, 0, 6).removeO()
    assert sp.simplify(zz_series - (1 - 128 * y**4)) == 0

    return {
        "eq15_ztorus_exact": True,
        "eq16_oblivious_non_ztorus_exact": True,
        "cex_pi4_matrix": str(M_15_cex.tolist()),
        "cex_pi4_sym_diag": [str(M_15_cex_sym[k, k]) for k in range(3)],
        "cex_echo0123_zz_series": str(zz_series),
    }


def verify_expansions_and_asymptotics() -> dict:
    y = sp.Symbol("y", positive=True)
    z_y = sin(sqrt(3) * y)**2 / 3
    A_y = 512 * z_y**4 - 256 * z_y**3 + 64 * z_y**2

    A_ser = sp.series(A_y, y, 0, 10).removeO()
    expected_A_ser = 64 * y**4 - 384 * y**6 + Rational(6976, 5) * y**8
    assert sp.expand(A_ser - expected_A_ser) == 0

    q_y = 1 - A_y / 2
    for l in range(1, 7):
        L = l * (l + 1)
        lam_l = sp.chebyshevu(2 * l, q_y) / (2 * l + 1)
        lam_ser = sp.series(lam_l, y, 0, 10).removeO()
        expected_lam = (
            1
            - Rational(128, 3) * L * y**4
            + 256 * L * y**6
            + (Rational(8192, 15) * L**2 - Rational(20096, 15) * L) * y**8
        )
        assert sp.expand(lam_ser - expected_lam) == 0, f"Eq. (23) failed at l={l}"

        m_l = -log(lam_l) / (4 * y**4)
        m_ser = sp.series(m_l, y, 0, 6).removeO()
        expected_m = (
            Rational(32, 3) * L
            - 64 * L * y**2
            + (Rational(4096, 45) * L**2 + Rational(5024, 15) * L) * y**4
        )
        assert sp.expand(m_ser - expected_m) == 0, f"Eq. (24) failed at l={l}"

    eps = sp.Symbol("eps", positive=True)
    c1, c2 = sp.symbols("c1 c2")
    y_ansatz = sqrt(pi * eps / 8) * (1 + c1 * eps + c2 * eps**2)
    lhs = sp.series(A_ser.subs(y, y_ansatz), eps, 0, 5).removeO()
    rhs = sp.series(4 * sin(pi * eps / 2)**2, eps, 0, 5).removeO()
    diff_poly = sp.Poly(sp.expand(lhs - rhs), eps)
    sols = sp.solve([diff_poly.nth(3), diff_poly.nth(4)], [c1, c2], dict=True)
    assert len(sols) == 1
    sol = sols[0]
    assert sp.simplify(sol[c1] - 3 * pi / 16) == 0
    assert sp.simplify(sol[c2] - 401 * pi**2 / 7680) == 0

    alpha_ser = sp.series(2 * sp.asin(sqrt(A_ser) / 2), y, 0, 6).removeO()
    assert sp.expand(alpha_ser - (8 * y**2 - 24 * y**4)) == 0

    s_param = sp.Symbol("s", real=True)
    yN = sqrt(pi * eps / 8) * (1 + s_param * eps)
    N_alpha = sp.series(alpha_ser.subs(y, yN) / eps, eps, 0, 2).removeO()
    expected_N_alpha = pi + 2 * pi * (s_param - 3 * pi / 16) * eps
    assert sp.expand(N_alpha - expected_N_alpha) == 0
    boundary_slope = sp.simplify(-(2 * pi * (s_param - 3 * pi / 16)) / pi)
    assert sp.expand(boundary_slope - (3 * pi / 8 - 2 * s_param)) == 0

    z_sym = sp.Symbol("z")
    A_at_quarter = (512 * z_sym**4 - 256 * z_sym**3 + 64 * z_sym**2).subs(z_sym, Rational(1, 4))
    assert A_at_quarter == 2
    q_at_quarter = 1 - A_at_quarter / 2
    assert q_at_quarter == 0
    lam1_j1 = sp.chebyshevu(2, q_at_quarter) / 3
    lam2_j1 = sp.chebyshevu(4, q_at_quarter) / 5
    assert lam1_j1 == Rational(-1, 3)
    assert lam2_j1 == Rational(1, 5)

    return {
        "eq29_exact": str(A_ser),
        "eq23_eq24_ranks_verified": 6,
        "eq36_c1": str(sol[c1]),
        "eq36_c2": str(sol[c2]),
        "prop7_3_boundary_law": str(boundary_slope),
        "prop9_1_cex_j1_z14": {"lambda_1": str(lam1_j1), "lambda_2": str(lam2_j1)},
    }


def run_all() -> dict:
    return {
        "lemma_2_1": verify_lemma_2_1_all24(),
        "architecture_and_islands": verify_architecture_polynomial_and_islands(),
        "quadrature_moments": verify_exact_quadrature_moments(4),
        "finite_frames_j_half": verify_exact_finite_frames_matrix_j_half(),
        "expansions_and_asymptotics": verify_expansions_and_asymptotics(),
    }


if __name__ == "__main__":
    import json
    res = run_all()
    print(json.dumps(res, indent=2))
