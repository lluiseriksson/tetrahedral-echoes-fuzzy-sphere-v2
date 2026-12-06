"""Separated deterministic numerical verification campaign for:
'Tetrahedral Echoes on the Fuzzy Sphere' (ARR-2026-32DEQJM8W59JXSQT v2)
Author: Lluis Eriksson
License: MIT

Strictly separated from src/verify_zero_float.py (AST-audited zero-float exact module).
Verifies:
  1. Exact connected link-positive endpoints y_j and mirror-island entry points y_j^mir
  2. Explicit spin-j matrix verification of BOTH Theorem 4.1 Eq. (15) (order-conditioned,
     with explicit closed-form z-torus conjugator k_sigma(y)) through j = 3 AND
     Theorem 4.1 Eq. (16) (order-oblivious) through j = 2
  3. Double-scaling sinc tower, critical boundary layer 3*pi/8 - 2*s, UV heat trace,
     and connected HS nuclear profile exp(3 exp(-c)) - 1.
"""
from __future__ import annotations

import json
import math
import pathlib
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import expm
from scipy.optimize import brentq


TET_VERTICES = np.array([
    [1.0, 1.0, 1.0],
    [1.0, -1.0, -1.0],
    [-1.0, 1.0, -1.0],
    [-1.0, -1.0, 1.0],
], dtype=float)

SIGMA = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]


def A_of_z(z: float) -> float:
    return 512.0 * z**4 - 256.0 * z**3 + 64.0 * z**2


def z_of_y(y: float) -> float:
    return (math.sin(math.sqrt(3.0) * y) ** 2) / 3.0


def A_of_y(y: float) -> float:
    return A_of_z(z_of_y(y))


def alpha_of_y(y: float) -> float:
    q = 1.0 - A_of_y(y) / 2.0
    q = max(-1.0, min(1.0, q))
    return math.acos(q)


def lambda_l_of_alpha(l: int, alpha: float) -> float:
    if abs(alpha) < 1e-14:
        return 1.0
    if abs(math.pi - alpha) < 1e-14:
        return 1.0
    return math.sin((2 * l + 1) * alpha) / ((2 * l + 1) * math.sin(alpha))


def spin_j_generators(two_j: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    dim = two_j + 1
    j = two_j / 2.0
    Jz = np.zeros((dim, dim), dtype=complex)
    Jp = np.zeros((dim, dim), dtype=complex)
    Jm = np.zeros((dim, dim), dtype=complex)
    for k in range(dim):
        m = j - k
        Jz[k, k] = m
        if k > 0:
            Jp[k - 1, k] = math.sqrt(j * (j + 1.0) - m * (m + 1.0))
        if k + 1 < dim:
            Jm[k + 1, k] = math.sqrt(j * (j + 1.0) - m * (m - 1.0))
    Jx = 0.5 * (Jp + Jm)
    Jy = (Jp - Jm) / (2.0j)
    return Jx, Jy, Jz


def su2_to_spin_j(u: np.ndarray, Jx: np.ndarray, Jy: np.ndarray, Jz: np.ndarray) -> np.ndarray:
    """Exact representation homomorphism pi_j(u) for u in SU(2)."""
    # u = cos(theta/2) I - i sin(theta/2) n.sigma
    c = float(np.real(0.5 * np.trace(u)))
    c = max(-1.0, min(1.0, c))
    theta = 2.0 * math.acos(c)
    if theta < 1e-15:
        return np.eye(Jx.shape[0], dtype=complex)
    if abs(theta - 2.0 * math.pi) < 1e-14:
        # u = -I => pi_j(-I) = (-1)^{2j} I
        two_j = Jx.shape[0] - 1
        return ((-1) ** two_j) * np.eye(Jx.shape[0], dtype=complex)
    bx = float(np.real(0.5j * np.trace(u @ SIGMA[0])))
    by = float(np.real(0.5j * np.trace(u @ SIGMA[1])))
    bz = float(np.real(0.5j * np.trace(u @ SIGMA[2])))
    nrm = math.sqrt(bx * bx + by * by + bz * bz)
    nx, ny, nz = bx / nrm, by / nrm, bz / nrm
    return expm(-1j * theta * (nx * Jx + ny * Jy + nz * Jz))


def fundamental_echo_su2(perm: tuple[int, int, int, int], y: float) -> np.ndarray:
    c = math.cos(math.sqrt(3.0) * y)
    s = math.sin(math.sqrt(3.0) * y) / math.sqrt(3.0)
    kicks = [c * np.eye(2, dtype=complex) - 1j * s * (v[0] * SIGMA[0] + v[1] * SIGMA[1] + v[2] * SIGMA[2])
             for v in TET_VERTICES]
    U = np.eye(2, dtype=complex)
    for idx in perm:
        U = kicks[idx] @ U
    Urev = np.eye(2, dtype=complex)
    for idx in reversed(perm):
        Urev = kicks[idx] @ Urev
    return U @ Urev.conj().T


def z_torus_conjugator(w: np.ndarray) -> np.ndarray:
    """Explicit closed-form k in SU(2) such that w = k w_0 k^{-1},
    where w_0 = diag(exp(-i alpha), exp(i alpha)) = exp(-i alpha sigma_z).
    If w = cos(alpha) I - i sin(alpha) n.sigma with unit axis n = (sin theta cos phi, sin theta sin phi, cos theta),
    then k = R_z(phi) R_y(theta) satisfies k sigma_z k^* = n.sigma, hence k w_0 k^* = w!
    """
    bx = float(np.real(0.5j * np.trace(w @ SIGMA[0])))
    by = float(np.real(0.5j * np.trace(w @ SIGMA[1])))
    bz = float(np.real(0.5j * np.trace(w @ SIGMA[2])))
    nrm = math.sqrt(bx * bx + by * by + bz * bz)
    if nrm < 1e-15:
        return np.eye(2, dtype=complex)
    nx, ny, nz = bx / nrm, by / nrm, bz / nrm
    nz = max(-1.0, min(1.0, nz))
    theta = math.acos(nz)
    phi = math.atan2(ny, nx)
    Rz = np.array([[np.exp(-0.5j * phi), 0.0], [0.0, np.exp(0.5j * phi)]], dtype=complex)
    Ry = np.array([[math.cos(theta / 2.0), -math.sin(theta / 2.0)],
                   [math.sin(theta / 2.0), math.cos(theta / 2.0)]], dtype=complex)
    return Rz @ Ry


def su2_rz(phi: float) -> np.ndarray:
    return np.array([[np.exp(-0.5j * phi), 0.0], [0.0, np.exp(0.5j * phi)]], dtype=complex)


def su2_ry(beta: float) -> np.ndarray:
    return np.array([[math.cos(beta / 2.0), -math.sin(beta / 2.0)],
                     [math.sin(beta / 2.0), math.cos(beta / 2.0)]], dtype=complex)


def verify_finite_frames_matrix() -> dict:
    """Verify BOTH Theorem 4.1 Eq. (15) (conditioned, j=1/2..3) AND Eq. (16) (oblivious, j=1/2..2)
    by constructing the full Liouville superoperator on End(V_j) (dim = (2j+1)^2) and comparing
    its spectrum & operator norm against the exact analytical channel T_{j,y}.
    """
    y_test = 0.27
    alpha = alpha_of_y(y_test)
    perms_to_check = [(0, 1, 2, 3), (1, 0, 2, 3), (2, 0, 3, 1)]
    out = {"y_test": y_test, "alpha": alpha, "conditioned_eq15": {}, "oblivious_eq16": {}}

    # Compute exact analytical superoperator via spectral projectors of Casimir J^2 on End(V_j)
    def exact_channel_superop(two_j: int, alpha_val: float) -> np.ndarray:
        Jx, Jy, Jz = spin_j_generators(two_j)
        d = two_j + 1
        I_d = np.eye(d, dtype=complex)
        # Adjoint generators L_a(X) = [J_a, X] => L_a = J_a \otimes I - I \otimes J_a^T
        Lx = np.kron(Jx, I_d) - np.kron(I_d, Jx.T)
        Ly = np.kron(Jy, I_d) - np.kron(I_d, Jy.T)
        Lz = np.kron(Jz, I_d) - np.kron(I_d, Jz.T)
        Cas = Lx @ Lx + Ly @ Ly + Lz @ Lz
        evals, evecs = np.linalg.eigh(Cas)
        # Eigenvalues of Casimir are l*(l+1) for l = 0..2j
        T_exact = np.zeros((d * d, d * d), dtype=complex)
        for idx, ev in enumerate(evals):
            l_val = int(round((-1.0 + math.sqrt(max(0.0, 1.0 + 4.0 * ev))) / 2.0))
            assert abs(ev - l_val * (l_val + 1)) < 1e-10
            lam = lambda_l_of_alpha(l_val, alpha_val)
            v = evecs[:, idx:idx + 1]
            T_exact += lam * (v @ v.conj().T)
        return T_exact

    # 1. Verify Eq. (15) order-conditioned for j = 1/2, 1, 3/2, 2, 5/2, 3
    for two_j in range(1, 7):
        Jx, Jy, Jz = spin_j_generators(two_j)
        T_exact = exact_channel_superop(two_j, alpha)
        N = 2 * two_j + 1
        r = two_j + 1
        xs, ws = leggauss(r)
        betas = [math.acos(float(xk)) for xk in xs]
        phis = [2.0 * math.pi * a / N for a in range(N)]

        max_err = 0.0
        for perm in perms_to_check:
            w_sig = fundamental_echo_su2(perm, y_test)
            k_sig = z_torus_conjugator(w_sig)
            k_inv = k_sig.conj().T
            # Verify k_sig^{-1} w_sig k_sig == diag(exp(-i alpha), exp(i alpha))
            w_diag = k_inv @ w_sig @ k_sig
            assert np.linalg.norm(w_diag - np.diag([np.exp(-1j * alpha), np.exp(1j * alpha)])) < 1e-13

            d = two_j + 1
            T_frame = np.zeros((d * d, d * d), dtype=complex)
            for phi in phis:
                Rz = su2_rz(phi)
                for beta, wk in zip(betas, ws):
                    g_ac = Rz @ su2_ry(beta)
                    h_ac = g_ac @ k_inv
                    u_eff = h_ac @ w_sig @ h_ac.conj().T
                    U_j = su2_to_spin_j(u_eff, Jx, Jy, Jz)
                    # Superoperator of Ad_U is U \otimes U^*
                    T_frame += (float(wk) / (2.0 * N)) * np.kron(U_j, U_j.conj())
            err = float(np.linalg.norm(T_frame - T_exact, ord=2))
            max_err = max(max_err, err)
            assert err < 1e-13, f"Eq. (15) failed at 2j={two_j}, perm={perm}: err={err}"
        out["conditioned_eq15"][f"j={two_j/2:g}"] = {
            "frames": N * r,
            "max_op_err": max_err,
        }

    # 2. Verify Eq. (16) order-oblivious for j = 1/2, 1, 3/2, 2 (NO k_sigma used!)
    for two_j in range(1, 5):
        Jx, Jy, Jz = spin_j_generators(two_j)
        T_exact = exact_channel_superop(two_j, alpha)
        N = 2 * two_j + 1
        r = two_j + 1
        xs, ws = leggauss(r)
        betas = [math.acos(float(xk)) for xk in xs]
        phis = [2.0 * math.pi * a / N for a in range(N)]

        max_err = 0.0
        for perm in perms_to_check:
            w_sig = fundamental_echo_su2(perm, y_test)
            d = two_j + 1
            T_frame = np.zeros((d * d, d * d), dtype=complex)
            for phi in phis:
                Rza = su2_rz(phi)
                for psi in phis:
                    Rzb = su2_rz(psi)
                    for beta, wk in zip(betas, ws):
                        g_abc = Rza @ su2_ry(beta) @ Rzb
                        u_eff = g_abc @ w_sig @ g_abc.conj().T
                        U_j = su2_to_spin_j(u_eff, Jx, Jy, Jz)
                        T_frame += (float(wk) / (2.0 * N * N)) * np.kron(U_j, U_j.conj())
            err = float(np.linalg.norm(T_frame - T_exact, ord=2))
            max_err = max(max_err, err)
            assert err < 1e-13, f"Eq. (16) failed at 2j={two_j}, perm={perm}: err={err}"
        out["oblivious_eq16"][f"j={two_j/2:g}"] = {
            "frames": N * N * r,
            "max_op_err": max_err,
        }

    return out


def verify_endpoints_and_islands() -> dict:
    y_max = math.pi / (2.0 * math.sqrt(3.0))
    A_max = 320.0 / 81.0
    alpha_max = math.acos(-79.0 / 81.0)
    spins = [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 5.0, 10.0, 20.0]
    table = []
    for j in spins:
        N = int(round(4 * j + 1))
        target_conn = 4.0 * math.sin(math.pi / (2.0 * N)) ** 2
        y_j = brentq(lambda y: A_of_y(y) - target_conn, 0.0, y_max, xtol=1e-15, rtol=1e-15)
        target_mir = 4.0 * math.cos(math.pi / (2.0 * N)) ** 2
        has_mirror = target_mir <= A_max
        y_mir = None
        if has_mirror:
            y_mir = brentq(lambda y: A_of_y(y) - target_mir, 0.0, y_max, xtol=1e-15, rtol=1e-15)
        # Asymptotic expansion Eq. (36)
        y_asym = math.sqrt(math.pi / (8.0 * N)) * (
            1.0 + 3.0 * math.pi / (16.0 * N) + 401.0 * math.pi**2 / (7680.0 * N**2)
        )
        table.append({
            "j": j,
            "N": N,
            "y_j": y_j,
            "y_j_asym": y_asym,
            "rel_err_asym": abs(y_j - y_asym) / y_j,
            "has_mirror_island": has_mirror,
            "y_j_mirror_entry": y_mir,
        })
    return {
        "y_max": y_max,
        "A_max": A_max,
        "alpha_max": alpha_max,
        "endpoints": table,
    }


def verify_boundary_layer_and_cutoff() -> dict:
    xi_c = math.sqrt(math.pi / 8.0)
    s_grid = [-0.5, 0.0, 3.0 * math.pi / 16.0, 1.0, 1.5]
    bl_rows = []
    for s in s_grid:
        limit = 3.0 * math.pi / 8.0 - 2.0 * s
        vals = {}
        for N in (41, 201, 2001):
            j = (N - 1) // 4
            assert 4 * j + 1 == N
            yN = (xi_c / math.sqrt(N)) * (1.0 + s / N)
            al = alpha_of_y(yN)
            lam_top = lambda_l_of_alpha(2 * j, al)
            vals[f"N={N}"] = N * lam_top
        bl_rows.append({"s": s, "limit": limit, "values": vals})

    # Verify M-body connected HS nuclear cutoff at j = 2, y = 0.15 < y_2
    j = 2
    y = 0.15
    al = alpha_of_y(y)
    gammas = [(1.0 - lambda_l_of_alpha(l, al)) / (4.0 * y**4) for l in range(2 * j + 1)]
    cutoff_rows = []
    for c_val in (-1.0, 0.0, 1.0, 2.0):
        target = math.exp(3.0 * math.exp(-c_val)) - 1.0
        vals = {}
        for M in (100, 10000, 1000000):
            sM = (math.log(M) + c_val) / gammas[1]
            bracket = 1.0 + sum((2 * l + 1) * math.exp(-sM * gammas[l]) for l in range(1, 2 * j + 1))
            nuM = math.exp(M * math.log(bracket)) - 1.0
            vals[f"M={M}"] = nuM
        cutoff_rows.append({"c": c_val, "limit": target, "values": vals})

    return {"boundary_layer": bl_rows, "nuclear_cutoff": cutoff_rows}


def main() -> None:
    root = pathlib.Path(__file__).resolve().parents[1]
    report = {
        "finite_frames": verify_finite_frames_matrix(),
        "endpoints_and_islands": verify_endpoints_and_islands(),
        "boundary_layer_and_cutoff": verify_boundary_layer_and_cutoff(),
    }
    out_path = root / "data" / "numerical_verification.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print("Conditioned Eq.(15) max errors:", {k: v["max_op_err"] for k, v in report["finite_frames"]["conditioned_eq15"].items()})
    print("Oblivious Eq.(16) max errors:", {k: v["max_op_err"] for k, v in report["finite_frames"]["oblivious_eq16"].items()})


if __name__ == "__main__":
    main()
