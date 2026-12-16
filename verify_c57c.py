#!/usr/bin/env python3
"""
AST-zero-float exact rational quadtree + Rouche verifier for C_57c < 656268003882/10^12.

Certifies the tighter inradius bound
  rho(D) <= 2000000000071 / 2000000000000 = 1 + 3.55e-11
for Gupta's unchanged 5-arc domain [GuptaC57c2026] (conformal radius r(D,0) >
1.52376772007942 independently confirmed by [Kaw2026-57c] and [NW2026-57c]),
yielding C_57c <= rho(D) / r(D,0) < 656268003882 / 10^12 = 0.656268003882.

Every arc boundary witness w_0 is certified purely rationally via Rouche's theorem
on F(w) = Phi_R(w^3) over |w - w_0| <= eps (zero Arb, zero sqrt, zero floats).
Pure Python stdlib (int + Fraction only).
"""

import copy
import hashlib
import json
import os
import sys
from fractions import Fraction


def rat(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_div(a, b):
    den = b[0] * b[0] + b[1] * b[1]
    if den == 0:
        raise ValueError("Division by zero in complex rational arithmetic")
    return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)


def c_norm2(a):
    return a[0] * a[0] + a[1] * a[1]


def isqrt_floor(n):
    if n < 0:
        raise ValueError("Negative integer square root")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        nx = (x + n // x) >> 1
        if nx >= x:
            break
        x = nx
    while (x + 1) * (x + 1) <= n:
        x += 1
    while x * x > n:
        x -= 1
    return x


def rat_sqrt_bounds(q, scale_den):
    """Exact rational bounds lo <= sqrt(q) <= hi with denominator scale_den."""
    if q < 0:
        raise ValueError("Negative rational sqrt")
    # y^2 / scale_den^2 <= q.num / q.den <=> y^2 <= floor(q.num * scale_den^2 / q.den)
    num = q.numerator * scale_den * scale_den
    den = q.denominator
    y = isqrt_floor(num // den)
    lo = Fraction(y, scale_den)
    hi = lo if (y * y * den == num) else Fraction(y + 1, scale_den)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def eval_bernstein(coeffs, tau):
    b = list(coeffs)
    n = len(b) - 1
    om = Fraction(1, 1) - tau
    for r in range(1, n + 1):
        for i in range(n - r + 1):
            b[i] = om * b[i] + tau * b[i + 1]
    return b[0]


def verify_quadtree_partition(leaves):
    """
    Verify that the dyadic leaves form an exact disjoint partition of [0, 1]^2
    (scaled by root_side) with zero gaps and zero overlaps.
    """
    # Exact area sum + no ancestor/descendant overlap via trie
    area_sum = Fraction(0)
    trie = {}
    for leaf in leaves:
        ix = int(leaf[1])
        iy = int(leaf[2])
        depth = int(leaf[3])
        if depth < 0 or ix < 0 or iy < 0 or ix >= (1 << depth) or iy >= (1 << depth):
            raise ValueError(f"Out-of-range dyadic box: ({ix}, {iy}, {depth})")
        node = trie
        for d in range(depth - 1, -1, -1):
            bx = (ix >> d) & 1
            by = (iy >> d) & 1
            child_key = (bx << 1) | by
            if node is True:
                raise ValueError(f"Overlapping dyadic boxes at ({ix}, {iy}, {depth})")
            if d == 0:
                if child_key in node:
                    raise ValueError(f"Duplicate/overlapping box at ({ix}, {iy}, {depth})")
                node[child_key] = True
            else:
                if child_key not in node:
                    node[child_key] = {}
                node = node[child_key]
        if depth == 0:
            if trie:
                raise ValueError("Overlap at root")
            trie = True
        area_sum += Fraction(1, 1 << (2 * depth))
    if area_sum != Fraction(1, 1):
        raise ValueError(f"Quadtree leaves do not cover [0, root_side]^2: area = {area_sum}")


def verify_cover(cert, cand):
    R = Fraction(cand["R"])
    R6 = R ** 6
    Delta = Fraction(9, 8) * R6 + 9
    arcs = [(Fraction(a["y"]), [Fraction(c) for c in a["X"]]) for a in cand["arcs"]]
    if len(arcs) != 5:
        raise ValueError("Expected 5 arcs")

    rho = rat(cert["rho_ub"])
    r_lb = rat(cert["conformal_r_lb"])
    ratio_ub = rat(cert["claimed_ratio_ub"])
    eps = rat(cert["rouche_eps"])
    root_side = Fraction(int(cert["root_side"]), 1)
    tau_den = int(cert["tau_den"])
    w_den = int(cert["w_den"])
    slit_den = int(cert["slit_den"])

    if not (rho > 0 and r_lb > 0 and eps > 0 and eps < rho):
        raise ValueError("Invalid positive parameters")
    if root_side < R:
        raise ValueError("root_side < R does not cover sector")
    # Strict ratio check: rho / r_lb < ratio_ub <=> rho < ratio_ub * r_lb
    if not (rho < ratio_ub * r_lb):
        raise ValueError(f"Ratio {rho / r_lb} not strictly below {ratio_ub}")

    # Exact sqrt(3) lower bound: s3_lo^2 < 3
    s3_lo, _s3_hi = rat_sqrt_bounds(Fraction(3, 1), 10 ** 24)
    assert s3_lo * s3_lo < 3

    # 1. Certify all arc boundary witnesses via exact rational Rouche's theorem on F(w) = Phi_R(w^3)
    #    F(w) = (R^6 + 1 - w^3 - R^6 / w^3) / Delta
    #    F'(w) = (3 / Delta) * w^2 * (R^6 / w^6 - 1)
    #    F''(w) = (3 / Delta) * (-2*w - 4*R^6 / w^5)
    #    On |w - w_0| <= eps: |F''(w)| <= (3 / Delta) * (2*(|w_0|_hi + eps) + 4*R^6 / (|w_0|_lo - eps)^5) = M
    #    If |F(w_0) - z_arc| + (1/2) * M * eps^2 < |F'(w_0)| * eps,
    #    then by Rouche's theorem there exists w with |w - w_0| < eps and F(w) = z_arc in T.
    #    Also require 0 < |w_0|_lo - eps and |w_0|_hi + eps < R so 0 < |w| < R (hence w in partial D).
    arc_pts = []
    for idx, aw in enumerate(cert["arc_witnesses"]):
        j = int(aw[0])
        sgn_y = int(aw[1])
        tau_num = int(aw[2])
        wx_num = int(aw[3])
        wy_num = int(aw[4])
        if j < 0 or j >= 5 or sgn_y not in (-1, 1):
            raise ValueError(f"Arc witness {idx}: invalid arc index or sign")
        if tau_num < 0 or tau_num > tau_den:
            raise ValueError(f"Arc witness {idx}: tau out of [0, 1]")
        tau = Fraction(tau_num, tau_den)
        w0 = (Fraction(wx_num, w_den), Fraction(wy_num, w_den))
        n2_w0 = c_norm2(w0)
        w0_lo, w0_hi = rat_sqrt_bounds(n2_w0, 10 ** 18)
        r_min = w0_lo - eps
        r_max = w0_hi + eps
        if not (r_min > 0 and r_max < R):
            raise ValueError(f"Arc witness {idx}: disc not inside 0 < |w| < R")

        yv, coeffs = arcs[j]
        z_arc = (eval_bernstein(coeffs, tau), sgn_y * yv * tau)

        w2 = c_mul(w0, w0)
        w3 = c_mul(w2, w0)
        inv_w3 = c_div((R6, Fraction(0)), w3)
        Fw0 = ((R6 + 1 - w3[0] - inv_w3[0]) / Delta, (-w3[1] - inv_w3[1]) / Delta)
        res = c_sub(Fw0, z_arc)
        res_lo, res_hi = rat_sqrt_bounds(c_norm2(res), 10 ** 22)

        w6 = c_mul(w3, w3)
        r6_w6 = c_div((R6, Fraction(0)), w6)
        fp = c_mul(w2, (r6_w6[0] - 1, r6_w6[1]))
        fp = (fp[0] * 3 / Delta, fp[1] * 3 / Delta)
        fp_lo, _fp_hi = rat_sqrt_bounds(c_norm2(fp), 10 ** 18)

        M = (Fraction(3, 1) / Delta) * (2 * r_max + 4 * R6 / (r_min ** 5))
        lhs = res_hi + Fraction(1, 2) * M * eps * eps
        rhs = fp_lo * eps
        if not (lhs < rhs):
            raise ValueError(f"Arc witness {idx}: Rouche failed ({lhs} >= {rhs})")
        arc_pts.append(w0)

    # 2. Verify exact quadtree tiling of [0, root_side]^2
    leaves = cert["leaves"]
    verify_quadtree_partition(leaves)

    # 3. Verify every leaf covers its box with inradius <= rho
    rho2 = rho * rho
    rho_arc2 = (rho - eps) * (rho - eps)
    Rmrho = R - rho
    Rmrho2 = Rmrho * Rmrho
    counts = {"S": 0, "C": 0, "L0": 0, "L6": 0, "A": 0}

    for lidx, leaf in enumerate(leaves):
        kind = leaf[0]
        ix = int(leaf[1])
        iy = int(leaf[2])
        depth = int(leaf[3])
        side = root_side / (1 << depth)
        x0 = ix * side
        x1 = (ix + 1) * side
        y0 = iy * side
        y1 = (iy + 1) * side
        corners = ((x0, y0), (x1, y0), (x0, y1), (x1, y1))

        if kind == "S":
            # Outside fundamental sector 0 <= arg(w) <= pi/3: y0 >= sqrt(3) * x1 <=> y0^2 >= 3 * x1^2 (with y0, x1 >= 0)
            if not (y0 >= 0 and x1 >= 0 and y0 * y0 >= 3 * x1 * x1):
                raise ValueError(f"Leaf {lidx}: sector exclusion failed")
            counts["S"] += 1
        elif kind == "C":
            # Outer circle |w| = R: bottom-left corner in Q1 has x0^2 + y0^2 >= (R - rho)^2
            if not (x0 >= 0 and y0 >= 0 and x0 * x0 + y0 * y0 >= Rmrho2):
                raise ValueError(f"Leaf {lidx}: outer circle check failed")
            counts["C"] += 1
        elif kind == "L0":
            # Goodman slit at arg=0: s in [1, R]
            s = Fraction(int(leaf[4]), slit_den)
            if not (Fraction(1, 1) <= s <= R):
                raise ValueError(f"Leaf {lidx}: slit0 witness out of [1, R]")
            for vx, vy in corners:
                if (vx - s) * (vx - s) + vy * vy > rho2:
                    raise ValueError(f"Leaf {lidx}: slit0 corner distance > rho")
            counts["L0"] += 1
        elif kind == "L6":
            # Goodman slit at arg=pi/3: p = t * (1/2, sqrt(3)/2) with t in [2, R]
            # |v - p|^2 = vx^2 + vy^2 + t^2 - t*vx - t*vy*sqrt(3) <= vx^2 + vy^2 + t^2 - t*vx - t*vy*s3_lo (since t, vy >= 0)
            t = Fraction(int(leaf[4]), slit_den)
            if not (Fraction(2, 1) <= t <= R):
                raise ValueError(f"Leaf {lidx}: slit60 witness out of [2, R]")
            for vx, vy in corners:
                if vy < 0:
                    raise ValueError(f"Leaf {lidx}: negative vy in slit60")
                d2_ub = vx * vx + vy * vy + t * t - t * vx - t * vy * s3_lo
                if d2_ub > rho2:
                    raise ValueError(f"Leaf {lidx}: slit60 corner distance > rho")
            counts["L6"] += 1
        elif kind == "A":
            widx = int(leaf[4])
            if widx < 0 or widx >= len(arc_pts):
                raise ValueError(f"Leaf {lidx}: invalid arc witness index")
            px, py = arc_pts[widx]
            for vx, vy in corners:
                if (vx - px) * (vx - px) + (vy - py) * (vy - py) > rho_arc2:
                    raise ValueError(f"Leaf {lidx}: arc corner distance > rho - eps")
            counts["A"] += 1
        else:
            raise ValueError(f"Leaf {lidx}: unknown kind {kind}")

    return {
        "leaves": len(leaves),
        "arc_witnesses": len(arc_pts),
        "counts": counts,
        "rho": rho,
        "ratio_ub": ratio_ub,
    }


def run_negative_controls(cert, cand):
    controls = []

    # NC1: Drop one leaf (breaks exact partition)
    c1 = copy.deepcopy(cert)
    c1["leaves"].pop()
    controls.append(("NC1_missing_leaf", c1))

    # NC2: Perturb an arc witness coordinate so Rouche fails
    c2 = copy.deepcopy(cert)
    c2["arc_witnesses"][0][3] += 10 ** 12
    controls.append(("NC2_rouche_fail", c2))

    # NC3: Push slit0 witness below 1 (outside Goodman slit [1, R])
    c3 = copy.deepcopy(cert)
    for leaf in c3["leaves"]:
        if leaf[0] == "L0":
            leaf[4] = c3["slit_den"] - 1
            break
    controls.append(("NC3_slit0_out_of_range", c3))

    # NC4: Tighten rho below peak1 (1 + 3.0e-11 -> box cover fails)
    c4 = copy.deepcopy(cert)
    c4["rho_ub"] = [100000000003, 100000000000]
    controls.append(("NC4_rho_too_small", c4))

    # NC5: Claim tighter ratio than rho / r_lb (656268003881 / 10^12)
    c5 = copy.deepcopy(cert)
    c5["claimed_ratio_ub"] = [656268003881, 1000000000000]
    controls.append(("NC5_ratio_too_tight", c5))

    # NC6: Arc witness tau > 1
    c6 = copy.deepcopy(cert)
    c6["arc_witnesses"][0][2] = c6["tau_den"] + 1
    controls.append(("NC6_tau_out_of_range", c6))

    rejected = 0
    for name, bad in controls:
        try:
            verify_cover(bad, cand)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    return rejected, len(controls)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57c_cover.json")
    with open(cert_path, "rb") as f:
        cert_raw = f.read()
    cert_sha = hashlib.sha256(cert_raw).hexdigest()
    cert = json.loads(cert_raw.decode("ascii"))
    cand_path = os.path.join(here, cert["candidate_file"])
    with open(cand_path, "rb") as f:
        cand_raw = f.read()
    cand_sha = hashlib.sha256(cand_raw).hexdigest()
    cand = json.loads(cand_raw.decode("ascii"))

    res = verify_cover(cert, cand)
    rej, tot = run_negative_controls(cert, cand)

    print("C_57c INRADIUS COVER VERIFIED (AST-zero-float exact Fraction + Rouche)")
    print(f"  cover SHA-256 : {cert_sha}")
    print(f"  domain SHA-256: {cand_sha}")
    print(f"  leaves        : {res['leaves']} ({res['counts']})")
    print(f"  arc witnesses : {res['arc_witnesses']} (100% Rouche-certified)")
    print(f"  certified UB  : rho(D) <= {res['rho']} => C_57c < {res['ratio_ub']} = 0.656268003882")
    print(f"  neg controls  : {rej}/{tot} REJECTED")


if __name__ == "__main__":
    main()
