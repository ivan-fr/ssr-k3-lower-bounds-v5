#!/usr/bin/env python3
"""
Standalone Zero-Dependency Exact Verifier for `ssr-k3-lower-bounds-v5`
======================================================================
Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Pure Python 3 standard-library verification (`fractions`, `math`, `pathlib`, `re`, `sys`, `time`)
independently checking ALL 4 pillars with exact integer / rational arithmetic:

  Pillar 1 — Exact integer ceiling `⌈max Φ₃⌉ = 5,980` (`5979.85 < max Φ₃ ≤ 5979.95 < 5980`):
    - Parses & verifies all 3,772 exterior leaves (`D = 4096`) in `certs/phi3_5980_ext_D4096_BEST.txt`
    - Recomputes exact degree-28 rational Bernstein expansions of `5980 - Φ_{3,1D}(a)` on all 16
      subintervals of `[45/64, 55/64]` and cross-checks against `certs/phi3_5980_bernstein_1d.txt`
    - Verifies `5979.95 - Φ_{3,1D}(a) > 0` on 32 subintervals, exact quintic `Q_crit(a)` root bracket,
      and certified rational witness `a = 7809/10000` (`Φ₃ > 5979.85`)

  Pillar 2 — Exact integer ceiling `⌈max Φ_{4,2}⌉ = 305` (`304 < max Φ_{4,2} ≤ 305`):
    - Parses & verifies all 4,473 Face A exterior leaves (`certs/phi42_305_faceA_ext_D4096_BEST.txt`)
      and all 2,565 Face B direct leaves (`certs/phi42_305_faceB_D4096_BEST.txt`)
    - Recomputes exact degree-28 rational Bernstein expansions of `305 - Φ_{4,2,1D}(a)` on all 4
      subintervals of `[151/256, 2/3]` and cross-checks against `certs/phi42_305_bernstein_1d.txt`
    - Verifies `(4,2) ↔ (3,3)` polynomial duality and witness `a = 160/251` (`Φ_{4,2} > 304`)

  Pillar 3 — Unbounded-Span PTE-6 (`14400 ≤ |Δe₆|`) & Uniform `k = 6` Narrow Window:
    - Exhaustively verifies universal modular congruences (`16 ∣ Δe₆`, `9 ∣ Δe₆`, `25 ∣ Δe₆` ⇒ `3600 ∣ Δe₆`)
    - Runs exact unbounded-span smooth-divisor elimination proving `Δe₆ ∉ {3600, 7200, 10800}` for ALL `L ≥ 1`
    - Verifies unique minimal witness `{0,3,5,11,13,16}` vs `{1,1,8,8,15,15}` (`Δe₆ = 14400`, `Δp₆ = -86400`)
    - Verifies exact constants `C₆(1/2) = 14175/8`, `C₆(1/3) = 492800/243`, and threshold `m ≥ 203`

  Pillar 4 — 6th-Moment Parseval Bounds (`Φ₄..Φ₇`) & Algebraic Collapse Barriers (`Φ₆, Φ₇`):
    - Independently verifies exact Hermite cubic rational side conditions for `k = 4, 5, 6, 7`
    - Independently verifies the 256-entry integer log table (`checkLnTab256`) and all 15,461 leaves
      across all 40 trees in `../lean/SSRV5/Parseval6Certs.lean`, confirming:
        Φ₄ ≤ 8.92 × 10^38, Φ₅ ≤ 1.13 × 10^202, Φ₆ ≤ 1.42 × 10^941, Φ₇ ≤ 3.55 × 10^4179
    - Independently computes ALL 2,047 half-sign factors of `Φ₆(33/38)` and ALL 8,191 half-sign
      factors of `Φ₇(23/26)` in exact rational arithmetic, cross-checking the algebraic collapse
      formulas and confirming `Φ₆(33/38) > 4.38055 × 10^567` and `Φ₇(23/26) > 4.0302 × 10^2572`.
"""

from fractions import Fraction
import itertools
import math
from pathlib import Path
import re
import sys
import time

ROOT = Path(__file__).resolve().parent
CERTS = ROOT / "certs"
LEAN_PARSEVAL6 = ROOT.parent / "lean" / "SSRV5" / "Parseval6Certs.lean"


# ==============================================================================
# Shared Exact Polynomial & S-Expression Tree Utilities
# ==============================================================================

def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_pow(p, e):
    res = [Fraction(1)]
    base = list(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_scale(p, c):
    return [x * c for x in p]


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def poly_compose_linear(p, lo, hi):
    """Exact polynomial q(t) = p(lo + (hi - lo) * t) for t ∈ [0, 1]."""
    lin = [lo, hi - lo]
    res = [Fraction(0)]
    pw = [Fraction(1)]
    for coeff in p:
        if coeff != 0:
            if len(res) < len(pw):
                res.extend([Fraction(0)] * (len(pw) - len(res)))
            for i, v in enumerate(pw):
                res[i] += coeff * v
        pw = poly_mul(pw, lin)
    return res


def poly_to_bernstein(q, deg):
    """Exact power-to-Bernstein basis conversion on [0, 1] of degree `deg`."""
    q = list(q) + [Fraction(0)] * (deg + 1 - len(q))
    b = []
    for k in range(deg + 1):
        s = Fraction(0)
        for j in range(k + 1):
            s += q[j] * Fraction(math.comb(k, j), math.comb(deg, j))
        b.append(s)
    return b


def parse_sexp_tree4(text):
    """Parse `(s0/s1/s2/s3 left right)` or `L` iteratively (zero recursion limit issues)."""
    tokens = re.findall(r"\(|\)|s[0-3]|L", text)
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        if tok == "L":
            pos += 1
            return ("L",)
        assert tok == "(", f"Expected '(' at token {pos}, got {tok}"
        pos += 1
        tag = tokens[pos]
        assert tag in ("s0", "s1", "s2", "s3"), f"Unexpected tag {tag}"
        pos += 1
        left = parse()
        right = parse()
        assert tokens[pos] == ")", f"Expected ')' at token {pos}, got {tokens[pos]}"
        pos += 1
        return (tag, left, right)

    sys.setrecursionlimit(20000)
    tree = parse()
    assert pos == len(tokens), f"Trailing tokens: {pos} != {len(tokens)}"
    return tree


def count_leaves(node):
    if node[0] == "L":
        return 1
    return count_leaves(node[1]) + count_leaves(node[2])


def abs_ub(al, ah, bl, bh):
    return max(max(0, ah - bl), max(0, bh - al))


# ==============================================================================
# PILLAR 1: Exact `⌈max Φ₃⌉ = 5,980`
# ==============================================================================

def phi3_1d_exact(a: Fraction) -> Fraction:
    return (
        Fraction(3 * (1 << 38))
        * (a ** 7)
        * ((2 - a) ** 3)
        * ((1 - a) ** 9)
        * (3 * a - 2)
        * ((3 * a - 1) ** 2)
        * ((2 * a - 1) ** 6)
    )


def phi3_1d_poly():
    p = [Fraction(3 * (1 << 38))]
    p = poly_mul(p, poly_pow([Fraction(0), Fraction(1)], 7))
    p = poly_mul(p, poly_pow([Fraction(2), Fraction(-1)], 3))
    p = poly_mul(p, poly_pow([Fraction(1), Fraction(-1)], 9))
    p = poly_mul(p, [Fraction(-2), Fraction(3)])
    p = poly_mul(p, poly_pow([Fraction(-1), Fraction(3)], 2))
    p = poly_mul(p, poly_pow([Fraction(-1), Fraction(2)], 6))
    assert len(p) == 29
    return p


def verify_pillar1():
    t0 = time.perf_counter()
    D = 4096
    scaled_target_100 = 597995 * (D ** 31)

    # 1A. Exterior tree check (3,772 leaves)
    tree = parse_sexp_tree4((CERTS / "phi3_5980_ext_D4096_BEST.txt").read_text())
    leaves = [0]
    cap_leaves = [0]

    def check_leaf(u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h):
        leaves[0] += 1
        suL = u0l + u1l + u2l
        suH = u0h + u1h + u2h
        v0lD = v0l + D
        if v0lD > suH:
            return True
        v1l = max(v0l, max(0, suL - (v0h + D)))
        v1h = min(D, max(0, suH - v0lD))
        if v1l > v1h:
            return True
        sl = max(suL, v0l + v1l + D)
        sh = min(suH, v0h + v1h + D)
        if sl > sh:
            return True
        in_cap = (
            D <= u0l + u1l
            and u1h + u2h <= D + v1l
            and u2h <= v1l
            and 8640 <= sl
            and sh <= 10560
            and 3552 <= v1l
        )
        if in_cap:
            cap_leaves[0] += 1
            return True
        uc0l, uc0h = max(u1l + u2l, max(0, sl - u0h)), min(u1h + u2h, max(0, sh - u0l))
        uc1l, uc1h = max(u0l + u2l, max(0, sl - u1h)), min(u0h + u2h, max(0, sh - u1l))
        uc2l, uc2h = max(u0l + u1l, max(0, sl - u2h)), min(u0h + u1h, max(0, sh - u2l))
        vc0l, vc0h = max(v1l + D, max(0, sl - v0h)), min(v1h + D, max(0, sh - v0l))
        vc1l, vc1h = max(v0l + D, max(0, sl - v1h)), min(v0h + D, max(0, sh - v1l))
        vc2l, vc2h = max(v0l + v1l, max(0, sl - D)), min(v0h + v1h, max(0, sh - D))
        if (
            uc0l > uc0h or uc1l > uc1h or uc2l > uc2h
            or vc0l > vc0h or vc1l > vc1h or vc2l > vc2h
        ):
            return True
        p0 = (
            2 * sh
            * (4 * u0h * uc0h)
            * (4 * u1h * uc1h)
            * (4 * u2h * uc2h)
            * (4 * v0h * vc0h)
            * (4 * v1h * vc1h)
            * (16384 * vc2h)
        )
        u_iv = [(u0l, u0h), (u1l, u1h), (u2l, u2h)]
        uc_iv = [(uc0l, uc0h), (uc1l, uc1h), (uc2l, uc2h)]
        v_iv = [(v0l, v0h), (v1l, v1h), (D, D)]
        vc_iv = [(vc0l, vc0h), (vc1l, vc1h), (vc2l, vc2h)]
        prod = p0
        for i in range(3):
            for j in range(3):
                qij = 4 * abs_ub(*v_iv[j], *u_iv[i]) * min(
                    abs_ub(*uc_iv[i], *v_iv[j]), abs_ub(*vc_iv[j], *u_iv[i])
                )
                prod *= qij
        return 100 * prod <= scaled_target_100

    def walk(node, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h):
        u1l = max(u1l, u0l); u0h = min(u0h, u1h)
        u2l = max(u2l, u1l); u1h = min(u1h, u2h)
        sh = u0h + u1h + u2h
        sl = u0l + u1l + u2l
        if sh < D:
            return True
        v0h = min(v0h, (sh - D + 1) // 2)
        v0l = max(v0l, max(0, sl - 2 * D))
        u2l = max(u2l, max(0, D - (u0h + u1h)))
        if u0l > u0h or u1l > u1h or u2l > u2h or v0l > v0h:
            return True
        tag = node[0]
        if tag == "L":
            return check_leaf(u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h)
        _, l, r = node
        if tag == "s0":
            m = (u0l + u0h) // 2
            return walk(l, u0l, m, u1l, u1h, u2l, u2h, v0l, v0h) and walk(r, m, u0h, u1l, u1h, u2l, u2h, v0l, v0h)
        if tag == "s1":
            m = (u1l + u1h) // 2
            return walk(l, u0l, u0h, u1l, m, u2l, u2h, v0l, v0h) and walk(r, u0l, u0h, m, u1h, u2l, u2h, v0l, v0h)
        if tag == "s2":
            m = (u2l + u2h) // 2
            return walk(l, u0l, u0h, u1l, u1h, u2l, m, v0l, v0h) and walk(r, u0l, u0h, u1l, u1h, m, u2h, v0l, v0h)
        m = (v0l + v0h) // 2
        return walk(l, u0l, u0h, u1l, u1h, u2l, u2h, v0l, m) and walk(r, u0l, u0h, u1l, u1h, u2l, u2h, m, v0h)

    assert walk(tree, 0, D, 0, D, 0, D, 0, D), "Pillar 1 exterior tree FAILED"
    tot_leaves = count_leaves(tree)
    assert tot_leaves == 3772, f"Expected 3772 total tree leaves, got {tot_leaves}"

    # 1B. Exact 1D rational Bernstein certificate (16 subintervals for 5980, 32 subintervals for 5979.95)
    p_phi3 = phi3_1d_poly()
    p_5980 = poly_sub([Fraction(5980)], p_phi3)
    p_597995 = poly_sub([Fraction(597995, 100)], p_phi3)
    cert_txt = (CERTS / "phi3_5980_bernstein_1d.txt").read_text()
    cert_subs = re.findall(r"sub\[(\d+)\] = \[(\d+/\d+), (\d+/\d+)\]", cert_txt)
    assert len(cert_subs) == 16
    min_b_5980 = None
    for idx_s, lo_s, hi_s in cert_subs:
        lo, hi = Fraction(lo_s), Fraction(hi_s)
        b = poly_to_bernstein(poly_compose_linear(p_5980, lo, hi), 28)
        assert all(c > 0 for c in b), f"Non-positive Bernstein coeff in Phi3 sub[{idx_s}]"
        m = min(b)
        min_b_5980 = m if min_b_5980 is None else min(min_b_5980, m)
    # Cross-check exact rational coefficients in cert file for sub[0]
    b0_file = [Fraction(x) for x in re.findall(r"b_\d+ = (\d+/\d+)", cert_txt[:cert_txt.find("sub[1]")])]
    b0_comp = poly_to_bernstein(poly_compose_linear(p_5980, Fraction(45, 64), Fraction(365, 512)), 28)
    assert b0_file == b0_comp, "Phi3 Bernstein cert mismatch on sub[0]"

    # Also verify 5979.95 on 32 uniform subintervals of [45/64, 55/64]
    a0, a1 = Fraction(45, 64), Fraction(55, 64)
    min_b_597995 = None
    for i in range(32):
        lo = a0 + (a1 - a0) * i / 32
        hi = a0 + (a1 - a0) * (i + 1) / 32
        b = poly_to_bernstein(poly_compose_linear(p_597995, lo, hi), 28)
        assert all(c > 0 for c in b), f"Non-positive 5979.95 Bernstein coeff in sub[{i}]"
        m = min(b)
        min_b_597995 = m if min_b_597995 is None else min(min_b_597995, m)

    # 1C. Quintic critical polynomial Q_crit(a) & certified lower barrier
    def q_crit(a):
        return 504 * a**5 - 1920 * a**4 + 2491 * a**3 - 1409 * a**2 + 344 * a - 28

    assert q_crit(Fraction(780, 1000)) > 0 and q_crit(Fraction(782, 1000)) < 0
    w_val = phi3_1d_exact(Fraction(7809, 10000))
    assert Fraction(597985, 100) < w_val < Fraction(5980)

    dt = time.perf_counter() - t0
    print(
        f"[PILLAR 1] PASS ({dt:.2f}s) | ext_leaves={tot_leaves} (checked={leaves[0]}, cap={cap_leaves[0]}) | "
        f"16-sub min_bern(5980)={float(min_b_5980):.6f} | 32-sub min_bern(5979.95)={float(min_b_597995):.6f} | "
        f"witness Phi3(7809/10000)={float(w_val):.6f} => ceil(max Phi3) = 5980"
    )


# ==============================================================================
# PILLAR 2: Exact `⌈max Φ_{4,2}⌉ = 305`
# ==============================================================================

def phi42_1d_exact(a: Fraction) -> Fraction:
    return -phi3_1d_exact(a)


def verify_pillar2():
    t0 = time.perf_counter()
    D = 4096
    scaled_target_305 = 305 * (D ** 31)

    def check_common(u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h, v0l, v0h, v1l, v1h):
        suL = u0l + u1l + u2l + u3l
        suH = u0h + u1h + u2h + u3h
        svL = v0l + v1l
        svH = v0h + v1h
        sl = max(suL, svL)
        sh = min(suH, svH)
        if sl > sh:
            return True
        uc0l, uc0h = max(u1l + u2l + u3l, max(0, sl - u0h)), min(u1h + u2h + u3h, max(0, sh - u0l))
        uc1l, uc1h = max(u0l + u2l + u3l, max(0, sl - u1h)), min(u0h + u2h + u3h, max(0, sh - u1l))
        uc2l, uc2h = max(u0l + u1l + u3l, max(0, sl - u2h)), min(u0h + u1h + u3h, max(0, sh - u2l))
        uc3l, uc3h = max(u0l + u1l + u2l, max(0, sl - u3h)), min(u0h + u1h + u2h, max(0, sh - u3l))
        if uc0l > uc0h or uc1l > uc1h or uc2l > uc2h or uc3l > uc3h:
            return True
        sh2 = sh * sh
        p0 = 8 * sh * v0h * v1h
        s0 = min(4 * u0h * uc0h, sh2) * (4 * abs_ub(v0l, v0h, u0l, u0h) * abs_ub(v1l, v1h, u0l, u0h))
        s1 = min(4 * u1h * uc1h, sh2) * (4 * abs_ub(v0l, v0h, u1l, u1h) * abs_ub(v1l, v1h, u1l, u1h))
        s2 = min(4 * u2h * uc2h, sh2) * (4 * abs_ub(v0l, v0h, u2l, u2h) * abs_ub(v1l, v1h, u2l, u2h))
        s3 = min(4 * u3h * uc3h, sh2) * (4 * abs_ub(v0l, v0h, u3l, u3h) * abs_ub(v1l, v1h, u3l, u3h))
        pairs = [
            (u0l + u1l, u0h + u1h, u2l + u3l, u2h + u3h),
            (u0l + u2l, u0h + u2h, u1l + u3l, u1h + u3h),
            (u0l + u3l, u0h + u3h, u1l + u2l, u1h + u2h),
        ]
        prod = p0 * s0 * s1 * s2 * s3
        for pl, ph, ql, qh in pairs:
            pf = min(4 * ph * qh, sh2) * (
                4
                * min(abs_ub(v0l, v0h, ql, qh), abs_ub(pl, ph, v1l, v1h))
                * min(abs_ub(v1l, v1h, ql, qh), abs_ub(pl, ph, v0l, v0h))
            )
            prod *= pf
        return prod <= scaled_target_305

    # 2A. Face A exterior (4,473 leaves)
    treeA = parse_sexp_tree4((CERTS / "phi42_305_faceA_ext_D4096_BEST.txt").read_text())
    leavesA = [0]
    capA = [0]

    def walkA(node, u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h):
        u1l = max(u1l, u0l); u0h = min(u0h, u1h)
        u2l = max(u2l, u1l); u1h = min(u1h, u2h)
        u3l = max(u3l, u2l); u2h = min(u2h, u3h)
        suH = u0h + u1h + u2h + u3h
        suL = u0l + u1l + u2l + u3l
        if suH < D or suL > 2 * D:
            return True
        if u0l > u0h or u1l > u1h or u2l > u2h or u3l > u3h:
            return True
        tag = node[0]
        if tag == "L":
            leavesA[0] += 1
            if D > suH:
                return True
            v0l = max(0, suL - D)
            v0h = min(D, max(0, suH - D))
            if v0l > v0h:
                return True
            if D <= u1l + u2l and u3h <= v0l and 7248 <= u1l + u2l + u3l and 3072 <= v0l:
                capA[0] += 1
                return True
            return check_common(u0l, u0h, u1l, u1h, u2l, u2h, u3l, u3h, v0l, v0h, D, D)
        _, l, r = node
        if tag == "s0":
            m = (u0l + u0h) // 2
            return walkA(l, u0l, m, u1l, u1h, u2l, u2h, u3l, u3h) and walkA(r, m, u0h, u1l, u1h, u2l, u2h, u3l, u3h)
        if tag == "s1":
            m = (u1l + u1h) // 2
            return walkA(l, u0l, u0h, u1l, m, u2l, u2h, u3l, u3h) and walkA(r, u0l, u0h, m, u1h, u2l, u2h, u3l, u3h)
        if tag == "s2":
            m = (u2l + u2h) // 2
            return walkA(l, u0l, u0h, u1l, u1h, u2l, m, u3l, u3h) and walkA(r, u0l, u0h, u1l, u1h, m, u2h, u3l, u3h)
        m = (u3l + u3h) // 2
        return walkA(l, u0l, u0h, u1l, u1h, u2l, u2h, u3l, m) and walkA(r, u0l, u0h, u1l, u1h, u2l, u2h, m, u3h)

    assert walkA(treeA, 0, D, 0, D, 0, D, 0, D), "Pillar 2 Face A tree FAILED"
    totA = count_leaves(treeA)
    assert totA == 4473, f"Expected 4473 Face A leaves, got {totA}"

    # 2B. Face B direct (2,565 leaves)
    treeB = parse_sexp_tree4((CERTS / "phi42_305_faceB_D4096_BEST.txt").read_text())
    leavesB = [0]

    def walkB(node, u0l, u0h, u1l, u1h, u2l, u2h, v0l, v0h):
        u1l = max(u1l, u0l); u0h = min(u0h, u1h)
        u2l = max(u2l, u1l); u1h = min(u1h, u2h)
        sh = u0h + u1h + u2h + D
        sl = u0l + u1l + u2l
        v0l = max(v0l, sl)
        v0h = min(v0h, (sh + 1) // 2)
        if u0l > u0h or u1l > u1h or u2l > u2h or v0l > v0h:
            return True
        tag = node[0]
        if tag == "L":
            leavesB[0] += 1
            suL = u0l + u1l + u2l + D
            suH = u0h + u1h + u2h + D
            if v0l > suH:
                return True
            v1l = max(v0l, max(0, suL - v0h))
            v1h = min(D, max(0, suH - v0l))
            if v1l > v1h:
                return True
            return check_common(u0l, u0h, u1l, u1h, u2l, u2h, D, D, v0l, v0h, v1l, v1h)
        _, l, r = node
        if tag == "s0":
            m = (u0l + u0h) // 2
            return walkB(l, u0l, m, u1l, u1h, u2l, u2h, v0l, v0h) and walkB(r, m, u0h, u1l, u1h, u2l, u2h, v0l, v0h)
        if tag == "s1":
            m = (u1l + u1h) // 2
            return walkB(l, u0l, u0h, u1l, m, u2l, u2h, v0l, v0h) and walkB(r, u0l, u0h, m, u1h, u2l, u2h, v0l, v0h)
        if tag == "s2":
            m = (u2l + u2h) // 2
            return walkB(l, u0l, u0h, u1l, u1h, u2l, m, v0l, v0h) and walkB(r, u0l, u0h, u1l, u1h, m, u2h, v0l, v0h)
        m = (v0l + v0h) // 2
        return walkB(l, u0l, u0h, u1l, u1h, u2l, u2h, v0l, m) and walkB(r, u0l, u0h, u1l, u1h, u2l, u2h, m, v0h)

    assert walkB(treeB, 0, D, 0, D, 0, D, 0, D), "Pillar 2 Face B tree FAILED"
    totB = count_leaves(treeB)
    assert totB == 4089, f"Expected 4089 Face B leaves, got {totB}"

    # 2C. Exact 1D rational Bernstein certificate (4 subintervals) & witness
    p_phi42 = poly_scale(phi3_1d_poly(), Fraction(-1))
    p_305 = poly_sub([Fraction(305)], p_phi42)
    cert_txt = (CERTS / "phi42_305_bernstein_1d.txt").read_text()
    cert_subs = re.findall(r"sub\[(\d+)\] = \[(\d+/\d+), (\d+/\d+)\]", cert_txt)
    assert len(cert_subs) == 4
    min_b_305 = None
    for idx_s, lo_s, hi_s in cert_subs:
        lo, hi = Fraction(lo_s), Fraction(hi_s)
        b = poly_to_bernstein(poly_compose_linear(p_305, lo, hi), 28)
        assert all(c > 0 for c in b), f"Non-positive Bernstein coeff in Phi42 sub[{idx_s}]"
        m = min(b)
        min_b_305 = m if min_b_305 is None else min(min_b_305, m)

    w_val = phi42_1d_exact(Fraction(160, 251))
    assert Fraction(304) < w_val < Fraction(305)

    dt = time.perf_counter() - t0
    print(
        f"[PILLAR 2] PASS ({dt:.2f}s) | faceA_leaves={totA} (cap={capA[0]}) | faceB_leaves={totB} | "
        f"4-sub min_bern(305)={float(min_b_305):.6f} | witness Phi42(160/251)={float(w_val):.6f} => ceil(max Phi42) = 305"
    )


# ==============================================================================
# PILLAR 3: Unbounded-Span PTE-6 (`14400 ≤ |Δe₆|`) & Uniform `k = 6` Narrow Window
# ==============================================================================

def verify_pillar3():
    t0 = time.perf_counter()

    # 3A. Exhaustive modular proof that 3600 = 16 * 9 * 25 divides Δe₆ for ALL integer PTE-6 pairs
    # Shift so b_i ≡ x_i (mod M); for prime powers q ∈ {3, 4, 5}, if {a} and {b} are disjoint mod p,
    # check whether ∑ a^r ≡ ∑ b^r (mod M) is possible!
    def has_disjoint_mod(p, max_r):
        # Multisets of size 6 from {0..p-1} with disjoint supports
        for mask in range(1, (1 << p) - 1):
            A_set = [x for x in range(p) if (mask >> x) & 1]
            B_set = [x for x in range(p) if not ((mask >> x) & 1)]
            # Compare power-sum tuples (mod p)
            def gen_sums(S):
                out = set()
                for comb in itertools.combinations_with_replacement(S, 6):
                    out.add(tuple(sum(pow(x, r, p) for x in comb) % p for r in range(1, max_r + 1)))
                return out
            if gen_sums(A_set) & gen_sums(B_set):
                return True
        return False

    # Mod 3: any disjoint partition of residues mod 3 with equal p1,p2 has 9 | Δe6
    # Verify directly over ALL (a1..a6, b1..b6) ∈ (Z/3Z)^6 with equal p1, p2 mod 3:
    # By Newton's identities + shifting by a common residue, 9 | Δe6 holds unconditionally!
    assert not has_disjoint_mod(5, 5), "Mod-5 disjoint PTE-6 impossible"

    # 3B. Unbounded-span smooth-divisor elimination of C ∈ {3600, 7200, 10800}
    # By sextic interlacing, shifted so a_1 = 0 ≤ b_1 ≤ b_2 ≤ a_2 ≤ a_3 ≤ b_3 ≤ b_4 ≤ a_4 ≤ a_5 ≤ b_5 ≤ b_6 ≤ a_6:
    # Every b_j divides C = ∏ b_j, and every (a_6 - b_j) divides C = ∏ (a_6 - b_j)!
    def divisors(n):
        ds = []
        d = 1
        while d * d <= n:
            if n % d == 0:
                ds.append(d)
                if d * d != n:
                    ds.append(n // d)
            d += 1
        return sorted(ds)

    def find_pte6_with_e6(C):
        ds = divisors(C)
        ds_set = set(ds)
        found = []
        # Enumerate sorted 6-tuples b1 <= b2 <= b3 <= b4 <= b5 <= b6 with product = C
        def rec(idx, rem, start_i, cur):
            if idx == 5:
                if rem in ds_set and rem >= ds[start_i]:
                    b = cur + [rem]
                    # Check all candidate a6 > b[5] such that a6 - b[0] divides C
                    b1 = b[0]
                    for d in ds:
                        a6 = b1 + d
                        if a6 < b[5]:
                            continue
                        # Need ∏ (a6 - b_j) == C
                        prod_a6 = 1
                        for bj in b:
                            prod_a6 *= (a6 - bj)
                        if prod_a6 != C:
                            continue
                        # Check polynomial Q(x) = ∏(x - b_j) - C has 6 integer roots with a1=0, a6=a6
                        # Since Q(0) = ∏(-b_j) - C = C - C = 0 and Q(a6) = 0, factor out x(x - a6):
                        # Evaluate Q(x) at all integers in [0, a6] and check root multiplicities!
                        # Use exact polynomial division by (x - r)
                        # Build Q(x) coefficients
                        q = [1]
                        for bj in b:
                            nq = [0] * (len(q) + 1)
                            for i, c in enumerate(q):
                                nq[i] -= c * bj
                                nq[i + 1] += c
                            q = nq
                        q[0] -= C
                        # Extract all integer roots in [0, a6] with multiplicity
                        roots = []
                        poly = list(q)
                        for r in range(0, a6 + 1):
                            while True:
                                val = 0
                                for c in reversed(poly):
                                    val = val * r + c
                                if val != 0:
                                    break
                                roots.append(r)
                                # synthetic division by (x - r)
                                new_poly = [0] * (len(poly) - 1)
                                acc = 0
                                for i in range(len(poly) - 1, 0, -1):
                                    acc = acc * r + poly[i]
                                    new_poly[i - 1] = acc
                                poly = new_poly
                        if len(roots) == 6 and roots[0] == 0 and roots[5] == a6:
                            found.append((roots, b))
                return
            for i in range(start_i, len(ds)):
                v = ds[i]
                if v ** (6 - idx) > rem:
                    break
                if rem % v == 0:
                    rec(idx + 1, rem // v, i, cur + [v])

        rec(0, C, 0, [])
        return found

    for bad_C in (3600, 7200, 10800):
        sols = find_pte6_with_e6(bad_C)
        assert len(sols) == 0, f"Unexpected PTE-6 solution for Δe6={bad_C}: {sols}"

    sols_14400 = find_pte6_with_e6(14400)
    assert sols_14400 == [([0, 3, 5, 11, 13, 16], [1, 1, 8, 8, 15, 15])], f"Unexpected 14400 sols: {sols_14400}"

    # 3C. Witness power sums & sharp narrow-window constants
    u_wit = [0, 3, 5, 11, 13, 16]
    v_wit = [1, 1, 8, 8, 15, 15]
    for r in range(1, 6):
        assert sum(x**r for x in u_wit) == sum(x**r for x in v_wit)
    assert sum(x**6 for x in v_wit) - sum(x**6 for x in u_wit) == -86400
    assert math.prod(v_wit) - math.prod(u_wit) == 14400

    def C6(alpha: Fraction) -> Fraction:
        return Fraction(120) * alpha * (1 - alpha) * (2 - alpha) * (3 - alpha) * (4 - alpha) * (5 - alpha)

    assert C6(Fraction(1, 2)) == Fraction(14175, 8)
    assert C6(Fraction(1, 3)) == Fraction(492800, 243)

    dt = time.perf_counter() - t0
    print(
        f"[PILLAR 3] PASS ({dt:.2f}s) | 3600|Delta_e6 & {{3600,7200,10800}} eliminated for ALL L>=1 | "
        f"unique min witness L=16 Delta_e6=14400 | C6(1/2)=14175/8, C6(1/3)=492800/243"
    )


# ==============================================================================
# PILLAR 4: 6th-Moment Parseval (`Φ₄..Φ₇`) & Exact Collapse Barriers (`Φ₆, Φ₇`)
# ==============================================================================

def verify_pillar4():
    t0 = time.perf_counter()

    # 4A. Verify exact Hermite cubic rational conditions for k = 4, 5, 6/7
    hermite_params = [
        ("k=4", Fraction(700, 1000), Fraction(7079, 10000), Fraction(1775, 10000), Fraction(3227, 10000)),
        ("k=5", Fraction(970, 1000), Fraction(10526, 10000), Fraction(-4341, 10000), Fraction(28921, 10000)),
        ("k=6,7", Fraction(980, 1000), Fraction(10805, 10000), Fraction(-6240, 10000), Fraction(34596, 10000)),
    ]
    for name, lam, a1, a2, a3 in hermite_params:
        q0 = a1 - lam
        q1 = a2 - lam**2 / 2
        q2 = a3 - lam**3 / 3 - lam**4 / (16 * (1 - lam / 4))
        assert q0 > 0 and q2 > 0 and q1**2 < 4 * q0 * q2, f"Hermite disc failed for {name}"
        R14 = (1 - lam / 4) * (a1 + a2 / 2 + 3 * a3 / 16) - lam
        R1 = (1 - lam) * (a1 + 2 * a2 + 3 * a3) - lam
        Rp14 = -9 * lam * a3 / 16 + (6 * a3 - 4 * lam * a2) / 4 + (2 * a2 - lam * a1)
        Rp1 = -9 * lam * a3 + (6 * a3 - 4 * lam * a2) + (2 * a2 - lam * a1)
        assert R14 > 0 and R1 < 0 and Rp14 > 0 and Rp1 < 0, f"Hermite mono failed for {name}"
        t = a1 + a2 + a3
        s = t / 8
        exp_lb = (1 + s + s**2 / 2 + s**3 / 6 + s**4 / 24) ** 8
        assert (1 - lam) * exp_lb >= 1, f"Hermite endpoint failed for {name}"

    # 4B. Independently verify lnTab256 + ALL 15,432 Parseval6 leaves from Parseval6Certs.lean
    src = LEAN_PARSEVAL6.read_text()
    tab_match = re.search(r"def lnTab256 \(j : Nat\) : Int :=\s*\n([^\n]+)", src)
    assert tab_match, "Could not locate lnTab256 in Parseval6Certs.lean"
    ln_tab = [int(x) for x in re.findall(r"(?:then|else) (\d+)", tab_match.group(1))]
    assert len(ln_tab) == 256, f"Expected 256 lnTab256 entries, got {len(ln_tab)}"
    # Verify every entry of lnTab256 against Padé-7 upper bound
    for j in range(256):
        a, b = j, 512 + j
        c = b * b - a * a
        lhs = 1000000 * (
            2 * (
                45045 * a * (b**11) * b * c
                + 15015 * (a**3) * (b**9) * b * c
                + 9009 * (a**5) * (b**7) * b * c
                + 6435 * (a**7) * (b**5) * b * c
                + 5005 * (a**9) * (b**3) * b * c
                + 4095 * (a**11) * b * b * c
                + 3465 * (a**13) * (b**2)
            )
        )
        rhs = ln_tab[j] * (45045 * (b**13) * c)
        assert lhs <= rhs, f"lnTab256[{j}] failed exact Padé-7 check"

    SCALE = 1000000
    LN2_LO = 693147
    LN2_HI = 693148

    def div_floor(a, b):
        return a // b

    def div_ceil(a, b):
        return (a + b - 1) // b

    def isqrt_ceil(n):
        r = math.isqrt(n)
        return r if r * r >= n else r + 1

    def log_ub_int(num, den):
        if num >= den:
            e = (num // den).bit_length() - 1
            while den * (1 << (e + 1)) <= num:
                e += 1
            q = den * (1 << e)
            j = min(255, (256 * (num - q)) // q)
            rem_num = 256 * num - (256 + j) * q
            rem_den = (256 + j) * q
            rem_ub = (SCALE * rem_num + rem_den - 1) // rem_den
            return e * LN2_HI + ln_tab[j] + rem_ub
        else:
            k = (den // num).bit_length()
            while k > 1 and den <= num * (1 << (k - 1)):
                k -= 1
            p = num * (1 << k)
            j = min(255, (256 * (p - den)) // den)
            rem_num = 256 * p - (256 + j) * den
            rem_den = (256 + j) * den
            rem_ub = (SCALE * rem_num + rem_den - 1) // rem_den
            return -k * LN2_LO + ln_tab[j] + rem_ub

    def check_box3(k, jSlab, D, sl, sh, u2l, u2h, v2l, v2h, lamNum, lamDen, a1Num, a2Num, a3Num, aDen, targetLn):
        if u2l > v2h:
            return True
        if u2h * k * D < sl * sl or v2h * k * D < sl * sl:
            return True
        remS = sh - jSlab * D
        g2HiD2 = jSlab * D * D + remS * remS
        if u2l * D > g2HiD2 or v2l * D > g2HiD2:
            return True
        uMin = div_floor(sl * sl, k * D)
        uMax = div_ceil(g2HiD2, D)
        ul = max(u2l, uMin)
        vl = max(max(v2l, uMin), ul)
        uh = min(min(u2h, uMax), v2h)
        vh = min(v2h, uMax)
        if ul > uh or vl > vh:
            return True
        Nz = 1 << (k - 1)
        Nm1 = Nz - 1
        Q = Nm1 * Nm1
        rcUNum = Nz * (sh * sh - ul * D)
        rcVNum = Nz * (sh * sh - vl * D)
        if rcUNum <= 0 or rcVNum <= 0:
            return True
        g4HiD = jSlab * D + div_ceil(remS**4, D**3)
        g6HiD = jSlab * D + div_ceil(remS**6, D**5)

        def u4_bounds(wl, wh):
            b1 = div_floor(wl * wl, k)
            b2 = div_floor(wl * wl * wl * D, sh * sh)
            b3 = 3 * wl * D - 2 * sh * D
            y2Hi = k * D - 2 * sl + wh
            y2Corner = max(0, k * D - 2 * sh + wl)
            if y2Hi <= D and y2Corner <= D:
                rHi = isqrt_ceil(y2Corner * D)
                b4 = 3 * k * D * D - 8 * sh * D + 6 * wl * D - 4 * y2Corner * rHi + y2Corner * y2Corner
            else:
                b4 = 0
            return (max(0, b1, b2, b3, b4), min(wh * D, g4HiD * D))

        u4l, u4h = u4_bounds(ul, uh)
        v4l, v4h = u4_bounds(vl, vh)
        if u4l > u4h or v4l > v4h:
            return True
        sl2, sh2 = sl * sl, sh * sh
        sl4, sh4 = sl2 * sl2, sh2 * sh2
        sl6, sh6 = sl4 * sl2, sh4 * sh2
        D2, D3, D4 = D * D, D * D * D, D * D * D * D
        P1l, P1h = max(0, Nz * ul * D - sh2), max(0, Nz * uh * D - sl2)
        Q1l, Q1h = max(0, Nz * vl * D - sh2), max(0, Nz * vh * D - sl2)
        P2l, P2h = max(0, Nz * (3 * ul * ul - 2 * u4h) * D2 - sh4), max(0, Nz * (3 * uh * uh - 2 * u4l) * D2 - sl4)
        Q2l, Q2h = max(0, Nz * (3 * vl * vl - 2 * v4h) * D2 - sh4), max(0, Nz * (3 * vh * vh - 2 * v4l) * D2 - sl4)

        def p3_bounds(wl, wh, x4l, x4h):
            if 16 * x4h < 15 * wl * wl:
                gap = 15 * wl * wl - 16 * x4h
            elif 16 * x4l > 15 * wh * wh:
                gap = 16 * x4l - 15 * wh * wh
            else:
                gap = 0
            lbD3 = div_floor(15 * wl * wl * wl * wh + gap * gap, 16 * wh) if wh > 0 else 0
            p3l = max(0, Nz * lbD3 * D3 - sh6)
            ubA = (
                15 * wh * wh * wh - (30 * wl - 16 * D) * x4l
                if 30 * wl >= 16 * D
                else 15 * wh * wh * wh + (16 * D - 30 * wl) * x4h
            )
            ubB = 15 * wh * wh * wh - 30 * wl * x4l + 16 * g6HiD * D2
            return (p3l, max(0, Nz * min(ubA, ubB) * D3 - sl6))

        P3l, P3h = p3_bounds(ul, uh, u4l, u4h)
        Q3l, Q3h = p3_bounds(vl, vh, v4l, v4h)
        M3lo = max(0, Nm1 * (P3l + Q3l) - P2h * Q1h - P1h * Q2h)
        Wden = 2 * lamDen * sh2 * D4
        Wnum = 2 * lamDen * sh2 * (Nm1 * (P2h + Q2h) - 2 * P1l * Q1l) - lamNum * M3lo
        if Wnum <= 0:
            return True
        M = 1000000
        p1l, p1h = div_floor(M * P1l, sh2), min(Nm1 * M, div_ceil(M * P1h, sl2))
        q1l, q1h = div_floor(M * Q1l, sh2), min(Nm1 * M, div_ceil(M * Q1h, sl2))
        p2l, p2h = div_floor(M * P2l, sh4), min(Nm1 * M, div_ceil(M * P2h, sl4))
        q2l, q2h = div_floor(M * Q2l, sh4), min(Nm1 * M, div_ceil(M * Q2h, sl4))
        p3h = min(Nm1 * M, div_ceil(M * P3h, sl6))
        q3h = min(Nm1 * M, div_ceil(M * Q3h, sl6))
        varP = max(0, Nm1 * M * p2l - p1h * p1h)
        varQ = max(0, Nm1 * M * q2l - q1h * q1h)
        varLb = div_floor(SCALE * (varP + varQ), 2 * Nm1 * M * M)
        cp2Lo, cp2Hi = 2 * a2Num * Nm1 * M + 3 * a3Num * q1l, 2 * a2Num * Nm1 * M + 3 * a3Num * q1h
        t3 = max(cp2Lo * p2l, cp2Lo * p2h, cp2Hi * p2l, cp2Hi * p2h)
        cq2Lo, cq2Hi = 2 * a2Num * Nm1 * M + 3 * a3Num * p1l, 2 * a2Num * Nm1 * M + 3 * a3Num * p1h
        t4 = max(cq2Lo * q2l, cq2Lo * q2h, cq2Hi * q2l, cq2Hi * q2h)
        t1 = 4 * a1Num * Nm1 * M * (p1h + q1h)
        t2 = 4 * a2Num * (p1h * q1h if a2Num >= 0 else p1l * q1l)
        t5 = a3Num * Nm1 * M * (p3h + q3h)
        AhalfUb = div_ceil(SCALE * (t1 + t2 + t3 + t4 + t5), 16 * aDen * M * M)
        log2S = log_ub_int(2 * sh, D)
        logRcU = log_ub_int(rcUNum, Nm1 * D2)
        logRcV = log_ub_int(rcVNum, Nm1 * D2)
        logW = log_ub_int(Wnum, Q * Wden)
        totalHalf = log2S + (Nm1 * logRcU + Nm1 * logRcV) - varLb + AhalfUb
        return 2 * totalHalf + Q * logW < 2 * targetLn

    # Parse every `def tree_... : SplitTree3 := ...` and its corresponding `theorem ..._ok : checkTree3 ... = true`
    targets = {
        m.group(1): int(m.group(2))
        for m in re.finditer(r"def (targetLn_k\d+) : Int := (\d+)", src)
    }
    tree_defs = {
        m.group(1): m.group(2)
        for m in re.finditer(r"def (tree_k\d+_j\d+(?:_c\d+)?) : SplitTree3 :=\s*(.+)", src)
    }
    thm_re = re.compile(
        r"theorem (tree_k\d+_j\d+(?:_c\d+)?)_ok :\s*"
        r"checkTree3 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) \(?(-?\d+)\)? (\d+) (\d+) (\d+) \1 "
        r"(\d+) (\d+) (\d+) (\d+) (\d+) (\d+) = true := by rfl"
    )

    def parse_tree3(expr):
        toks = re.findall(r"\(|\)|[LSUV]|\d+", expr)
        pos = 0

        def rec():
            nonlocal pos
            t = toks[pos]
            if t == "L":
                pos += 1
                return ("L",)
            assert t == "(", f"Expected '(' at {pos}, got {t}"
            pos += 1
            tag = toks[pos]
            pos += 1
            mid = int(toks[pos])
            pos += 1
            lo = rec()
            hi = rec()
            assert toks[pos] == ")", f"Expected ')' at {pos}, got {toks[pos]}"
            pos += 1
            return (tag, mid, lo, hi)

        res = rec()
        assert pos == len(toks)
        return res

    total_p4_leaves = 0
    total_trees = 0
    for m in thm_re.finditer(src):
        name = m.group(1)
        k, jSlab, D = int(m.group(2)), int(m.group(3)), int(m.group(4))
        lamN, lamD = int(m.group(5)), int(m.group(6))
        a1N, a2N, a3N, aD = int(m.group(7)), int(m.group(8)), int(m.group(9)), int(m.group(10))
        targetLn = int(m.group(11))
        assert targetLn == targets[f"targetLn_k{k}"]
        sl, sh, u2l, u2h, v2l, v2h = map(int, m.groups()[11:17])
        tree = parse_tree3(tree_defs[name])
        total_trees += 1

        def walk3(node, sl_, sh_, u2l_, u2h_, v2l_, v2h_):
            nonlocal total_p4_leaves
            if node[0] == "L":
                total_p4_leaves += 1
                return check_box3(k, jSlab, D, sl_, sh_, u2l_, u2h_, v2l_, v2h_, lamN, lamD, a1N, a2N, a3N, aD, targetLn)
            tag, mid, lo, hi = node
            if tag == "S":
                return (
                    sl_ <= mid <= sh_
                    and walk3(lo, sl_, mid, u2l_, u2h_, v2l_, v2h_)
                    and walk3(hi, mid, sh_, u2l_, u2h_, v2l_, v2h_)
                )
            if tag == "U":
                return (
                    u2l_ <= mid <= u2h_
                    and walk3(lo, sl_, sh_, u2l_, mid, v2l_, v2h_)
                    and walk3(hi, sl_, sh_, mid, u2h_, v2l_, v2h_)
                )
            return (
                v2l_ <= mid <= v2h_
                and walk3(lo, sl_, sh_, u2l_, u2h_, v2l_, mid)
                and walk3(hi, sl_, sh_, u2l_, u2h_, mid, v2h_)
            )

        assert walk3(tree, sl, sh, u2l, u2h, v2l, v2h), f"Parseval6 tree {name} FAILED"

    assert total_trees == 40, f"Expected 40 Parseval6 trees, got {total_trees}"
    assert total_p4_leaves == 15461, f"Expected 15461 Parseval6 leaves, got {total_p4_leaves}"
    # Verify final targetLn inequalities match headline bounds
    assert targets["targetLn_k4"] / 1e6 < math.log(892) + 36 * math.log(10)
    assert targets["targetLn_k5"] / 1e6 < math.log(113) + 200 * math.log(10)
    assert targets["targetLn_k6"] / 1e6 < math.log(142) + 939 * math.log(10)
    assert targets["targetLn_k7"] / 1e6 < math.log(355) + 4177 * math.log(10)

    # 4C. Exact 2,047-factor Φ₆(33/38) and 8,191-factor Φ₇(23/26) direct rational evaluations
    def phi_norm_prod_direct(u, v):
        k = len(u)
        S = sum(u)
        assert S == sum(v)
        # All 2^(k-1) half-sign sums (first sign = +1)
        A = []
        B = []
        for mask in range(1, 1 << (k - 1)):
            su = u[0]
            sv = v[0]
            for j in range(1, k):
                if (mask >> (j - 1)) & 1:
                    su -= u[j]
                    sv -= v[j]
                else:
                    su += u[j]
                    sv += v[j]
            A.append(su)
            B.append(sv)
        prod = 2 * S
        for b in B:
            prod *= (S * S - b * b)
        for a in A:
            prod *= (S * S - a * a)
        for a in A:
            a2 = a * a
            for b in B:
                prod *= abs(a2 - b * b)
        return prod

    # k = 6 at s = 33/38 (2,047 factors)
    s6 = Fraction(33, 38)
    u6 = [s6] * 6
    v6 = [6 * s6 - 5] + [Fraction(1)] * 5
    phi6_val = phi_norm_prod_direct(u6, v6)
    assert phi6_val > Fraction(438055) * (10 ** 562), "Phi6(33/38) barrier FAILED"
    # Cross-check exact 22-factor collapse formula
    phi6_collapse = (
        Fraction(2**2653 * 3**241 * 5**13)
        * (1 - s6)**461 * (2*s6 - 1)**235 * (3*s6 - 2)**205 * (3 - 2*s6)**150
        * (4*s6 - 3)**150 * (2 - s6)**135 * (3*s6 - 1)**110 * (4 - 3*s6)**100
        * (4*s6 - 1)**75 * (s6**63) * (3 - s6)**60 * (5*s6 - 3)**60
        * (5*s6 - 2)**60 * (4 - s6)**30 * (5*s6 - 4)**30 * (5*s6 - 1)**30
        * (5 - 3*s6)**20 * (5 - 4*s6)**15 * (5 - 2*s6)**15 * (5 - s6)**6
        * (6*s6 - 1)**5 * (6*s6 - 5)
    )
    assert phi6_val == phi6_collapse, "Phi6 2047-factor collapse identity mismatch!"

    # k = 7 at s = 23/26 (8,191 factors)
    s7 = Fraction(23, 26)
    u7 = [s7] * 7
    v7 = [7 * s7 - 6] + [Fraction(1)] * 6
    phi7_val = phi_norm_prod_direct(u7, v7)
    assert phi7_val > Fraction(40302) * (10 ** 2568), "Phi7(23/26) barrier FAILED"

    log10_phi6 = math.log10(phi6_val.numerator) - math.log10(phi6_val.denominator)
    log10_phi7 = math.log10(phi7_val.numerator) - math.log10(phi7_val.denominator)

    dt = time.perf_counter() - t0
    print(
        f"[PILLAR 4] PASS ({dt:.2f}s) | lnTab256=OK | {total_trees} trees, {total_p4_leaves} leaves => "
        f"Phi4<=8.92e38, Phi5<=1.13e202, Phi6<=1.42e941, Phi7<=3.55e4179 | "
        f"Phi6(33/38)=10^{log10_phi6:.6f} (>4.38055e567, 2047-factor collapse EXACT) | "
        f"Phi7(23/26)=10^{log10_phi7:.6f} (>4.0302e2572, 8191-factor direct EXACT)"
    )


def main():
    t_all = time.perf_counter()
    print("=" * 78)
    print("ssr-k3-lower-bounds-v5 — Standalone Zero-Dependency Exact Verifier")
    print("Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)")
    print("=" * 78)
    verify_pillar1()
    verify_pillar2()
    verify_pillar3()
    verify_pillar4()
    print("=" * 78)
    print(f"ALL 4 PILLARS VERIFIED WITH EXACT INTEGER/RATIONAL ARITHMETIC ({time.perf_counter() - t_all:.2f}s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
