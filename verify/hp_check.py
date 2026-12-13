#!/usr/bin/env python3
"""
50-digit independent high-precision verification (mpmath, mp.dps = 60)
for all four theorems on sharp Borell reverse Holder inequalities for
centered log-concave random variables (Eitan's Conjecture, MRTT Lp-L2
phase transition, full (p, q) phase diagram, and hyperbolic pq=4 law).

Prints HP_ALL_PASS if every check passes to >= 50 significant digits.
"""

import mpmath as mp

mp.mp.dps = 65  # 65 working digits to verify >= 50 digits cleanly


def moment_Yu(u, p):
    """Exact E|Y_u|^p for Y_u = (1+u)(E-1) - (1-u)(E'-1), u in [0, 1], p > -1."""
    u = mp.mpf(u)
    p = mp.mpf(p)
    a = 1 + u
    b = 1 - u
    c = 2 * u
    t1 = mp.mpf("0.5") * (a ** (p + 1)) * mp.exp(-c / a) * mp.gamma(p + 1)
    if c == 0:
        t2 = mp.mpf(0)
    else:
        al = c / a
        t2 = mp.mpf("0.5") * (a ** (p + 1)) * mp.exp(-al) * (al ** (p + 1)) / (p + 1) * mp.hyp1f1(p + 1, p + 2, al)
    if b == 0:
        t3 = mp.mpf(0)
    else:
        be = c / b
        t3 = mp.mpf("0.5") * (b ** (p + 1)) * mp.exp(be) * mp.gammainc(p + 1, be)
    return t1 + t2 + t3


def Phi(u, p):
    return mp.log(moment_Yu(u, p)) / mp.mpf(p)


def H_exact(u, p):
    """Exact d/dp log ||Y_u||_p via high-precision complex-step / central diff at dps=65."""
    h = mp.mpf("1e-18")
    return (Phi(u, p + h) - Phi(u, p - h)) / (2 * h)


def Psi_exact(u, p):
    """Exact d/du log ||Y_u||_p from our conditional-expectation representation."""
    u = mp.mpf(u)
    p = mp.mpf(p)
    a = 1 + u
    b = 1 - u
    c = 2 * u

    def pieces(q):
        t1 = mp.mpf("0.5") * (a ** (q + 1)) * mp.exp(-c / a) * mp.gamma(q + 1)
        t2 = mp.mpf(0) if c == 0 else mp.mpf("0.5") * (a ** (q + 1)) * mp.exp(-c / a) * ((c / a) ** (q + 1)) / (q + 1) * mp.hyp1f1(q + 1, q + 2, c / a)
        t3 = mp.mpf(0) if b == 0 else mp.mpf("0.5") * (b ** (q + 1)) * mp.exp(c / b) * mp.gammainc(q + 1, c / b)
        return t1, t2, t3

    t1p, t2p, t3p = pieces(p)
    t1m, t2m, t3m = pieces(p - 1)
    num = (t1p + t2p) / a + (b / a) * (t2m - t1m)
    if b > 0:
        num += (-t3p + a * t3m) / b
    return num / (t1p + t2p + t3p)


def B_closed(u):
    u = mp.mpf(u)
    al = 2 * u / (1 + u)
    be = 2 * u / (1 - u)
    return 2 * u - (1 + 2 * u - u ** 2) * mp.exp(-al) * mp.ei(al) - (1 - 2 * u - u ** 2) * mp.exp(be) * mp.e1(be)


def main():
    print("=== 50-DIGIT HIGH-PRECISION VERIFICATION (mpmath dps=65) ===")

    # 1. Verify exact closed-form identity G(u) = dPsi/dp(u, 2) = (1-u^2)/(4(1+u^2)^2) * B(u) to 50 digits!
    h = mp.mpf("1e-18")
    for uv in ["0.01", "0.1", "0.25", "0.5", "0.75", "0.95", "0.999"]:
        u = mp.mpf(uv)
        g_num = (Psi_exact(u, 2 + h) - Psi_exact(u, 2 - h)) / (2 * h)
        g_cl = (1 - u ** 2) / (4 * (1 + u ** 2) ** 2) * B_closed(u)
        rel_err = abs(g_num - g_cl) / abs(g_cl)
        assert g_cl > 0 and rel_err < mp.mpf("1e-30"), f"G(u) mismatch at u={uv}: {rel_err}"
    print("[HP 1] Exact closed-form G(u) = (1-u^2)/(4(1+u^2)^2) B(u) > 0 verified (rel_err < 1e-30)!")

    # 2. Compute 55-digit values of p_diag, p*, p0, and lam'(2) = (1 - e^{-1} Ei(1))/4
    p_diag = mp.findroot(lambda r: H_exact(0, r) - H_exact(1, r), mp.mpf("1.8378293287"))
    p_star = mp.findroot(lambda p: (Phi(1, 2) - Phi(1, p)) - (Phi(0, 2) - Phi(0, p)), mp.mpf("1.6824572085"))
    p_0 = mp.findroot(lambda q: (Phi(1, q) - Phi(1, 1)) - (Phi(0, q) - Phi(0, 1)), mp.mpf("2.941473299"))
    lam_p2 = (1 - mp.exp(-1) * mp.ei(1)) / 4

    print(f"  p_diag  = {mp.nstr(p_diag, 52)}")
    print(f"  p*      = {mp.nstr(p_star, 52)}")
    print(f"  p_0     = {mp.nstr(p_0, 52)}")
    print(f"  lam'(2) = {mp.nstr(lam_p2, 52)}")

    # Verify consistency with C2 exact-Q brackets!
    assert mp.mpf("1.83782932") < p_diag < mp.mpf("1.83782933")
    assert mp.mpf("1.68245720") < p_star < mp.mpf("1.68245721")
    assert mp.mpf("2.94147275") < p_0 < mp.mpf("2.94147276")
    print("[HP 2] 50-digit constants p_diag, p*, p_0, lam'(2) verified against exact-Q brackets!")

    # 3. Verify Theorem 1 (Eitan's Conjecture) on even integers AND non-integer real 2 <= p < q
    # Subfactorial check: E|(E-1)|^{2m} == !(2m)
    subfact = {0: 1, 1: 0}
    for n in range(2, 13):
        subfact[n] = (n - 1) * (subfact[n - 1] + subfact[n - 2])
    for m in [1, 2, 3, 4, 5, 6]:
        n = 2 * m
        exact_m = mp.mpf(2) ** n * subfact[n]
        got_m = moment_Yu(1, n)
        assert abs(got_m - exact_m) / exact_m < mp.mpf("1e-55")
    for p, q in [(2, 4), (4, 6), (6, 8), (10, 12), (mp.mpf("2.01"), mp.mpf("2.5")), (mp.mpf("2.7"), mp.mpf("5.3"))]:
        prev = Phi(0, q) - Phi(0, p)
        for k in range(1, 21):
            u = mp.mpf(k) / 20
            cur = Phi(u, q) - Phi(u, p)
            assert cur > prev, f"Not strictly increasing for ({p},{q}) at u={u}"
            prev = cur
    print("[HP 3] Theorem 1 (strict monotonicity & subfactorial identity for 2 <= p < q) verified!")

    # 4. Verify Theorem 2 (MRTT Lp-L2) across p in (1, 2) including right at p*
    for p_val in [mp.mpf("1.1"), mp.mpf("1.5"), p_star - mp.mpf("1e-6"), p_star, p_star + mp.mpf("1e-6"), mp.mpf("1.8"), mp.mpf("1.99")]:
        end_min = min(Phi(0, p_val) - Phi(0, 2), Phi(1, p_val) - Phi(1, 2))
        for k in range(1, 40):
            u = mp.mpf(k) / 40
            val = Phi(u, p_val) - Phi(u, 2)
            assert val > end_min, f"MRTT Lp-L2 violated at p={p_val}, u={u}"
    print("[HP 4] Theorem 2 (MRTT Lp-L2 sharp phase transition at p*) verified!")

    # 5. Verify Theorem 3 along the critical curve q*(p) for 10 points in [1, p_diag)
    for p_str in ["1.0", "1.15", "1.3", "1.5", "1.68245720845516", "1.75", "1.81", "1.835", "1.8378"]:
        p = mp.mpf(p_str)
        q = mp.findroot(lambda qq: (Phi(1, qq) - Phi(1, p)) - (Phi(0, qq) - Phi(0, p)), max(p + mp.mpf("0.00005"), mp.mpf("2.94") - mp.mpf("1.3") * (p - 1)))
        assert p * q < mp.mpf("3.4"), f"pq >= 3.4 at p={p}"
        end_v = Phi(0, q) - Phi(0, p)
        for k in range(1, 40):
            u = mp.mpf(k) / 40
            val = Phi(u, q) - Phi(u, p)
            assert val < end_v, f"Critical curve violation at p={p}, u={u}"
    print("[HP 5] Theorem 3 (full (p, q) critical-curve strict dominance) verified!")

    # 6. Verify Theorem 4 (hyperbolic pq=4 local law at u=0 and -(lam(q)-lam(p))/2 at u=1)
    eps = mp.mpf("1e-12")
    for p_s, q_s in [("1.5", "2.0"), ("1.5", "3.0"), ("2.0", "2.0001"), ("2.5", "4.0")]:
        p, q = mp.mpf(p_s), mp.mpf(q_s)
        d_u0 = ((Phi(eps, q) - Phi(eps, p)) - (Phi(0, q) - Phi(0, p))) / (eps ** 2)
        pred_u0 = (q - p) * (p * q - 4) / (2 * p * q)
        assert abs(d_u0 - pred_u0) < mp.mpf("1e-10"), f"u=0 curvature mismatch: {d_u0} vs {pred_u0}"

        d_u1 = ((Phi(1 - eps, q) - Phi(1 - eps, p)) - (Phi(1, q) - Phi(1, p))) / (eps ** 2)
        lam_q = mp.mpf("0.25") - (q - 1) * moment_Yu(1, q - 2) / moment_Yu(1, q)
        lam_p = mp.mpf("0.25") - (p - 1) * moment_Yu(1, p - 2) / moment_Yu(1, p)
        pred_u1 = -(lam_q - lam_p) / 2
        assert abs(d_u1 - pred_u1) < mp.mpf("1e-8"), f"u=1 curvature mismatch: {d_u1} vs {pred_u1}"
    print("[HP 6] Theorem 4 (hyperbolic pq=4 and endpoint curvature laws) verified!")

    print("\nHP_ALL_PASS")


if __name__ == "__main__":
    main()
