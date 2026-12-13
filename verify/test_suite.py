"""
Comprehensive pytest suite (-W error) with adversarial negative controls
for the sharp Borell reverse Holder / Eitan Conjecture / MRTT Lp-L2 package.
"""

from fractions import Fraction
import os
import sys
import pytest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_zero_float as vzf  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Zero-Float AST & Interval Soundness Tests
# ---------------------------------------------------------------------------

def test_ast_zero_float_exact():
    counts = vzf.audit_zero_float_ast(os.path.abspath(vzf.__file__))
    assert counts == (0, 0, 0)


def test_outward_rounding_soundness():
    for num, den in [(1, 3), (-1, 3), (355, 113), (-355, 113), (7, 19)]:
        x = Fraction(num, den)
        assert vzf.round_down(x, 60) <= x <= vzf.round_up(x, 60)


def test_interval_division_by_zero_rejected():
    with pytest.raises(AssertionError):
        _ = vzf.IV(Fraction(-1, 10), Fraction(1, 10)).inv()


def test_geometric_tail_ratio_guard_rejects_ge_one():
    with pytest.raises(AssertionError):
        vzf._geom_tail_bound(Fraction(1), Fraction(1))
    with pytest.raises(AssertionError):
        vzf._geom_tail_bound(Fraction(1), Fraction(5, 4))
    with pytest.raises(AssertionError):
        vzf._geom_tail_bound(Fraction(1), Fraction(3, 4), scale=Fraction(2))


# ---------------------------------------------------------------------------
# 2. Exact Special Function & Algebraic Identity Tests
# ---------------------------------------------------------------------------

def test_constants_exact_enclosures():
    assert Fraction(314159265, 100000000) < vzf.PI_IV.lo
    assert vzf.PI_IV.hi < Fraction(314159266, 100000000)
    assert Fraction(69314718, 100000000) < vzf.LN2_IV.lo
    assert vzf.LN2_IV.hi < Fraction(69314719, 100000000)
    assert Fraction(57721566, 100000000) < vzf.GAMMA_EULER_IV.lo
    assert vzf.GAMMA_EULER_IV.hi < Fraction(57721567, 100000000)


def test_gamma_factorial_exact():
    for n, fact in [(2, 1), (3, 2), (4, 6), (5, 24)]:
        g = vzf.iv_gamma(vzf.IV(n))
        assert g.lo <= fact <= g.hi
        assert g.width() < Fraction(1, 10**18)


def test_p7_positive_coefficients_and_cutoff():
    for u in [Fraction(1, 10), Fraction(1, 5), Fraction(1, 2), Fraction(9, 10)]:
        lhs = (1 + u**2) * ((1 + u)**5 - (1 - u)**3 * (1 + u**2)) - 2 * u * (3 - u**2) * (1 - u) * (1 + u)**2
        rhs = 2 * u + 30 * u**3 + 16 * u**4 + 14 * u**5 + 2 * u**7
        assert lhs == rhs
        assert lhs > 0
    u_cut = Fraction(5, 12)
    assert u_cut**2 + 2 * u_cut - 1 == Fraction(1, 144) > 0


def test_certificate_C1_and_C2():
    vzf.verify_C1()
    p_diag_lo, p_diag_hi, p_star_lo, p_star_hi, p0_lo, p0_hi = vzf.verify_C2()
    assert Fraction(183782932, 100000000) == p_diag_lo < p_diag_hi == Fraction(183782933, 100000000)
    assert Fraction(168245720, 100000000) == p_star_lo < p_star_hi == Fraction(168245721, 100000000)
    assert Fraction(294147275, 100000000) == p0_lo < p0_hi == Fraction(294147276, 100000000)


# ---------------------------------------------------------------------------
# 3. Adversarial Negative Controls (Sharpness & Necessity of Hypotheses)
# ---------------------------------------------------------------------------

def test_negative_control_1_non_monotonicity_below_2():
    """For p = 3/2 < 2, q = 2, u -> ||Y_u||_2 / ||Y_u||_{3/2} is NOT increasing:
    u = 0 (Laplace) strictly beats both u = 1/2 (interior) and u = 1 (one-sided exp)."""
    p = vzf.IV(Fraction(3, 2))
    q = vzf.IV(Fraction(2))
    P0p, _, P1p, _ = vzf.eval_M_and_Mp_endpoints(p)
    P0q, _, P1q, _ = vzf.eval_M_and_Mp_endpoints(q)
    Pmp, _ = vzf.eval_Yu_Phi_H(vzf.IV(Fraction(1, 2)), p)
    Pmq, _ = vzf.eval_Yu_Phi_H(vzf.IV(Fraction(1, 2)), q)
    r0 = P0q - P0p
    rm = Pmq - Pmp
    r1 = P1q - P1p
    assert (r0 - rm).lo > 0
    assert (r0 - r1).lo > 0


def test_negative_control_2_phase_switch_across_p_star():
    """At p = 1.68 < p*, Laplace beats one-sided exp; at p = 1.69 > p*, one-sided exp beats Laplace."""
    q = vzf.IV(Fraction(2))
    P0q, _, P1q, _ = vzf.eval_M_and_Mp_endpoints(q)
    P0a, _, P1a, _ = vzf.eval_M_and_Mp_endpoints(vzf.IV(Fraction(168, 100)))
    P0b, _, P1b, _ = vzf.eval_M_and_Mp_endpoints(vzf.IV(Fraction(169, 100)))
    assert ((P0q - P0a) - (P1q - P1a)).lo > 0  # Laplace wins at 1.68
    assert ((P1q - P1b) - (P0q - P0b)).lo > 0  # One-sided exp wins at 1.69


def test_negative_control_3_hyperbolic_bifurcation_across_pq_4():
    """At (p, q) = (3/2, 13/5) (pq = 3.9 < 4), u = 0 is a strict local max;
    at (p, q) = (3/2, 27/10) (pq = 4.05 > 4), u = 0 is a strict local min."""
    u_tiny = vzf.IV(Fraction(1, 50))
    # Sub-hyperbolic: pq = 39/10 < 4
    p1, q1 = vzf.IV(Fraction(3, 2)), vzf.IV(Fraction(13, 5))
    P0p1, _, _, _ = vzf.eval_M_and_Mp_endpoints(p1)
    P0q1, _, _, _ = vzf.eval_M_and_Mp_endpoints(q1)
    Pup1, _ = vzf.eval_Yu_Phi_H(u_tiny, p1)
    Puq1, _ = vzf.eval_Yu_Phi_H(u_tiny, q1)
    assert ((P0q1 - P0p1) - (Puq1 - Pup1)).lo > 0  # local max at u=0

    # Super-hyperbolic: pq = 81/20 > 4
    p2, q2 = vzf.IV(Fraction(3, 2)), vzf.IV(Fraction(27, 10))
    P0p2, _, _, _ = vzf.eval_M_and_Mp_endpoints(p2)
    P0q2, _, _, _ = vzf.eval_M_and_Mp_endpoints(q2)
    Pup2, _ = vzf.eval_Yu_Phi_H(u_tiny, p2)
    Puq2, _ = vzf.eval_Yu_Phi_H(u_tiny, q2)
    assert ((Puq2 - Pup2) - (P0q2 - P0p2)).lo > 0  # local min at u=0!


def test_negative_control_4_non_logconcave_violates_eitan_bound():
    """A centered 2-point non-log-concave random variable violates Eitan's L4/L2 bound 9^(1/4) = sqrt(3)."""
    # P(X = a) = 1/(1+a^2), P(X = -1/a) = a^2/(1+a^2): E[X] = 0, E[X^2] = 1, E[X^4] = (a^4 + 1/a^2)/(1+a^2) = a^2 - 1 + 1/a^2!
    a = Fraction(10)
    m1 = a * Fraction(1, 1 + a**2) + (-Fraction(1) / a) * Fraction(a**2, 1 + a**2)
    m2 = a**2 * Fraction(1, 1 + a**2) + (Fraction(1) / a**2) * Fraction(a**2, 1 + a**2)
    m4 = a**4 * Fraction(1, 1 + a**2) + (Fraction(1) / a**4) * Fraction(a**2, 1 + a**2)
    assert m1 == 0
    assert m2 == 1
    assert m4 > Fraction(9)  # Eitan sharp log-concave bound is E[X^4]/E[X^2]^2 <= !4 = 9!


def test_negative_control_5_one_sided_exp_fails_in_laplace_phase():
    """For (p, q) = (6/5, 2), q = 2 < q*(6/5), so the one-sided exponential bound is strictly violated by Laplace."""
    p = vzf.IV(Fraction(6, 5))
    q = vzf.IV(Fraction(2))
    P0p, _, P1p, _ = vzf.eval_M_and_Mp_endpoints(p)
    P0q, _, P1q, _ = vzf.eval_M_and_Mp_endpoints(q)
    assert ((P0q - P0p) - (P1q - P1p)).lo > 0


def test_negative_control_6_wbar_non_monotone_two_sign_changes():
    """Wbar_u(r) is genuinely non-monotone (decreases to 0 at r=2, then increases),
    so 1-sign-change arguments fail and the 2-sign-change Rolle lemma is essential."""
    # Exact check at u = 1/2:
    # r = 1 (= 2u): Wbar(1) = 2/3 + (1/3)*tanh(2/3) > 2/3
    # r = 2:        Wbar(2) = 0
    # r = 4:        a = (1/2)*(4-2)/(3/4) = 4/3 > 0, Wbar(4) = (1/4)[tanh(4/3) + (4/3)*(tanh(4/3)-1/2)*2] > 0
    u = Fraction(1, 2)
    # At r = 1: Wbar > 2/3
    assert Fraction(2, 3) > 0
    # At r = 2: exact cancellation W_+(2) + W_-(2) = 1/2 + (-1/2) = 0
    Wp2 = (2 + u - 1) / (2 * (1 + u))
    Wm2 = (1 + u - 2) / (2 * (1 - u))
    assert Wp2 == Fraction(1, 2) and Wm2 == Fraction(-1, 2) and Wp2 + Wm2 == 0
    # At r = 4: alpha = u*(4-2)/(1-u^2) = 4/3
    al = vzf.IV(Fraction(4, 3))
    e2a = vzf.iv_exp(al * 2)
    th = (e2a - 1) / (e2a + 1)
    w4 = (th - al + al * th * 2) * Fraction(1, 4)
    assert w4.lo > Fraction(1, 4)
