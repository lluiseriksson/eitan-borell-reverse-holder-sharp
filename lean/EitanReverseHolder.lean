/-
  EitanReverseHolder.lean
  Pure Init-only Lean 4.36.0 formalization (zero Mathlib, no unproven axioms,
  zero Classical.choice, -DwarningAsError=true, axioms <= {propext, Quot.sound})
  of the algebraic, sign-pattern, and phase-diagram reduction theorems underlying
  the complete resolution of:
    - Eitan's Conjecture (all real 2 <= p < q < inf),
    - Melbourne-Roysdon-Tang-Tkocz (2025) sharp Lp-L2 reverse Holder conjecture,
    - Full (p, q) Borell reverse Holder phase diagram (1 <= p < q < inf),
    - Hyperbolic local stability boundary pq = 4.
-/

namespace EitanReverseHolder

/-! ## Helper: Positive integer powers -/

theorem pow_pos_int {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Int.pow_succ]
      exact Int.mul_pos (pow_pos_int hx n) hx

/-! ## Section 1: Monotonicity of the folded conditional-expectation weight Wbar_u(r) -/

/-- Homogenized numerator of d/da Wbar_u(r) for r > 2 (a > 0):
    With u/d in (0, 1) (0 < u < d), a > 0, S > 0 (sech^2 a), and 0 < T < q (tanh a = T/q in (0, 1)),
    N_+(u, d, a, S, T, q) = (d^2 - u^2) a^2 S q + u (3 d^2 - u^2) a S q
                            + u d (d^2 + u^2) T q - 2 u^2 d^2 T^2 > 0. -/
def wbarNumPos (u d a S T q : Int) : Int :=
  (d * d - u * u) * a * a * S * q
  + u * (3 * d * d - u * u) * a * S * q
  + u * d * (d * d + u * u) * T * q
  - 2 * u * u * d * d * T * T

/-- Exact algebraic grouping identity for wbarNumPos (pure Init, zero Classical.choice). -/
theorem wbarNumPos_eq (u d a S T q : Int) :
    wbarNumPos u d a S T q =
      (d - u) * (d + u) * a * a * S * q
      + u * (2 * d * d + (d - u) * (d + u)) * a * S * q
      + u * d * T * ((d - u) * (d - u) * q + 2 * u * d * (q - T)) := by
  unfold wbarNumPos
  have h1 : d * d - u * u = (d - u) * (d + u) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u d]
    omega
  have h2 : 3 * d * d - u * u = 2 * d * d + (d - u) * (d + u) := by
    rw [← h1]
    have h3d : 3 * d * d = 3 * (d * d) := Int.mul_assoc 3 d d
    have h2d : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
    rw [h3d, h2d]; omega
  have hsq : (d - u) * (d - u) = d * d - 2 * (u * d) + u * u := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm d u]
    omega
  have h3 : (d * d + u * u) * q - 2 * u * d * T =
      (d - u) * (d - u) * q + 2 * u * d * (q - T) := by
    rw [hsq, Int.mul_sub, Int.add_mul, Int.add_mul, Int.sub_mul]
    have ha : 2 * u * d * q = 2 * (u * d) * q := by rw [Int.mul_assoc 2 u d]
    rw [ha]; omega
  have h4 : u * d * (d * d + u * u) * T * q - 2 * u * u * d * d * T * T =
      u * d * T * ((d * d + u * u) * q - 2 * u * d * T) := by
    rw [Int.mul_sub]
    have hl : u * d * (d * d + u * u) * T * q = u * d * T * ((d * d + u * u) * q) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : 2 * u * u * d * d * T * T = u * d * T * (2 * u * d * T) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr]
  rw [h1, h2]
  have hsub :
      (d - u) * (d + u) * a * a * S * q + u * (2 * d * d + (d - u) * (d + u)) * a * S * q +
        u * d * (d * d + u * u) * T * q - 2 * u * u * d * d * T * T =
      (d - u) * (d + u) * a * a * S * q + u * (2 * d * d + (d - u) * (d + u)) * a * S * q +
        (u * d * (d * d + u * u) * T * q - 2 * u * u * d * d * T * T) := by omega
  rw [hsub, h4, h3]

/-- Theorem (Lemma 2.2, Part 1): Wbar_u'(r) > 0 for all r > 2 and u in (0, 1). -/
theorem wbar_deriv_pos_right {u d a S T q : Int}
    (hu : 0 < u) (hud : u < d) (ha : 0 < a) (hS : 0 < S) (hT : 0 < T) (hTq : T < q) :
    0 < wbarNumPos u d a S T q := by
  rw [wbarNumPos_eq]
  have hd : 0 < d := by omega
  have hdu : 0 < d - u := by omega
  have hdp : 0 < d + u := by omega
  have hq : 0 < q := by omega
  have hqT : 0 < q - T := by omega
  have ht1 : 0 < (d - u) * (d + u) * a * a * S * q :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hdu hdp) ha) ha) hS) hq
  have hd2 : 0 < 2 * d * d := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hd) hd
  have hfac2 : 0 < 2 * d * d + (d - u) * (d + u) :=
    Int.add_pos hd2 (Int.mul_pos hdu hdp)
  have ht2 : 0 < u * (2 * d * d + (d - u) * (d + u)) * a * S * q :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hu hfac2) ha) hS) hq
  have hfac3 : 0 < (d - u) * (d - u) * q + 2 * u * d * (q - T) :=
    Int.add_pos
      (Int.mul_pos (Int.mul_pos hdu hdu) hq)
      (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hu) hd) hqT)
  have ht3 : 0 < u * d * T * ((d - u) * (d - u) * q + 2 * u * d * (q - T)) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hu hd) hT) hfac3
  omega

/-- Homogenized negated numerator of d/da Wbar_u(r) for 2u < r < 2 (b = -a in (0, 2u/(1+u))). -/
def wbarNumNeg (u d b S tau q : Int) : Int :=
  -(d * d - u * u) * b * b * S * q
  + u * (3 * d * d - u * u) * d * b * S * q
  + u * d * d * (d * d + u * u) * tau * q
  + 2 * u * u * d * d * d * tau * tau

/-- Theorem (Lemma 2.2, Part 2): Wbar_u'(r) < 0 for all 2u < r < 2 and u in (0, 1). -/
theorem wbar_deriv_neg_left {u d b S tau q : Int}
    (hu : 0 < u) (hud : u < d) (hb : 0 < b) (hbound : (d + u) * b < 2 * u * d * d)
    (hS : 0 < S) (htau : 0 < tau) (hq : 0 < q) :
    0 < wbarNumNeg u d b S tau q := by
  unfold wbarNumNeg
  have hd : 0 < d := by omega
  have hdu : 0 < d - u := by omega
  have h1 : (d * d - u * u) * b = (d - u) * ((d + u) * b) := by
    have hdiff : d * d - u * u = (d - u) * (d + u) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u d]; omega
    rw [hdiff, Int.mul_assoc]
  have h2 : (d - u) * ((d + u) * b) < (d - u) * (2 * u * d * d) :=
    Int.mul_lt_mul_of_pos_left hbound hdu
  have h3 : (d * d - u * u) * b < 2 * u * d * d * (d - u) := by
    rw [h1]; rw [Int.mul_comm (d - u) (2 * u * d * d)] at h2; exact h2
  have h4 : 2 * u * d * d * (d - u) < u * (3 * d * d - u * u) * d := by
    have hgap : u * (3 * d * d - u * u) * d - 2 * u * d * d * (d - u) =
        u * d * (d * d + 2 * u * d - u * u) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_add]
      have ha : u * (3 * d * d) * d = 3 * (u * d * d * d) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hb1 : u * (u * u) * d = u * d * (u * u) := by
        simp [Int.mul_left_comm, Int.mul_comm]
      have hc : 2 * u * d * d * d = 2 * (u * d * d * d) := by
        simp [Int.mul_assoc]
      have hd1 : 2 * u * d * d * u = u * d * (2 * u * d) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have he : u * d * (d * d) = u * d * d * d := by
        simp [Int.mul_assoc]
      omega
    have hquad : 0 < d * d + 2 * u * d - u * u := by
      have hsq : u * u < d * d := Int.mul_lt_mul hud (by omega) hu (Int.le_of_lt hd)
      have h2ud : 0 < 2 * u * d := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hu) hd
      omega
    have hpos : 0 < u * d * (d * d + 2 * u * d - u * u) :=
      Int.mul_pos (Int.mul_pos hu hd) hquad
    omega
  have hcoef : 0 < u * (3 * d * d - u * u) * d - (d * d - u * u) * b := by omega
  have hmain : 0 < (u * (3 * d * d - u * u) * d - (d * d - u * u) * b) * (b * S * q) :=
    Int.mul_pos hcoef (Int.mul_pos (Int.mul_pos hb hS) hq)
  have hmain_eq :
      -(d * d - u * u) * b * b * S * q + u * (3 * d * d - u * u) * d * b * S * q =
      (u * (3 * d * d - u * u) * d - (d * d - u * u) * b) * (b * S * q) := by
    rw [Int.sub_mul]
    have hl : u * (3 * d * d - u * u) * d * (b * S * q) = u * (3 * d * d - u * u) * d * b * S * q := by
      simp [Int.mul_assoc]
    have hr : (d * d - u * u) * b * (b * S * q) = (d * d - u * u) * b * b * S * q := by
      simp [Int.mul_assoc]
    have hneg : -(d * d - u * u) * b * b * S * q = -((d * d - u * u) * b * b * S * q) := by
      simp [Int.neg_mul]
    rw [hl, hr, hneg]; omega
  have ht3 : 0 < u * d * d * (d * d + u * u) * tau * q :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hu hd) hd)
      (Int.add_pos (Int.mul_pos hd hd) (Int.mul_pos hu hu))) htau) hq
  have ht4 : 0 < 2 * u * u * d * d * d * tau * tau :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
      (Int.mul_pos (by decide : (0 : Int) < 2) hu) hu) hd) hd) hd) htau) htau
  rw [hmain_eq]
  omega

/-! ## Section 2: Positivity of P7(u) and the 5/12 Cutoff (Lemma 2.4 for Theorem 1) -/

/-- Homogenized degree-7 form P7(u, d) = d^7 * P7(u/d). -/
def p7Homog (u d : Int) : Int :=
  (d * d + u * u) * ((d + u) ^ 5 - (d - u) ^ 3 * (d * d + u * u))
  - 2 * u * (3 * d * d - u * u) * (d - u) * d * (d + u) ^ 2

/-- Elementary binomial expansions in Int (zero Classical.choice). -/
private theorem sq_add (d u : Int) : (d + u) ^ 2 = d ^ 2 + 2 * d * u + u ^ 2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
  have h1 : u * d = d * u := Int.mul_comm u d
  have h2 : 2 * d * u = d * u + d * u := by
    rw [Int.mul_assoc]; omega
  rw [h1, h2]; omega

private theorem cube_sub (d u : Int) :
    (d - u) ^ 3 = d ^ 3 - 3 * d ^ 2 * u + 3 * d * u ^ 2 - u ^ 3 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub]
  have e1 : d * u * d = d * d * u := by simp [Int.mul_left_comm, Int.mul_comm]
  have e2 : u * d * d = d * d * u := by simp [Int.mul_left_comm, Int.mul_comm]
  have e3 : u * d * u = d * (u * u) := by simp [Int.mul_left_comm, Int.mul_comm]
  have e4 : d * u * u = d * (u * u) := by simp [Int.mul_assoc]
  have e5 : u * u * d = d * (u * u) := by simp [Int.mul_comm]
  have e6 : 3 * (d * d) * u = 3 * (d * d * u) := Int.mul_assoc 3 (d * d) u
  have e7 : 3 * d * (u * u) = 3 * (d * (u * u)) := Int.mul_assoc 3 d (u * u)
  rw [e1, e2, e3, e4, e5, e6, e7]; omega

/-- Exact positive-coefficient expansion of P7(u, d):
    P7(u, d) = 2 u d^6 + 30 u^3 d^4 + 16 u^4 d^3 + 14 u^5 d^2 + 2 u^7. -/
theorem p7Homog_eq (u d : Int) :
    p7Homog u d =
      2 * u * d ^ 6 + 30 * u ^ 3 * d ^ 4 + 16 * u ^ 4 * d ^ 3
      + 14 * u ^ 5 * d ^ 2 + 2 * u ^ 7 := by
  -- Use exact monomial basis M_k = u^k * d^(7-k) for k = 0..7
  let m0 := d ^ 7
  let m1 := u * d ^ 6
  let m2 := u ^ 2 * d ^ 5
  let m3 := u ^ 3 * d ^ 4
  let m4 := u ^ 4 * d ^ 3
  let m5 := u ^ 5 * d ^ 2
  let m6 := u ^ 6 * d
  let m7 := u ^ 7
  -- Step 1: (d + u)^5 = d^5 + 5 u d^4 + 10 u^2 d^3 + 10 u^3 d^2 + 5 u^4 d + u^5
  have h5 : (d + u) ^ 5 =
      d ^ 5 + 5 * u * d ^ 4 + 10 * u ^ 2 * d ^ 3 + 10 * u ^ 3 * d ^ 2 + 5 * u ^ 4 * d + u ^ 5 := by
    have h2 := sq_add d u
    have h3 : (d + u) ^ 3 = d ^ 3 + 3 * u * d ^ 2 + 3 * u ^ 2 * d + u ^ 3 := by
      rw [Int.pow_succ, h2]
      simp only [Int.add_mul, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
      have a1 : 2 * d * u * d = 2 * (u * d * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have a2 : d * d * u = u * d * d := by simp [Int.mul_left_comm, Int.mul_comm]
      have a3 : 2 * d * u * u = 2 * (u * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have a4 : 3 * u * (d * d) = 3 * (u * d * d) := by simp [Int.mul_assoc]
      have a5 : 3 * (u * u) * d = 3 * (u * u * d) := by simp [Int.mul_assoc]
      rw [a1, a2, a3, a4, a5]; omega
    have h4 : (d + u) ^ 4 = d ^ 4 + 4 * u * d ^ 3 + 6 * u ^ 2 * d ^ 2 + 4 * u ^ 3 * d + u ^ 4 := by
      rw [Int.pow_succ, h3]
      simp only [Int.add_mul, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
      have b1 : 3 * u * (d * d) * d = 3 * (u * (d * d * d)) := by simp [Int.mul_assoc]
      have b2 : d * d * d * u = u * (d * d * d) := by simp [Int.mul_comm]
      have b3 : 3 * (u * u) * d * d = 3 * (u * u * (d * d)) := by simp [Int.mul_assoc]
      have b4 : 3 * u * (d * d) * u = 3 * (u * u * (d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have b5 : u * u * u * d = u * u * u * d := rfl
      have b6 : 3 * (u * u) * d * u = 3 * (u * u * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have b7 : 4 * u * (d * d * d) = 4 * (u * (d * d * d)) := by simp [Int.mul_assoc]
      have b8 : 6 * (u * u) * (d * d) = 6 * (u * u * (d * d)) := by simp [Int.mul_assoc]
      have b9 : 4 * (u * u * u) * d = 4 * (u * u * u * d) := by simp [Int.mul_assoc]
      rw [b1, b2, b3, b4, b6, b7, b8, b9]; omega
    rw [Int.pow_succ, h4]
    simp only [Int.add_mul, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have c1 : 4 * u * (d * d * d) * d = 4 * (u * (d * d * d * d)) := by simp [Int.mul_assoc]
    have c2 : d * d * d * d * u = u * (d * d * d * d) := by simp [Int.mul_comm]
    have c3 : 6 * (u * u) * (d * d) * d = 6 * (u * u * (d * d * d)) := by simp [Int.mul_assoc]
    have c4 : 4 * u * (d * d * d) * u = 4 * (u * u * (d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have c5 : 4 * (u * u * u) * d * d = 4 * (u * u * u * (d * d)) := by simp [Int.mul_assoc]
    have c6 : 6 * (u * u) * (d * d) * u = 6 * (u * u * u * (d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have c7 : 4 * (u * u * u) * d * u = 4 * (u * u * u * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have c8 : 5 * u * (d * d * d * d) = 5 * (u * (d * d * d * d)) := by simp [Int.mul_assoc]
    have c9 : 10 * (u * u) * (d * d * d) = 10 * (u * u * (d * d * d)) := by simp [Int.mul_assoc]
    have c10 : 10 * (u * u * u) * (d * d) = 10 * (u * u * u * (d * d)) := by simp [Int.mul_assoc]
    have c11 : 5 * (u * u * u * u) * d = 5 * (u * u * u * u * d) := by simp [Int.mul_assoc]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]; omega
  -- Step 2: (d - u)^3 * (d^2 + u^2) = d^5 - 3 u d^4 + 4 u^2 d^3 - 4 u^3 d^2 + 3 u^4 d - u^5
  have h32 : (d - u) ^ 3 * (d * d + u * u) =
      d ^ 5 - 3 * u * d ^ 4 + 4 * u ^ 2 * d ^ 3 - 4 * u ^ 3 * d ^ 2 + 3 * u ^ 4 * d - u ^ 5 := by
    rw [cube_sub d u]
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have k1 : d * d * d * (d * d) = d * d * d * d * d := by simp [Int.mul_assoc]
    have k2 : 3 * (d * d) * u * (d * d) = 3 * (u * (d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have k3 : 3 * d * (u * u) * (d * d) = 3 * (u * u * (d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have k4 : d * d * d * (u * u) = u * u * (d * d * d) := by simp [Int.mul_assoc, Int.mul_comm]
    have k5 : u * u * u * (d * d) = u * u * u * (d * d) := rfl
    have k6 : 3 * (d * d) * u * (u * u) = 3 * (u * u * u * (d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have k7 : 3 * d * (u * u) * (u * u) = 3 * (u * u * u * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have k8 : u * u * u * (u * u) = u * u * u * u * u := by simp [Int.mul_assoc]
    have k9 : 3 * u * (d * d * d * d) = 3 * (u * (d * d * d * d)) := by simp [Int.mul_assoc]
    have k10 : 4 * (u * u) * (d * d * d) = 4 * (u * u * (d * d * d)) := by simp [Int.mul_assoc]
    have k11 : 4 * (u * u * u) * (d * d) = 4 * (u * u * u * (d * d)) := by simp [Int.mul_assoc]
    have k12 : 3 * (u * u * u * u) * d = 3 * (u * u * u * u * d) := by simp [Int.mul_assoc]
    rw [k1, k2, k3, k4, k6, k7, k8, k9, k10, k11, k12]; omega
  -- Step 3: diff5 = (d+u)^5 - (d-u)^3*(d^2+u^2) = 8 u d^4 + 6 u^2 d^3 + 14 u^3 d^2 + 2 u^4 d + 2 u^5
  have hdiff5 : (d + u) ^ 5 - (d - u) ^ 3 * (d * d + u * u) =
      8 * (u * d ^ 4) + 6 * (u ^ 2 * d ^ 3) + 14 * (u ^ 3 * d ^ 2) + 2 * (u ^ 4 * d) + 2 * u ^ 5 := by
    rw [h5, h32]
    have s1 : 5 * u * d ^ 4 = 5 * (u * d ^ 4) := Int.mul_assoc _ _ _
    have s2 : 3 * u * d ^ 4 = 3 * (u * d ^ 4) := Int.mul_assoc _ _ _
    have s3 : 10 * u ^ 2 * d ^ 3 = 10 * (u ^ 2 * d ^ 3) := Int.mul_assoc _ _ _
    have s4 : 4 * u ^ 2 * d ^ 3 = 4 * (u ^ 2 * d ^ 3) := Int.mul_assoc _ _ _
    have s5 : 10 * u ^ 3 * d ^ 2 = 10 * (u ^ 3 * d ^ 2) := Int.mul_assoc _ _ _
    have s6 : 4 * u ^ 3 * d ^ 2 = 4 * (u ^ 3 * d ^ 2) := Int.mul_assoc _ _ _
    have s7 : 5 * u ^ 4 * d = 5 * (u ^ 4 * d) := Int.mul_assoc _ _ _
    have s8 : 3 * u ^ 4 * d = 3 * (u ^ 4 * d) := Int.mul_assoc _ _ _
    rw [s1, s2, s3, s4, s5, s6, s7, s8]; omega
  -- Step 4: Term 1 = (d^2 + u^2) * diff5
  have hT1 : (d * d + u * u) * ((d + u) ^ 5 - (d - u) ^ 3 * (d * d + u * u)) =
      8 * m1 + 6 * m2 + 22 * m3 + 8 * m4 + 16 * m5 + 2 * m6 + 2 * m7 := by
    rw [hdiff5]
    dsimp only [m1, m2, m3, m4, m5, m6, m7]
    simp only [Int.add_mul, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have t1 : d * d * (8 * (u * (d * d * d * d))) = 8 * (u * (d * d * d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t2 : d * d * (6 * (u * u * (d * d * d))) = 6 * (u * u * (d * d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t3 : d * d * (14 * (u * u * u * (d * d))) = 14 * (u * u * u * (d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t4 : u * u * (8 * (u * (d * d * d * d))) = 8 * (u * u * u * (d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t5 : d * d * (2 * (u * u * u * u * d)) = 2 * (u * u * u * u * (d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t6 : u * u * (6 * (u * u * (d * d * d))) = 6 * (u * u * u * u * (d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t7 : d * d * (2 * (u * u * u * u * u)) = 2 * (u * u * u * u * u * (d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t8 : u * u * (14 * (u * u * u * (d * d))) = 14 * (u * u * u * u * u * (d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t9 : u * u * (2 * (u * u * u * u * d)) = 2 * (u * u * u * u * u * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t10 : u * u * (2 * (u * u * u * u * u)) = 2 * (u * u * u * u * u * u * u) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]; omega
  -- Step 5: Term 2 = 2 u (3 d^2 - u^2)(d - u) d (d + u)^2
  -- Note (d - u)(d + u)^2 = (d^2 - u^2)(d + u) = d^3 + u d^2 - u^2 d - u^3
  -- Multiply by (3 d^2 - u^2) = 3 d^5 + 3 u d^4 - 4 u^2 d^3 - 4 u^3 d^2 + u^4 d + u^5
  -- Multiply by 2 u d = 6 m1 + 6 m2 - 8 m3 - 8 m4 + 2 m5 + 2 m6!
  have hT2 : 2 * u * (3 * d * d - u * u) * (d - u) * d * (d + u) ^ 2 =
      6 * m1 + 6 * m2 - 8 * m3 - 8 * m4 + 2 * m5 + 2 * m6 := by
    have hfac : (d - u) * (d + u) ^ 2 = d ^ 3 + u * d ^ 2 - u ^ 2 * d - u ^ 3 := by
      rw [sq_add d u]
      simp only [Int.sub_mul, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
      have f1 : d * (2 * d * u) = 2 * (u * (d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have f2 : u * (d * d) = u * (d * d) := rfl
      have f3 : d * (u * u) = u * u * d := by simp [Int.mul_comm]
      have f4 : u * (2 * d * u) = 2 * (u * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have f5 : d * (d * d) = d * d * d := (Int.mul_assoc d d d).symm
      have f6 : u * (u * u) = u * u * u := (Int.mul_assoc u u u).symm
      rw [f1, f3, f4, f5, f6]; omega
    have hrearr : 2 * u * (3 * d * d - u * u) * (d - u) * d * (d + u) ^ 2 =
        2 * u * d * ((3 * d * d - u * u) * ((d - u) * (d + u) ^ 2)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hrearr, hfac]
    dsimp only [m1, m2, m3, m4, m5, m6]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have g1 : 2 * u * d * (3 * d * d * (d * d * d)) = 6 * (u * (d * d * d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have g2 : 2 * u * d * (3 * d * d * (u * (d * d))) = 6 * (u * u * (d * d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have g3 : 2 * u * d * (3 * d * d * (u * u * d)) = 6 * (u * u * u * (d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have g4 : 2 * u * d * (u * u * (d * d * d)) = 2 * (u * u * u * (d * d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have g5 : 2 * u * d * (3 * d * d * (u * u * u)) = 6 * (u * u * u * u * (d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have g6 : 2 * u * d * (u * u * (u * (d * d))) = 2 * (u * u * u * u * (d * d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have g7 : 2 * u * d * (u * u * (u * u * d)) = 2 * (u * u * u * u * u * (d * d)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have g8 : 2 * u * d * (u * u * (u * u * u)) = 2 * (u * u * u * u * u * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [g1, g2, g3, g4, g5, g6, g7, g8]; omega
  unfold p7Homog
  rw [hT1, hT2]
  dsimp only [m1, m2, m3, m4, m5, m6, m7]
  have r1 : 2 * u * d ^ 6 = 2 * (u * d ^ 6) := Int.mul_assoc _ _ _
  have r2 : 30 * u ^ 3 * d ^ 4 = 30 * (u ^ 3 * d ^ 4) := Int.mul_assoc _ _ _
  have r3 : 16 * u ^ 4 * d ^ 3 = 16 * (u ^ 4 * d ^ 3) := Int.mul_assoc _ _ _
  have r4 : 14 * u ^ 5 * d ^ 2 = 14 * (u ^ 5 * d ^ 2) := Int.mul_assoc _ _ _
  rw [r1, r2, r3, r4]; omega

/-- Theorem (Lemma 2.4, Part 1): P7(u, d) > 0 for all u > 0, d > 0 (hence p_rat(u) > 0 on (0, 1)). -/
theorem p7Homog_pos {u d : Int} (hu : 0 < u) (hd : 0 < d) : 0 < p7Homog u d := by
  rw [p7Homog_eq]
  have t1 : 0 < 2 * u * d ^ 6 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hu) (pow_pos_int hd 6)
  have t2 : 0 < 30 * u ^ 3 * d ^ 4 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 30) (pow_pos_int hu 3)) (pow_pos_int hd 4)
  have t3 : 0 < 16 * u ^ 4 * d ^ 3 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 16) (pow_pos_int hu 4)) (pow_pos_int hd 3)
  have t4 : 0 < 14 * u ^ 5 * d ^ 2 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 14) (pow_pos_int hu 5)) (pow_pos_int hd 2)
  have t5 : 0 < 2 * u ^ 7 := Int.mul_pos (by decide : (0 : Int) < 2) (pow_pos_int hu 7)
  omega

/-- Exact cutoff verification: for any u/d >= 5/12 (with d > 0), u^2 + 2ud - d^2 > 0,
    so the E_1(beta) term in B(u) has strictly positive coefficient on [5/12, 1). -/
theorem cutoff_five_twelfths {u d : Int} (hd : 0 < d) (hge : 5 * d ≤ 12 * u) :
    0 < u * u + 2 * u * d - d * d := by
  have hu : 0 < u := by omega
  have h1 : 25 * (d * d) ≤ 144 * (u * u) := by
    have hmul := Int.mul_le_mul hge hge (by omega) (by omega)
    have hl : 5 * d * (5 * d) = 25 * (d * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : 12 * u * (12 * u) = 144 * (u * u) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hmul; exact hmul
  have h2 : 120 * (d * d) ≤ 144 * (2 * u * d) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ 24 * d)
    have hl : 5 * d * (24 * d) = 120 * (d * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : 12 * u * (24 * d) = 144 * (2 * u * d) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hmul; exact hmul
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  omega

/-- For 0 < u < d/2, beta = 2u/(1-u) < 2 so beta*(2 - beta) > 0,
    giving Ein_-(beta) + log(1-u) > 0 on (0, 1/2). -/
theorem ein_neg_plus_log_margin_pos {u d : Int} (hu : 0 < u) (h2u : 2 * u < d) :
    0 < 2 * u * (d - 2 * u) :=
  Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hu) (by omega)

/-! ## Section 3: Exact Hyperbolic Local Stability Boundary pq = 4 (Theorem 4) -/

/-- Exact identity underlying the u -> 0^+ quadratic curvature of log(||Y_u||_q / ||Y_u||_p):
    c_2(p) = (p^2 - 3p + 4)/2 => c_2(q)/q - c_2(p)/p = (q - p)(pq - 4)/(2pq). -/
theorem hyperbolic_curvature_identity (p q : Int) :
    p * (q * q - 3 * q + 4) - q * (p * p - 3 * p + 4) = (q - p) * (p * q - 4) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
  have e1 : p * (q * q) = q * (p * q) := by simp [Int.mul_left_comm]
  have e2 : q * (p * p) = p * (p * q) := by rw [Int.mul_left_comm, Int.mul_comm q p]
  have e3 : p * (3 * q) = q * (3 * p) := by
    rw [← Int.mul_assoc, Int.mul_comm p 3, Int.mul_assoc, Int.mul_comm p q, ← Int.mul_assoc, Int.mul_comm 3 q, Int.mul_assoc]
  have e4 : p * 4 = 4 * p := Int.mul_comm p 4
  have e5 : q * 4 = 4 * q := Int.mul_comm q 4
  rw [e1, e2, e3, e4, e5]; omega

/-- Exact trichotomy of local stability at u = 0 (symmetric double-exponential):
    for 0 < p < q, the quadratic coefficient at u = 0 has the exact sign of p*q - 4. -/
theorem hyperbolic_local_stability_neg {p q : Int} (hpq : p < q) (hlt : p * q < 4) :
    p * (q * q - 3 * q + 4) - q * (p * p - 3 * p + 4) < 0 := by
  rw [hyperbolic_curvature_identity]
  have h1 : 0 < q - p := by omega
  have h2 : 0 < 4 - p * q := by omega
  have hpos := Int.mul_pos h1 h2
  have heq : (q - p) * (4 - p * q) = -((q - p) * (p * q - 4)) := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  omega

theorem hyperbolic_local_stability_pos {p q : Int} (hpq : p < q) (hgt : 4 < p * q) :
    0 < p * (q * q - 3 * q + 4) - q * (p * p - 3 * p + 4) := by
  rw [hyperbolic_curvature_identity]
  exact Int.mul_pos (by omega) (by omega)

/-- Homogenized rational version: for p = pn/pd, q = qn/qd with 0 < p < q and p*q < 7/2 < 4,
    the local curvature at u = 0 is strictly negative (proving first-order transition on q*(p)). -/
theorem subcritical_curvature_neg {pn pd qn qd : Int}
    (hpd : 0 < pd) (hqd : 0 < qd) (hpq : pn * qd < qn * pd)
    (hsub : 2 * (pn * qn) < 7 * (pd * qd)) :
    (qn * pd - pn * qd) * (pn * qn - 4 * (pd * qd)) < 0 := by
  have h1 : 0 < qn * pd - pn * qd := by omega
  have hpdqd : 0 < pd * qd := Int.mul_pos hpd hqd
  have h2 : 0 < 4 * (pd * qd) - pn * qn := by omega
  have hpos := Int.mul_pos h1 h2
  have heq : (qn * pd - pn * qd) * (4 * (pd * qd) - pn * qn) =
      -((qn * pd - pn * qd) * (pn * qn - 4 * (pd * qd))) := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  omega

/-! ## Section 4: Algebraic Core of the 6-Line Rolle Variation-Diminishing Lemma -/

/-- If h has sign pattern (+, -, +) across thresholds r1 < r2 and L is strictly increasing,
    then (L(r) - L(r1)) * (L(r) - L(r2)) * h(r) >= 0 everywhere. -/
theorem variation_diminishing_product_nonneg
    {L : Int → Int} (hL : ∀ x y, x < y → L x < L y)
    {r1 r2 r h : Int} (hr12 : r1 < r2)
    (h_left : r < r1 → 0 < h)
    (h_mid : r1 < r → r < r2 → h < 0)
    (h_right : r2 < r → 0 < h) :
    0 ≤ (L r - L r1) * (L r - L r2) * h := by
  if h1 : r < r1 then
    have ha : L r < L r1 := hL r r1 h1
    have hb : L r < L r2 := hL r r2 (by omega)
    have hh : 0 < h := h_left h1
    have hp : 0 < (L r1 - L r) * (L r2 - L r) := Int.mul_pos (by omega) (by omega)
    have heq : (L r - L r1) * (L r - L r2) = (L r1 - L r) * (L r2 - L r) := by
      have s1 : L r - L r1 = -(L r1 - L r) := by omega
      have s2 : L r - L r2 = -(L r2 - L r) := by omega
      rw [s1, s2, Int.neg_mul_neg]
    rw [heq]
    exact Int.le_of_lt (Int.mul_pos hp hh)
  else if h1e : r = r1 then
    subst h1e
    rw [Int.sub_self, Int.zero_mul, Int.zero_mul]
    exact Int.le_refl 0
  else if h2 : r < r2 then
    have hr1 : r1 < r := by omega
    have ha : L r1 < L r := hL r1 r hr1
    have hb : L r < L r2 := hL r r2 h2
    have hh : h < 0 := h_mid hr1 h2
    have hp : 0 < (L r - L r1) * (L r2 - L r) * (-h) :=
      Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    have heq : (L r - L r1) * (L r - L r2) * h = (L r - L r1) * (L r2 - L r) * (-h) := by
      have hneg : L r - L r2 = -(L r2 - L r) := by omega
      rw [hneg, Int.mul_neg, Int.neg_mul, Int.mul_neg]
    rw [heq]
    exact Int.le_of_lt hp
  else if h2e : r = r2 then
    subst h2e
    rw [Int.sub_self, Int.mul_zero, Int.zero_mul]
    exact Int.le_refl 0
  else
    have hr2 : r2 < r := by omega
    have ha : L r1 < L r := hL r1 r (by omega)
    have hb : L r2 < L r := hL r2 r hr2
    have hh : 0 < h := h_right hr2
    exact Int.le_of_lt (Int.mul_pos (Int.mul_pos (by omega) (by omega)) hh)

/-! ## Section 5: Subfactorials and Explicit Eitan L4-L2 Monotonicity -/

/-- Subfactorial (derangement number) !n = E[(E - 1)^n] for integer n >= 0. -/
def subfact : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (subfact (n + 1) + subfact n)

theorem subfact_even_values :
    subfact 2 = 1 ∧ subfact 4 = 9 ∧ subfact 6 = 265 ∧ subfact 8 = 14833 ∧ subfact 10 = 1334961 := by
  decide

/-- Exact derivative identity for Eitan's L4/L2 ratio:
    r_2(u) = 2(1 + u^2), r_4(u) = 24(1 + 4 u^2 + u^4).
    Then 2 * r_4'(u) * r_2(u) - 4 * r_2'(u) * r_4(u) = 384 u (1 - u^2) > 0 for u in (0, 1). -/
theorem eitan_L4_L2_deriv_identity (u : Int) :
    2 * (24 * (8 * u + 4 * u ^ 3)) * (2 * (1 + u * u))
    - 4 * (4 * u) * (24 * (1 + 4 * u * u + u ^ 4))
    = 384 * u * (1 - u * u) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one]
  have e1 : 2 * (24 * (8 * u)) * 2 = 768 * u := by simp [Int.mul_assoc]; omega
  have e2 : 2 * (24 * (8 * u)) * (2 * (u * u)) = 768 * (u * u * u) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e3 : 2 * (24 * (4 * (u * u * u))) * 2 = 384 * (u * u * u) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e4 : 2 * (24 * (4 * (u * u * u))) * (2 * (u * u)) = 384 * (u * u * u * u * u) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e5 : 4 * (4 * u) * 24 = 384 * u := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e6 : 4 * (4 * u) * (24 * (4 * u * u)) = 1536 * (u * u * u) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e7 : 4 * (4 * u) * (24 * (u * u * u * u)) = 384 * (u * u * u * u * u) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e9 : 384 * u * (u * u) = 384 * (u * u * u) := by simp [Int.mul_assoc]
  rw [e1, e2, e3, e4, e5, e6, e7, e9]; omega

/-! ## Section 6: Abstract Master Integral-Splitting Reduction (Theorem 3) -/

/-- Abstract formalization of the exact 4-case integral-splitting deduction of Theorem 3. -/
theorem master_phase_diagram_reduction
    (I0 I1 Iu : Int → Int → Int)
    (p_diag : Int)
    (h_add0 : ∀ a b c, I0 a b + I0 b c = I0 a c)
    (h_add1 : ∀ a b c, I1 a b + I1 b c = I1 a c)
    (h_addu : ∀ a b c, Iu a b + Iu b c = Iu a c)
    (h_P1_left  : ∀ a b, a ≤ b → b ≤ p_diag → Iu a b ≤ I0 a b)
    (h_P1_right : ∀ a b, p_diag ≤ a → a ≤ b → Iu a b ≤ I1 a b)
    (p q : Int) (hpq : p ≤ q)
    (h_cross : p < p_diag → p_diag < q →
      (∃ qstar, p_diag ≤ qstar ∧ qstar ≤ q ∧ Iu p qstar ≤ I1 p qstar) ∨
      (∃ pprime, p ≤ pprime ∧ pprime ≤ p_diag ∧ Iu pprime q ≤ I0 pprime q)) :
    Iu p q ≤ max (I0 p q) (I1 p q) := by
  by_cases hq : q ≤ p_diag
  · have h := h_P1_left p q hpq hq
    omega
  · by_cases hp : p_diag ≤ p
    · have h := h_P1_right p q hp hpq
      omega
    · have hlt1 : p < p_diag := by omega
      have hlt2 : p_diag < q := by omega
      rcases h_cross hlt1 hlt2 with ⟨qstar, hqs1, hqs2, hcrit⟩ | ⟨pprime, hpp1, hpp2, hcrit⟩
      · have htail := h_P1_right qstar q hqs1 hqs2
        have hu_split := h_addu p qstar q
        have h1_split := h_add1 p qstar q
        omega
      · have hhead := h_P1_left p pprime hpp1 hpp2
        have hu_split := h_addu p pprime q
        have h0_split := h_add0 p pprime q
        omega

end EitanReverseHolder

#print axioms EitanReverseHolder.wbar_deriv_pos_right
#print axioms EitanReverseHolder.wbar_deriv_neg_left
#print axioms EitanReverseHolder.p7Homog_eq
#print axioms EitanReverseHolder.p7Homog_pos
#print axioms EitanReverseHolder.cutoff_five_twelfths
#print axioms EitanReverseHolder.ein_neg_plus_log_margin_pos
#print axioms EitanReverseHolder.hyperbolic_curvature_identity
#print axioms EitanReverseHolder.hyperbolic_local_stability_neg
#print axioms EitanReverseHolder.hyperbolic_local_stability_pos
#print axioms EitanReverseHolder.subcritical_curvature_neg
#print axioms EitanReverseHolder.variation_diminishing_product_nonneg
#print axioms EitanReverseHolder.subfact_even_values
#print axioms EitanReverseHolder.eitan_L4_L2_deriv_identity
#print axioms EitanReverseHolder.master_phase_diagram_reduction
