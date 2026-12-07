module

public import Fuglede.Zp2q2r.Basic


@[expose] public section

/-!
# Order 1 ($2 \le P < Q < R$) Continuous-Cone Certificates (Sections 5, 7, 8)
-/

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order1

/-- Prop 5.1: Y = PQ - PR + QR > 0 on ConeO1 -/
theorem prop51_Y_pos (P Q R : ℚ) (h : ConeO1 P Q R) : (0 : ℚ) < P*Q - P*R + Q*R := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 2 + 2 * a * b + 6 * a + b ^ 2 + b * c + 7 * b + c + 10 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Prop 5.1: Z = -PQ + PR + QR > 0 on ConeO1 -/
theorem prop51_Z_pos (P Q R : ℚ) (h : ConeO1 P Q R) : (0 : ℚ) < -P*Q + P*R + Q*R := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 2 + 2 * a * b + 2 * a * c + 8 * a + b ^ 2 + b * c + 7 * b + 5 * c + 14 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Prop 5.1: YZ - 4PQR > 0 on ConeO1 -/
theorem prop51_YZ_sub_4PQR_pos (P Q R : ℚ) (h : ConeO1 P Q R) : (0 : ℚ) < -4*P*Q*R + (-P*Q + P*R + Q*R)*(P*Q - P*R + Q*R) := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 4 + 4 * a ^ 3 * b + 2 * a ^ 3 * c + 10 * a ^ 3 + 6 * a ^ 2 * b ^ 2 + 6 * a ^ 2 * b * c + 34 * a ^ 2 * b + 14 * a ^ 2 * c + 36 * a ^ 2 + 4 * a * b ^ 3 + 6 * a * b ^ 2 * c + 38 * a * b ^ 2 + 2 * a * b * c ^ 2 + 36 * a * b * c + 102 * a * b + 2 * a * c ^ 2 + 38 * a * c + 60 * a + b ^ 4 + 2 * b ^ 3 * c + 14 * b ^ 3 + b ^ 2 * c ^ 2 + 20 * b ^ 2 * c + 65 * b ^ 2 + 6 * b * c ^ 2 + 58 * b * c + 112 * b + 5 * c ^ 2 + 40 * c + 44 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Prop 5.1: Y - 2Q > 0 on ConeO1 -/
theorem prop51_Y_sub_2Q_pos (P Q R : ℚ) (h : ConeO1 P Q R) : (0 : ℚ) < P*Q - P*R + Q*R - 2*Q := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 2 + 2 * a * b + 4 * a + b ^ 2 + b * c + 5 * b + c + 4 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Prop 5.1: Z - 2R > 0 on ConeO1 -/
theorem prop51_Z_sub_2R_pos (P Q R : ℚ) (h : ConeO1 P Q R) : (0 : ℚ) < -P*Q + P*R + Q*R - 2*R := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 2 + 2 * a * b + 2 * a * c + 6 * a + b ^ 2 + b * c + 5 * b + 3 * c + 6 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Prop 5.1 Regime 2: e1 > 0 on ConeO1 -/
theorem prop51_e1_pos (P Q R : ℚ) (h : ConeO1 P Q R) : (0 : ℚ) < -P^2*Q^2 + P^2*Q*R + P^2*Q - P^2*R + P*Q^2*R + P*Q^2 - 2*P*Q - Q^2*R := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 13 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 26 * a ^ 2 * b + 13 * a ^ 2 * c + 55 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 14 * a * b ^ 2 + 12 * a * b * c + 65 * a * b + 27 * a * c + 92 * a + b ^ 3 + b ^ 2 * c + 12 * b ^ 2 + 10 * b * c + 45 * b + 17 * c + 50 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Prop 5.1 Regime 2: exact algebraic decomposition `e2 = (Q - P) * X + 2 * P * Q * (P - 1)`. -/
theorem prop51_e2_identity (P Q R : ℚ) :
    P ^ 2 * Q - P ^ 2 * R + P * Q ^ 2 + 2 * P * Q * R - 2 * P * Q - Q ^ 2 * R =
    (Q - P) * (P * Q + P * R - Q * R) + 2 * P * Q * (P - 1) := by ring

/-- Prop 5.1 Regime 2: exact algebraic decomposition `Delta = 2 * Q * R * X + (Y * Z - 4 * P * Q * R)`. -/
theorem prop51_Delta_identity (P Q R : ℚ) :
    (P * Q + P * R - Q * R) * (P * Q - P * R + Q * R) +
    (P * Q + P * R - Q * R) * (-P * Q + P * R + Q * R) +
    (P * Q - P * R + Q * R) * (-P * Q + P * R + Q * R) - 4 * P * Q * R =
    2 * Q * R * (P * Q + P * R - Q * R) +
    ((P * Q - P * R + Q * R) * (-P * Q + P * R + Q * R) - 4 * P * Q * R) := by ring

/-- Prop 5.1 Boundary: `K(P, Q, R) ≡ P^2 Q^2 (mod R)`, so `R ∣ K` is impossible for distinct primes. -/
theorem prop51_K_mod_R (P Q R : ℤ) :
    (P ^ 2 * Q ^ 2 + R ^ 2 * (P ^ 2 - P + Q ^ 2 - Q) +
      R * (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q)) % R = (P ^ 2 * Q ^ 2) % R := by
  have h : P ^ 2 * Q ^ 2 + R ^ 2 * (P ^ 2 - P + Q ^ 2 - Q) +
      R * (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q) =
      P ^ 2 * Q ^ 2 + R * (R * (P ^ 2 - P + Q ^ 2 - Q) + (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q)) := by ring
  rw [h, Int.add_mul_emod_self_left]

/-- Prop 5.1 Regime 3: `K(2, Q, R) > 0` for all `3 ≤ Q` and `Q + 2 ≤ R`. -/
theorem prop51_K_pos_p2 (Q R : ℚ) (hQ : 3 ≤ Q) (hR : Q + 2 ≤ R) :
    0 < 2 ^ 2 * Q ^ 2 + R ^ 2 * (2 ^ 2 - 2 + Q ^ 2 - Q) +
      R * (-2 * 2 ^ 2 * Q - 2 * 2 * Q ^ 2 + 3 * 2 * Q) := by
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + b := ⟨Q - 3, by linarith, by ring⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < b ^ 4 + 2 * b ^ 3 * c + 11 * b ^ 3 + b ^ 2 * c ^ 2 + 16 * b ^ 2 * c + 41 * b ^ 2 + 5 * b * c ^ 2 + 40 * b * c + 57 * b + 8 * c ^ 2 + 38 * c + 26 by positivity) (by simp only [hQeq, hReq]; ring)

/-- Prop 5.1 Regime 3: `K(P, Q, R) > 0` for `3 ≤ P`, `2P - 1 ≤ Q`, `Q + 2 ≤ R`. -/
theorem prop51_K_pos_q_ge_2p_sub_1 (P Q R : ℚ) (hP : 3 ≤ P) (hQ : 2 * P - 1 ≤ Q) (hR : Q + 2 ≤ R) :
    0 < P ^ 2 * Q ^ 2 + R ^ 2 * (P ^ 2 - P + Q ^ 2 - Q) +
      R * (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q) := by
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 3 + a := ⟨P - 3, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 5 + 2 * a + b := ⟨Q - (2 * P - 1), by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 7 + 2 * a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < 8 * a ^ 3 * b + 8 * a ^ 3 * c + 8 * a ^ 3 + 12 * a ^ 2 * b ^ 2 + 16 * a ^ 2 * b * c + 76 * a ^ 2 * b + 5 * a ^ 2 * c ^ 2 + 70 * a ^ 2 * c + 64 * a ^ 2 + 6 * a * b ^ 3 + 10 * a * b ^ 2 * c + 70 * a * b ^ 2 + 4 * a * b * c ^ 2 + 85 * a * b * c + 228 * a * b + 23 * a * c ^ 2 + 193 * a * c + 164 * a + b ^ 4 + 2 * b ^ 3 * c + 17 * b ^ 3 + b ^ 2 * c ^ 2 + 26 * b ^ 2 * c + 99 * b ^ 2 + 9 * b * c ^ 2 + 109 * b * c + 217 * b + 26 * c ^ 2 + 169 * c + 134 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Prop 5.1 Regime 3: `K(P, Q, R) > 0` whenever `P + 1 ≤ Q ≤ 2P - 3` and `R ≥ P(Q - 2)/(Q - P)`. -/
theorem prop51_K_pos_r_ge_r0 (P Q R : ℚ) (hQlo : P + 1 ≤ Q) (hQhi : Q ≤ 2 * P - 3)
    (hR : P * (Q - 2) / (Q - P) ≤ R) :
    0 < P ^ 2 * Q ^ 2 + R ^ 2 * (P ^ 2 - P + Q ^ 2 - Q) +
      R * (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q) := by
  obtain ⟨v, hv, hv_def⟩ : ∃ v : ℚ, 0 ≤ v ∧ v = Q - P - 1 := ⟨Q - P - 1, by linarith, rfl⟩
  obtain ⟨u, hu, hu_def⟩ : ∃ u : ℚ, 0 ≤ u ∧ u = 2 * P - Q - 3 := ⟨2 * P - Q - 3, by linarith, rfl⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = P * (Q - 2) / (Q - P) + c := ⟨R - P * (Q - 2) / (Q - P), by linarith, by ring⟩
  have hPeq : P = v + 4 + u := by linarith
  have hQeq : Q = 2 * v + 5 + u := by linarith
  have hd : Q - P ≠ 0 := ne_of_gt (by linarith)
  have h1v : (0 : ℚ) < 1 + v := by linarith
  refine lt_of_lt_of_eq (div_pos (show (0 : ℚ) < 2 * u ^ 6 + 14 * u ^ 5 * v + 40 * u ^ 5 + 38 * u ^ 4 * v ^ 2 + 4 * u ^ 4 * v * c + 226 * u ^ 4 * v + 4 * u ^ 4 * c + 324 * u ^ 4 + 50 * u ^ 3 * v ^ 3 + 20 * u ^ 3 * v ^ 2 * c + 468 * u ^ 3 * v ^ 2 + 76 * u ^ 3 * v * c + 1404 * u ^ 3 * v + 56 * u ^ 3 * c + 1350 * u ^ 3 + 32 * u ^ 2 * v ^ 4 + 36 * u ^ 2 * v ^ 3 * c + 426 * u ^ 2 * v ^ 3 + 2 * u ^ 2 * v ^ 2 * c ^ 2 + 241 * u ^ 2 * v ^ 2 * c + 2036 * u ^ 2 * v ^ 2 + 4 * u ^ 2 * v * c ^ 2 + 490 * u ^ 2 * v * c + 4136 * u ^ 2 * v + 2 * u ^ 2 * c ^ 2 + 285 * u ^ 2 * c + 3016 * u ^ 2 + 8 * u * v ^ 5 + 28 * u * v ^ 4 * c + 152 * u * v ^ 4 + 6 * u * v ^ 3 * c ^ 2 + 267 * u * v ^ 3 * c + 1076 * u * v ^ 3 + 28 * u * v ^ 2 * c ^ 2 + 911 * u * v ^ 2 * c + 3582 * u * v ^ 2 + 38 * u * v * c ^ 2 + 1289 * u * v * c + 5632 * u * v + 16 * u * c ^ 2 + 617 * u * c + 3360 * u + 8 * v ^ 5 * c + 8 * v ^ 5 + 5 * v ^ 4 * c ^ 2 + 98 * v ^ 4 * c + 120 * v ^ 4 + 35 * v ^ 3 * c ^ 2 + 465 * v ^ 3 * c + 700 * v ^ 3 + 87 * v ^ 2 * c ^ 2 + 1064 * v ^ 2 * c + 1976 * v ^ 2 + 89 * v * c ^ 2 + 1157 * v * c + 2688 * v + 32 * c ^ 2 + 468 * c + 1408 by positivity) (pow_pos h1v 2)) ?_
  rw [hReq, hPeq, hQeq]
  have hsub : (2 * v + 5 + u) - (v + 4 + u) = 1 + v := by ring
  rw [hsub]; field_simp [ne_of_gt h1v]; ring

/-- Prop 5.1 Subcase 3b (`W8`): the 17th-orbit numerator `P_w8` is strictly positive
on the entire Regime 3 interval `Q + 2 ≤ R ≤ P(Q - 2)/(Q - P)` (by linearity in `R`). -/
theorem prop51_W8_17th_orbit_pos (P Q R : ℚ) (hQlo : P + 1 ≤ Q) (hQhi : Q ≤ 2 * P - 3)
    (hRlo : Q + 2 ≤ R) (hRhi : R ≤ P * (Q - 2) / (Q - P)) :
    0 < -(P ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 - P * Q * R + P * Q + P * R + Q ^ 2 * R) := by
  obtain ⟨v, hv, hv_def⟩ : ∃ v : ℚ, 0 ≤ v ∧ v = Q - P - 1 := ⟨Q - P - 1, by linarith, rfl⟩
  obtain ⟨u, hu, hu_def⟩ : ∃ u : ℚ, 0 ≤ u ∧ u = 2 * P - Q - 3 := ⟨2 * P - Q - 3, by linarith, rfl⟩
  have hPeq : P = v + 4 + u := by linarith
  have hQeq : Q = 2 * v + 5 + u := by linarith
  have hd : Q - P ≠ 0 := ne_of_gt (by linarith)
  have h1v : (0 : ℚ) < 1 + v := by linarith
  have hPlo : 0 < -(P ^ 2 * Q - P ^ 2 * (Q + 2) - P * Q ^ 2 - P * Q * (Q + 2) + P * Q + P * (Q + 2) + Q ^ 2 * (Q + 2)) :=
    lt_of_lt_of_eq (show (0 : ℚ) < u ^ 3 + 4 * u ^ 2 * v + 13 * u ^ 2 + 4 * u * v ^ 2 + 28 * u * v + 49 * u + 6 * v ^ 2 + 34 * v + 49 by positivity) (by simp only [hPeq, hQeq]; ring)
  have hPhi : 0 < -(P ^ 2 * Q - P ^ 2 * (P * (Q - 2) / (Q - P)) - P * Q ^ 2 - P * Q * (P * (Q - 2) / (Q - P)) +
      P * Q + P * (P * (Q - 2) / (Q - P)) + Q ^ 2 * (P * (Q - 2) / (Q - P))) := by
    refine lt_of_lt_of_eq (div_pos (show (0 : ℚ) < u ^ 4 + 4 * u ^ 3 * v + 13 * u ^ 3 + 5 * u ^ 2 * v ^ 2 + 37 * u ^ 2 * v + 61 * u ^ 2 + 2 * u * v ^ 3 + 28 * u * v ^ 2 + 108 * u * v + 121 * u + 4 * v ^ 3 + 35 * v ^ 2 + 97 * v + 84 by positivity) h1v) ?_
    rw [hPeq, hQeq]
    have hsub : (2 * v + 5 + u) - (v + 4 + u) = 1 + v := by ring
    rw [hsub]; field_simp [ne_of_gt h1v]; ring
  have hlin : -(P ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 - P * Q * R + P * Q + P * R + Q ^ 2 * R) =
      (-(P ^ 2 * Q - P ^ 2 * (Q + 2) - P * Q ^ 2 - P * Q * (Q + 2) + P * Q + P * (Q + 2) + Q ^ 2 * (Q + 2))) +
      (P ^ 2 + P * Q - P - Q ^ 2) * (R - (Q + 2)) := by ring
  have hlin_hi : -(P ^ 2 * Q - P ^ 2 * (P * (Q - 2) / (Q - P)) - P * Q ^ 2 - P * Q * (P * (Q - 2) / (Q - P)) +
      P * Q + P * (P * (Q - 2) / (Q - P)) + Q ^ 2 * (P * (Q - 2) / (Q - P))) =
      (-(P ^ 2 * Q - P ^ 2 * (Q + 2) - P * Q ^ 2 - P * Q * (Q + 2) + P * Q + P * (Q + 2) + Q ^ 2 * (Q + 2))) +
      (P ^ 2 + P * Q - P - Q ^ 2) * (P * (Q - 2) / (Q - P) - (Q + 2)) := by ring
  by_cases hc : 0 ≤ P ^ 2 + P * Q - P - Q ^ 2
  · have : 0 ≤ (P ^ 2 + P * Q - P - Q ^ 2) * (R - (Q + 2)) := mul_nonneg hc (by linarith)
    linarith
  · push_neg at hc
    have : (P ^ 2 + P * Q - P - Q ^ 2) * (P * (Q - 2) / (Q - P) - (Q + 2)) ≤
           (P ^ 2 + P * Q - P - Q ^ 2) * (R - (Q + 2)) := by nlinarith
    linarith

/-- Check #01 (`thm:R1-all` Step 1): Numerator of `f_3` on orbit `g`. -/
def f3_num (P Q R : ℚ) (g : Orb18) : ℚ :=
  H_poly P Q R + Q * (P * R - P - R) * uPP g.1.val P
    + P * (Q * R - Q - R) * uPP g.2.1.val Q
    + P * Q * uPP g.1.val P * uPP g.2.1.val Q * uR g.2.2.val R

/-- Check #01 (`thm:R1-all` Step 1): `f_3(g) ≥ 0` on all 17 non-zero orbits (Order 1). -/
theorem check01_f3_nonneg_O1 (P Q R : ℚ) (h : ConeO1Prime P Q R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ f3_num P Q R g := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  unfold f3_num
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 20 * a * b + 8 * a * c + 42 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 7 * c + 29 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 20 * a * b + 8 * a * c + 42 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 7 * c + 29 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 10 * a * b + 4 * a * c + 23 * a + b ^ 2 + b * c + 8 * b + 3 * c + 15 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 10 * a * b + 4 * a * c + 23 * a + b ^ 2 + b * c + 8 * b + 3 * c + 15 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 26 * a ^ 2 * b + 8 * a ^ 2 * c + 52 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 16 * a * b ^ 2 + 10 * a * b * c + 71 * a * b + 20 * a * c + 94 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 19 * b ^ 2 + 11 * b * c + 58 * b + 15 * c + 57 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 26 * a ^ 2 * b + 8 * a ^ 2 * c + 52 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 16 * a * b ^ 2 + 10 * a * b * c + 71 * a * b + 20 * a * c + 94 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 19 * b ^ 2 + 11 * b * c + 58 * b + 15 * c + 57 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 11 * a * b + 4 * a * c + 24 * a + 2 * b ^ 2 + 2 * b * c + 14 * b + 4 * c + 20 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 11 * a * b + 4 * a * c + 24 * a + 2 * b ^ 2 + 2 * b * c + 14 * b + 4 * c + 20 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 10 * a ^ 2 + a * b ^ 2 + a * b * c + 12 * a * b + 5 * a * c + 31 * a + 2 * b ^ 2 + 2 * b * c + 16 * b + 6 * c + 30 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 26 * a ^ 2 * b + 7 * a ^ 2 * c + 51 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 16 * a * b ^ 2 + 9 * a * b * c + 71 * a * b + 16 * a * c + 92 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 20 * b ^ 2 + 10 * b * c + 62 * b + 12 * c + 60 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 15 * a ^ 2 * b + 7 * a ^ 2 * c + 43 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 35 * a * b + 15 * a * c + 69 * a + 4 * b ^ 2 + 4 * b * c + 26 * b + 10 * c + 38 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 15 * a ^ 2 * b + 7 * a ^ 2 * c + 43 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 35 * a * b + 15 * a * c + 69 * a + 4 * b ^ 2 + 4 * b * c + 26 * b + 10 * c + 38 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 14 * a ^ 2 * b + 6 * a ^ 2 * c + 41 * a ^ 2 + 3 * a * b ^ 2 + 3 * a * b * c + 28 * a * b + 11 * a * c + 61 * a + 2 * b ^ 2 + 2 * b * c + 16 * b + 6 * c + 30 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 13 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 26 * a ^ 2 * b + 13 * a ^ 2 * c + 55 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 15 * a * b ^ 2 + 12 * a * b * c + 67 * a * b + 27 * a * c + 93 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 18 * b ^ 2 + 12 * b * c + 54 * b + 18 * c + 54 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Check #01 (`thm:R1-all` Step 1): `f_3(0) > PQ / 2` on Order 1. -/
theorem check01_f3_origin_O1 (P Q R : ℚ) (h : ConeO1Prime P Q R) :
    (P*Q/2) < (P*Q*(P*Q*R - P*Q - R)/(2*P*Q*R - P*Q - P*R - Q*R)) := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  rw [← sub_pos]
  have hd0 : (2*P*Q*R - P*Q - P*R - Q*R : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < 2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 20 * a * b + 8 * a * c + 42 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 7 * c + 29 by positivity) (by ring))
  have hden : (0 : ℚ) < 4 * a ^ 3 + 8 * a ^ 2 * b + 4 * a ^ 2 * c + 34 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 40 * a * b + 16 * a * c + 84 * a + 6 * b ^ 2 + 6 * b * c + 40 * b + 14 * c + 58 := by positivity
  have hnum : (0 : ℚ) < a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 13 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 26 * a ^ 2 * b + 13 * a ^ 2 * c + 55 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 15 * a * b ^ 2 + 12 * a * b * c + 67 * a * b + 27 * a * c + 93 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 18 * b ^ 2 + 12 * b * c + 54 * b + 18 * c + 54 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring

/-- Check #02 (`thm:even-complete`, Section 8): Numerator of `f_{2,odd}` on orbit `g`. -/
def f2odd_num (Q R : ℚ) (g : Orb18) : ℚ :=
  (5 * Q * R - 4 * Q - 4 * R) + Q * R * vPP g.1.val 2 + 2 * Q * (R - 2) * uPP g.1.val 2
    + 4 * (Q * R - Q - R) * uPP g.2.1.val Q
    + 4 * Q * uPP g.1.val 2 * uPP g.2.1.val Q * uR g.2.2.val R

/-- Check #02 (`thm:even-complete`): `f_{2,odd}(g) ≥ 0` on all 17 non-zero orbits (Order 1: `P=2`). -/
theorem check02_f2odd_nonneg_O1 (Q R : ℚ) (hQ : 3 ≤ Q) (hR : Q + 2 ≤ R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ f2odd_num Q R g := by
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + b := ⟨Q - 3, by linarith, by ring⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  unfold f2odd_num
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 24 * b + 8 * c + 28 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 24 * b + 8 * c + 28 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 4 * b ^ 2 * c + 36 * b ^ 2 + 20 * b * c + 100 * b + 24 * c + 84 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 4 * b ^ 2 * c + 36 * b ^ 2 + 20 * b * c + 100 * b + 24 * c + 84 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 28 * b + 8 * c + 40 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 28 * b + 8 * c + 40 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 32 * b + 12 * c + 60 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 4 * b ^ 2 * c + 40 * b ^ 2 + 20 * b * c + 124 * b + 24 * c + 120 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 8 * b ^ 2 + 8 * b * c + 52 * b + 20 * c + 76 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 8 * b ^ 2 + 8 * b * c + 52 * b + 20 * c + 76 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 32 * b + 12 * c + 60 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 4 * b ^ 2 * c + 36 * b ^ 2 + 24 * b * c + 108 * b + 36 * c + 108 by positivity) (by simp only [hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Check #02 (`thm:even-complete`): `f_{2,odd}(0) > 4Q / 3` on Order 1 (`P=2`). -/
theorem check02_f2odd_origin_O1 (Q R : ℚ) (hQ : 3 ≤ Q) (hR : Q + 2 ≤ R) :
    (4*Q/3) < ((6*Q*R + 4*Q*(Q - 1)*(R - 1) + 2*Q*(R - 2) - 4*Q - 4*R + (Q - 1)*(4*Q*R - 4*Q - 4*R))/(5*Q*R - 4*Q - 4*R)) := by
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + b := ⟨Q - 3, by linarith, by ring⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  rw [← sub_pos]
  have hd0 : (5*Q*R - 4*Q - 4*R : ℚ) ≠ 0 := ne_of_gt (by simp only [hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < 5 * b ^ 2 + 5 * b * c + 32 * b + 11 * c + 43 by positivity) (by ring))
  have hden : (0 : ℚ) < 15 * b ^ 2 + 15 * b * c + 96 * b + 33 * c + 129 := by positivity
  have hnum : (0 : ℚ) < 4 * b ^ 3 + 4 * b ^ 2 * c + 40 * b ^ 2 + 28 * b * c + 140 * b + 48 * c + 168 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring

/-- Check #03 (`lem:upper-bound`(2)): `R`-free Delsarte certificate numerator. -/
def lem_ub2_num (P Q : ℚ) (g : Orb18) : ℚ :=
  (Q - 1) * (1 + uPP g.2.1.val Q + vPP g.1.val P * uPP g.2.1.val Q) + vPP g.1.val P * vPP g.2.1.val Q

/-- Check #03 (`lem:upper-bound`(2)): `R`-free certificate `≥ 0` on all 17 non-zero orbits (ALL `2 ≤ P < Q`). -/
theorem check03_lem_ub2_nonneg (P Q : ℚ) (hP : 2 ≤ P) (hQ : P + 1 ≤ Q) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ lem_ub2_num P Q g := by
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  unfold lem_ub2_num
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + 3 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + 3 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ b + 1 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ b + 1 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + 7 * a ^ 2 + a * b ^ 2 + 9 * a * b + 16 * a + 2 * b ^ 2 + 10 * b + 12 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + 7 * a ^ 2 + a * b ^ 2 + 9 * a * b + 16 * a + 2 * b ^ 2 + 10 * b + 12 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ b + 1 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ b + 1 by positivity) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + 7 * a ^ 2 + a * b ^ 2 + 9 * a * b + 16 * a + 2 * b ^ 2 + 10 * b + 12 by positivity) (by simp only [hPeq, hQeq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Check #03 (`lem:upper-bound`(2)): origin value equals `P * Q`. -/
theorem check03_lem_ub2_origin (P Q : ℚ) (hQ : 2 ≤ Q) :
    lem_ub2_num P Q orbZeroPhys / (Q - 1) = P * Q := by
  have hQ1 : Q - 1 ≠ 0 := by linarith
  simp [lem_ub2_num, orbZeroPhys, uPP, vPP]
  field_simp [hQ1]; ring

/-- Theorem 7.2 Step 0 (`f_{p,q^2,r}`): numerator on orbit `g`. -/
def fpq2r_num (P Q R : ℚ) (g : Orb18) : ℚ :=
  (2 * P * Q - P ^ 2 - Q) * (R - 1) + Q * (P - 1) * (R - 1) * vPP g.1.val P
    + P * (Q - P) * (R - 1) * uPP g.2.1.val Q
    + P * Q * uPP g.1.val P * uPP g.2.1.val Q * uR g.2.2.val R

/-- Theorem 7.2 Step 0: `f_{p,q^2,r} ≥ 0` on all 18 orbits of `ConeO1`. -/
theorem thm72_fpq2r_nonneg (P Q R : ℚ) (h : ConeO1 P Q R) (g : Orb18) :
    0 ≤ fpq2r_num P Q R g := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  unfold fpq2r_num
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 * b + a ^ 2 + a * b ^ 2 + a * b * c + 6 * a * b + a * c + 5 * a + 2 * b ^ 2 + 2 * b * c + 8 * b + 2 * c + 6 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 * b + a ^ 2 + a * b ^ 2 + a * b * c + 6 * a * b + a * c + 5 * a + 2 * b ^ 2 + 2 * b * c + 8 * b + 2 * c + 6 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 * b + a ^ 3 + 2 * a ^ 2 * b ^ 2 + a ^ 2 * b * c + 10 * a ^ 2 * b + a ^ 2 * c + 8 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 11 * a * b ^ 2 + 6 * a * b * c + 31 * a * b + 5 * a * c + 21 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 14 * b ^ 2 + 8 * b * c + 30 * b + 6 * c + 18 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 * b + a ^ 3 + 2 * a ^ 2 * b ^ 2 + a ^ 2 * b * c + 10 * a ^ 2 * b + a ^ 2 * c + 8 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 11 * a * b ^ 2 + 6 * a * b * c + 31 * a * b + 5 * a * c + 21 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 14 * b ^ 2 + 8 * b * c + 30 * b + 6 * c + 18 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 9 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 13 * a ^ 2 * b + 6 * a ^ 2 * c + 30 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 28 * a * b + 12 * a * c + 44 * a + 4 * b ^ 2 + 4 * b * c + 20 * b + 8 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 9 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 13 * a ^ 2 * b + 6 * a ^ 2 * c + 30 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 28 * a * b + 12 * a * c + 44 * a + 4 * b ^ 2 + 4 * b * c + 20 * b + 8 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 9 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 12 * a ^ 2 * b + 6 * a ^ 2 * c + 28 * a ^ 2 + 3 * a * b ^ 2 + 3 * a * b * c + 21 * a * b + 11 * a * c + 34 * a + 2 * b ^ 2 + 2 * b * c + 10 * b + 6 * c + 12 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 10 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 14 * a ^ 2 * b + 7 * a ^ 2 * c + 37 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 32 * a * b + 16 * a * c + 60 * a + 4 * b ^ 2 + 4 * b * c + 24 * b + 12 * c + 36 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 24 * a ^ 2 * b + 7 * a ^ 2 * c + 44 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 15 * a * b ^ 2 + 9 * a * b * c + 62 * a * b + 16 * a * c + 76 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 18 * b ^ 2 + 10 * b * c + 52 * b + 12 * c + 48 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 9 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 13 * a ^ 2 * b + 6 * a ^ 2 * c + 30 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 28 * a * b + 12 * a * c + 44 * a + 4 * b ^ 2 + 4 * b * c + 20 * b + 8 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 9 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 13 * a ^ 2 * b + 6 * a ^ 2 * c + 30 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 28 * a * b + 12 * a * c + 44 * a + 4 * b ^ 2 + 4 * b * c + 20 * b + 8 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 10 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 13 * a ^ 2 * b + 6 * a ^ 2 * c + 35 * a ^ 2 + 3 * a * b ^ 2 + 3 * a * b * c + 25 * a * b + 11 * a * c + 50 * a + 2 * b ^ 2 + 2 * b * c + 14 * b + 6 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 * b + a ^ 3 * c + 2 * a ^ 3 + 2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 11 * a ^ 2 * b + 7 * a ^ 2 * c + 14 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 11 * a * b ^ 2 + 9 * a * b * c + 34 * a * b + 16 * a * c + 32 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 14 * b ^ 2 + 10 * b * c + 32 * b + 12 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + a ^ 4 * c + 12 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 2 * a ^ 3 * b * c + 28 * a ^ 3 * b + 9 * a ^ 3 * c + 57 * a ^ 3 + a ^ 2 * b ^ 3 + a ^ 2 * b ^ 2 * c + 20 * a ^ 2 * b ^ 2 + 13 * a ^ 2 * b * c + 97 * a ^ 2 * b + 30 * a ^ 2 * c + 134 * a ^ 2 + 4 * a * b ^ 3 + 4 * a * b ^ 2 * c + 44 * a * b ^ 2 + 28 * a * b * c + 148 * a * b + 44 * a * c + 156 * a + 4 * b ^ 3 + 4 * b ^ 2 * c + 32 * b ^ 2 + 20 * b * c + 84 * b + 24 * c + 72 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Theorem 7.2 Step 0: `f_{p,q^2,r}(0) > PQ / 2` on `ConeO1`. -/
theorem thm72_fpq2r_origin (P Q R : ℚ) (h : ConeO1 P Q R) :
    (P*Q/2) < (P^2*Q*(Q - 1)/(-P^2 + 2*P*Q - Q)) := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 4 + a + b + c := ⟨R - Q - 1, by linarith, by linarith⟩
  rw [← sub_pos]
  have hd0 : (-P^2 + 2*P*Q - Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 2 + 2 * a * b + 5 * a + 3 * b + 5 by positivity) (by ring))
  have hden : (0 : ℚ) < 2 * a ^ 2 + 4 * a * b + 10 * a + 6 * b + 10 := by positivity
  have hnum : (0 : ℚ) < a ^ 4 + a ^ 3 * b + 8 * a ^ 3 + 6 * a ^ 2 * b + 24 * a ^ 2 + a * b ^ 2 + 14 * a * b + 33 * a + 2 * b ^ 2 + 12 * b + 18 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring

/-- Theorem 7.2 Step 3 (f_{pr}): nonnegative on all 17 non-zero orbits of `ConeO1Prime`. -/
theorem thm72_s3_fpr_nonneg (P Q R : ℚ) (h : ConeO1Prime P Q R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ (1 + uPP g.2.1.val Q) * ((R - 1) + vPP g.1.val P * uR g.2.2.val R) := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + c + 5 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 3 * c + 15 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ b + c + 3 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + a * b + a * c + 6 * a + 2 * b + 2 * c + 8 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a * c + 3 * a + b ^ 2 + b * c + 6 * b + 3 * c + 9 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 11 * a * b + 5 * a * c + 26 * a + 2 * b ^ 2 + 2 * b * c + 14 * b + 6 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ b + c + 3 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + a * b + a * c + 6 * a + 2 * b + 2 * c + 8 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a * c + 3 * a + b ^ 2 + b * c + 6 * b + 3 * c + 9 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Theorem 7.2 Step 3 (f_{pqr}): nonnegative on all 17 non-zero orbits of `ConeO1Prime`. -/
theorem thm72_s3_fpqr_nonneg (P Q R : ℚ) (h : ConeO1Prime P Q R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ (1 + uPP g.2.1.val Q) * ((Q - 1) * (R - 1) + vPP g.1.val P * vPP g.2.1.val Q * uR g.2.2.val R) := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 7 * a + b ^ 2 + b * c + 7 * b + 3 * c + 12 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 3 * a ^ 2 * b + a ^ 2 * c + 10 * a ^ 2 + 3 * a * b ^ 2 + 2 * a * b * c + 20 * a * b + 5 * a * c + 31 * a + b ^ 3 + b ^ 2 * c + 10 * b ^ 2 + 5 * b * c + 31 * b + 6 * c + 30 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 7 * a + b ^ 2 + b * c + 6 * b + 2 * c + 9 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a + b ^ 2 + b * c + 5 * b + c + 4 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 * b + a ^ 2 * c + 3 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 11 * a * b + 5 * a * c + 15 * a + b ^ 3 + b ^ 2 * c + 8 * b ^ 2 + 5 * b * c + 21 * b + 6 * c + 18 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 24 * a ^ 2 * b + 7 * a ^ 2 * c + 44 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 15 * a * b ^ 2 + 9 * a * b * c + 62 * a * b + 16 * a * c + 76 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 18 * b ^ 2 + 10 * b * c + 52 * b + 12 * c + 48 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 7 * a + b ^ 2 + b * c + 6 * b + 2 * c + 9 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a + b ^ 2 + b * c + 5 * b + c + 4 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 * b + a ^ 2 * c + 3 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 11 * a * b + 5 * a * c + 15 * a + b ^ 3 + b ^ 2 * c + 8 * b ^ 2 + 5 * b * c + 21 * b + 6 * c + 18 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Theorem 7.2 Step 3 (f_r): nonnegative on all 17 non-zero orbits of `ConeO1Prime`. -/
theorem thm72_s3_fr_nonneg (P Q R : ℚ) (h : ConeO1Prime P Q R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ 2 * (R - 1) + (R - 1) * uPP g.2.1.val Q + (Q - 1) * uR g.2.2.val R + vPP g.1.val P * uPP g.2.1.val Q * uR g.2.2.val R := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + 2 * c + 6 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ c + 1 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + 2 * c + 6 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + c + 3 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + 2 * a + b ^ 2 + b * c + 6 * b + 2 * c + 8 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a * c + 4 * a + b ^ 2 + b * c + 6 * b + 4 * c + 12 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 12 * a * b + 5 * a * c + 28 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 8 * c + 32 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + 2 * c + 6 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + c + 3 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + 2 * a + b ^ 2 + b * c + 6 * b + 2 * c + 8 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a * c + 4 * a + b ^ 2 + b * c + 6 * b + 4 * c + 12 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Theorem 7.2 Step 3 (f_{qr}): nonnegative on all 17 non-zero orbits of `ConeO1Prime`. -/
theorem thm72_s3_fqr_nonneg (P Q R : ℚ) (h : ConeO1Prime P Q R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ 2 * (R - 1) + (R - 1) * uPP g.2.1.val Q + vPP g.2.1.val Q * uR g.2.2.val R + vPP g.1.val P * uPP g.2.1.val Q * uR g.2.2.val R := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a + 2 * b + 2 * c + 9 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + c + 4 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ c + 1 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 + 2 * a * b + a * c + 8 * a + b ^ 2 + b * c + 8 * b + 4 * c + 16 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a + 2 * b + 2 * c + 9 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + c + 4 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + c + 3 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + 2 * a + b ^ 2 + b * c + 6 * b + 2 * c + 8 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a * c + 4 * a + b ^ 2 + b * c + 6 * b + 4 * c + 12 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 12 * a * b + 5 * a * c + 28 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 8 * c + 32 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a + 2 * b + 2 * c + 9 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + b + c + 4 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a + c + 3 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + 2 * a + b ^ 2 + b * c + 6 * b + 2 * c + 8 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a * c + 4 * a + b ^ 2 + b * c + 6 * b + 4 * c + 12 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Theorem 7.2 Step 3 (f_{pq}): nonnegative on all 17 non-zero orbits of `ConeO1Prime`. -/
theorem thm72_s3_fpq_nonneg (P Q R : ℚ) (h : ConeO1Prime P Q R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ (Q - 1) * H_poly P Q R + (Q - 1) * P * (Q * R - Q - R) * uPP g.2.1.val Q + Q * (P * R - P - R) * vPP g.1.val P * vPP g.2.1.val Q + (Q - 1) * P * Q * vPP g.1.val P * uPP g.2.1.val Q * uR g.2.2.val R := by
  rcases h with ⟨hP, hQ, hR⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 3 + a + b := ⟨Q - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 5 + a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 4 + 6 * a ^ 3 * b + 2 * a ^ 3 * c + 22 * a ^ 3 + 6 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 47 * a ^ 2 * b + 13 * a ^ 2 * c + 84 * a ^ 2 + 2 * a * b ^ 3 + 2 * a * b ^ 2 * c + 28 * a * b ^ 2 + 16 * a * b * c + 111 * a * b + 27 * a * c + 131 * a + 3 * b ^ 3 + 3 * b ^ 2 * c + 27 * b ^ 2 + 14 * b * c + 75 * b + 17 * c + 67 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 4 + 6 * a ^ 3 * b + 2 * a ^ 3 * c + 22 * a ^ 3 + 6 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 47 * a ^ 2 * b + 13 * a ^ 2 * c + 84 * a ^ 2 + 2 * a * b ^ 3 + 2 * a * b ^ 2 * c + 28 * a * b ^ 2 + 16 * a * b * c + 111 * a * b + 27 * a * c + 131 * a + 3 * b ^ 3 + 3 * b ^ 2 * c + 27 * b ^ 2 + 14 * b * c + 75 * b + 17 * c + 67 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 26 * a ^ 2 * b + 7 * a ^ 2 * c + 51 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 16 * a * b ^ 2 + 9 * a * b * c + 71 * a * b + 16 * a * c + 92 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 20 * b ^ 2 + 10 * b * c + 62 * b + 12 * c + 60 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 4 * a ^ 4 * b + a ^ 4 * c + 14 * a ^ 4 + 6 * a ^ 3 * b ^ 2 + 3 * a ^ 3 * b * c + 44 * a ^ 3 * b + 9 * a ^ 3 * c + 75 * a ^ 3 + 4 * a ^ 2 * b ^ 3 + 3 * a ^ 2 * b ^ 2 * c + 48 * a ^ 2 * b ^ 2 + 20 * a ^ 2 * b * c + 174 * a ^ 2 * b + 30 * a ^ 2 * c + 194 * a ^ 2 + a * b ^ 4 + a * b ^ 3 * c + 20 * a * b ^ 3 + 13 * a * b ^ 2 * c + 123 * a * b ^ 2 + 44 * a * b * c + 296 * a * b + 44 * a * c + 244 * a + 2 * b ^ 4 + 2 * b ^ 3 * c + 24 * b ^ 3 + 14 * b ^ 2 * c + 102 * b ^ 2 + 32 * b * c + 184 * b + 24 * c + 120 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 4 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 34 * a ^ 2 * b + 7 * a ^ 2 * c + 50 * a ^ 2 + 2 * a * b ^ 3 + 2 * a * b ^ 2 * c + 25 * a * b ^ 2 + 13 * a * b * c + 87 * a * b + 16 * a * c + 86 * a + 3 * b ^ 3 + 3 * b ^ 2 * c + 25 * b ^ 2 + 12 * b * c + 63 * b + 11 * c + 49 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 4 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 34 * a ^ 2 * b + 7 * a ^ 2 * c + 50 * a ^ 2 + 2 * a * b ^ 3 + 2 * a * b ^ 2 * c + 25 * a * b ^ 2 + 13 * a * b * c + 87 * a * b + 16 * a * c + 86 * a + 3 * b ^ 3 + 3 * b ^ 2 * c + 25 * b ^ 2 + 12 * b * c + 63 * b + 11 * c + 49 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + a ^ 4 * c + 13 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 2 * a ^ 3 * b * c + 29 * a ^ 3 * b + 8 * a ^ 3 * c + 63 * a ^ 3 + a ^ 2 * b ^ 3 + a ^ 2 * b ^ 2 * c + 19 * a ^ 2 * b ^ 2 + 11 * a ^ 2 * b * c + 97 * a ^ 2 * b + 23 * a ^ 2 * c + 143 * a ^ 2 + 3 * a * b ^ 3 + 3 * a * b ^ 2 * c + 36 * a * b ^ 2 + 19 * a * b * c + 133 * a * b + 28 * a * c + 152 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 20 * b ^ 2 + 10 * b * c + 62 * b + 12 * c + 60 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 4 * a ^ 4 * b + 2 * a ^ 4 * c + 15 * a ^ 4 + 6 * a ^ 3 * b ^ 2 + 5 * a ^ 3 * b * c + 45 * a ^ 3 * b + 17 * a ^ 3 * c + 81 * a ^ 3 + 4 * a ^ 2 * b ^ 3 + 4 * a ^ 2 * b ^ 2 * c + 47 * a ^ 2 * b ^ 2 + 31 * a ^ 2 * b * c + 174 * a ^ 2 * b + 53 * a ^ 2 * c + 203 * a ^ 2 + a * b ^ 4 + a * b ^ 3 * c + 19 * a * b ^ 3 + 16 * a * b ^ 2 * c + 115 * a * b ^ 2 + 63 * a * b * c + 281 * a * b + 72 * a * c + 240 * a + 2 * b ^ 4 + 2 * b ^ 3 * c + 22 * b ^ 3 + 16 * b ^ 2 * c + 90 * b ^ 2 + 42 * b * c + 162 * b + 36 * c + 108 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 6 + 4 * a ^ 5 * b + a ^ 5 * c + 16 * a ^ 5 + 6 * a ^ 4 * b ^ 2 + 3 * a ^ 4 * b * c + 52 * a ^ 4 * b + 12 * a ^ 4 * c + 104 * a ^ 4 + 4 * a ^ 3 * b ^ 3 + 3 * a ^ 3 * b ^ 2 * c + 60 * a ^ 3 * b ^ 2 + 28 * a ^ 3 * b * c + 263 * a ^ 3 * b + 56 * a ^ 3 * c + 350 * a ^ 3 + a ^ 2 * b ^ 4 + a ^ 2 * b ^ 3 * c + 28 * a ^ 2 * b ^ 3 + 20 * a ^ 2 * b ^ 2 * c + 218 * a ^ 2 * b ^ 2 + 95 * a ^ 2 * b * c + 644 * a ^ 2 * b + 127 * a ^ 2 * c + 641 * a ^ 2 + 4 * a * b ^ 4 + 4 * a * b ^ 3 * c + 63 * a * b ^ 3 + 43 * a * b ^ 2 * c + 340 * a * b ^ 2 + 139 * a * b * c + 761 * a * b + 140 * a * c + 604 * a + 4 * b ^ 4 + 4 * b ^ 3 * c + 46 * b ^ 3 + 30 * b ^ 2 * c + 192 * b ^ 2 + 74 * b * c + 346 * b + 60 * c + 228 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 4 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 34 * a ^ 2 * b + 7 * a ^ 2 * c + 50 * a ^ 2 + 2 * a * b ^ 3 + 2 * a * b ^ 2 * c + 25 * a * b ^ 2 + 13 * a * b * c + 87 * a * b + 16 * a * c + 86 * a + 3 * b ^ 3 + 3 * b ^ 2 * c + 25 * b ^ 2 + 12 * b * c + 63 * b + 11 * c + 49 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 4 * a ^ 3 * b + a ^ 3 * c + 12 * a ^ 3 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 34 * a ^ 2 * b + 7 * a ^ 2 * c + 50 * a ^ 2 + 2 * a * b ^ 3 + 2 * a * b ^ 2 * c + 25 * a * b ^ 2 + 13 * a * b * c + 87 * a * b + 16 * a * c + 86 * a + 3 * b ^ 3 + 3 * b ^ 2 * c + 25 * b ^ 2 + 12 * b * c + 63 * b + 11 * c + 49 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + a ^ 4 * c + 13 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 2 * a ^ 3 * b * c + 29 * a ^ 3 * b + 8 * a ^ 3 * c + 63 * a ^ 3 + a ^ 2 * b ^ 3 + a ^ 2 * b ^ 2 * c + 19 * a ^ 2 * b ^ 2 + 11 * a ^ 2 * b * c + 97 * a ^ 2 * b + 23 * a ^ 2 * c + 143 * a ^ 2 + 3 * a * b ^ 3 + 3 * a * b ^ 2 * c + 36 * a * b ^ 2 + 19 * a * b * c + 133 * a * b + 28 * a * c + 152 * a + 2 * b ^ 3 + 2 * b ^ 2 * c + 20 * b ^ 2 + 10 * b * c + 62 * b + 12 * c + 60 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 4 * a ^ 4 * b + 2 * a ^ 4 * c + 15 * a ^ 4 + 6 * a ^ 3 * b ^ 2 + 5 * a ^ 3 * b * c + 45 * a ^ 3 * b + 17 * a ^ 3 * c + 81 * a ^ 3 + 4 * a ^ 2 * b ^ 3 + 4 * a ^ 2 * b ^ 2 * c + 47 * a ^ 2 * b ^ 2 + 31 * a ^ 2 * b * c + 174 * a ^ 2 * b + 53 * a ^ 2 * c + 203 * a ^ 2 + a * b ^ 4 + a * b ^ 3 * c + 19 * a * b ^ 3 + 16 * a * b ^ 2 * c + 115 * a * b ^ 2 + 63 * a * b * c + 281 * a * b + 72 * a * c + 240 * a + 2 * b ^ 4 + 2 * b ^ 3 * c + 22 * b ^ 3 + 16 * b ^ 2 * c + 90 * b ^ 2 + 42 * b * c + 162 * b + 36 * c + 108 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys, orbZeroFreq]

/-- Theorem 7.2 Step 4: `-M(P, Q, R) > 0` strictly on `3 ≤ P`, `2P + 1 ≤ Q`, `Q + 2 ≤ R`. -/
theorem thm72_s4_negM_pos_O1 (P Q R : ℚ) (hP : 3 ≤ P) (hQ : 2 * P + 1 ≤ Q) (hR : Q + 2 ≤ R) :
    0 < -(2 * P ^ 2 * Q * R - P ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 * R + P * Q ^ 2 - P * Q * R + Q * R) := by
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 3 + a := ⟨P - 3, by linarith, by ring⟩
  obtain ⟨b, hb, hQeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ Q = 7 + 2 * a + b := ⟨Q - (2 * P + 1), by linarith, by linarith⟩
  obtain ⟨c, hc, hReq⟩ : ∃ c : ℚ, 0 ≤ c ∧ R = 9 + 2 * a + b + c := ⟨R - Q - 2, by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < 4 * a ^ 3 * b + 8 * a ^ 3 + 4 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 50 * a ^ 2 * b + 5 * a ^ 2 * c + 84 * a ^ 2 + a * b ^ 3 + a * b ^ 2 * c + 29 * a * b ^ 2 + 15 * a * b * c + 197 * a * b + 30 * a * c + 285 * a + 3 * b ^ 3 + 3 * b ^ 2 * c + 50 * b ^ 2 + 26 * b * c + 245 * b + 44 * c + 312 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Theorem 5.2 & 8.1 arithmetic bounds on `ConeO1Prime`. -/
theorem order1_arith_bounds (P Q R : ℚ) (h : ConeO1Prime P Q R) :
    P ^ 2 < (P - 1) * R ∧ Q ^ 2 < (Q - 1) * R ∧ P ^ 2 * Q < P * Q ^ 2 ∧ P * Q ^ 2 < P * Q * R := by
  rcases h with ⟨hP, hQ, hR⟩
  have hPQ : 0 < P * Q := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Theorem 8.1 Part 3 (`p = 2, |A| = QR`): `R ∉ {0, Q, 2Q, Q + R - 2}` for distinct odd primes `3 ≤ Q < R`. -/
theorem even_p2_checkerboard_size_ne_R (Q R : ℕ) (hQ : 3 ≤ Q) (hQR : Q < R) (hprime : Nat.Prime R) :
    R ≠ 0 ∧ R ≠ Q ∧ R ≠ 2 * Q ∧ R ≠ Q + R - 2 := by
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro h2
  have hdvd : 2 ∣ R := ⟨Q, h2⟩
  rcases (Nat.dvd_prime hprime).mp hdvd with h | h <;> omega

end Fuglede.Zp2q2r.Order1
