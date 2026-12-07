module

public import Fuglede.Zp2q2r.Basic


@[expose] public section

/-! # Order 3 Check #11(i--ii) (`f_0` and `sol_2a`) -/

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order3

/-- Check #11(i) (`thm:order3`(4)): `R`-free physical function `f_0` identities on `ConeO3`. -/
theorem check11_part1_f0 (P Q R : ℚ) (h : ConeO3 P Q R) :
    1 + (1 / (P * (Q - 1))) * (P - 1) * (Q - 1) + ((2 * P - 1) / (P ^ 2 * (Q - 1))) * P * (P - 1) * (Q - 1) = 2 * P - 1 ∧
    1 - (1 / (P * (Q - 1))) * P * (Q - 1) = 0 ∧
    1 + (1 / (P * (Q - 1))) * (P - 1) * (Q - 1) - ((2 * P - 1) / (P ^ 2 * (Q - 1))) * P * (Q - 1) = 0 ∧
    1 - (1 / (P * (Q - 1))) * (P - 1) * Q - ((2 * P - 1) / (P ^ 2 * (Q - 1))) * P * (P - 1) * Q < 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  have hP0 : 0 < P := by linarith
  have hQ1 : 0 < Q - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [ne_of_gt hP0, ne_of_gt hQ1]; try ring
  · field_simp [ne_of_gt hP0, ne_of_gt hQ1]; try ring
  · field_simp [ne_of_gt hP0, ne_of_gt hQ1]; try ring
  · have hrew : 1 - (1 / (P * (Q - 1))) * (P - 1) * Q - ((2 * P - 1) / (P ^ 2 * (Q - 1))) * P * (P - 1) * Q =
        -(2 * P * Q - 3 * Q + 1) / (Q - 1) := by
      field_simp [ne_of_gt hP0, ne_of_gt hQ1]; ring
    rw [hrew]
    have hnum : 0 < 2 * P * Q - 3 * Q + 1 := by nlinarith
    have hpos : 0 < (2 * P * Q - 3 * Q + 1) / (Q - 1) := div_pos hnum hQ1
    rw [neg_div]; linarith

/-- Check #11(ii) (`thm:order3`(4)): 7-var `opt_2a > (2P - 1) * R` on `ConeO3`. -/
theorem check11_part2a_opt (P Q R : ℚ) (h : ConeO3 P Q R) :
    (2 * P - 1) * R < 1 - ((-P*(P - 1)*(Q - 1)/(P*Q - 1)) + (-Q*(P - 1)*(Q - 1)/(P*Q - 1)) + (-(P - 1)*(Q - 1)/(P*Q - 1)) + (-(P - 1)*(Q - 1)*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/((P*Q - 1)*(P*Q - P - Q))) + ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*Q*(P*Q - 1))) + ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(Q*(P*Q - 1)*(P*Q - P - Q))) + ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*(P*Q - 1)*(P*Q - P - Q)))) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * (a + b + 3) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  rw [← sub_pos]; apply pos_of_mul_pos_right _ (le_of_lt hD)
  have hd0 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  have hd1 : (P*Q - P - Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring))
  have hd2 : (P : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 3) by positivity) (by ring))
  have hd3 : (Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) by positivity) (by ring))
  have hc0 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-P*(P - 1)*(Q - 1)/(P*Q - 1)) = P^2*Q*(P - 1)*(Q - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc1 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-Q*(P - 1)*(Q - 1)/(P*Q - 1)) = P*Q^2*(P - 1)*(Q - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc2 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-(P - 1)*(Q - 1)/(P*Q - 1)) = P*Q*(P - 1)*(Q - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc3 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-(P - 1)*(Q - 1)*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/((P*Q - 1)*(P*Q - P - Q))) = -P*Q*(P - 1)*(Q - 1)*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd0, hd1]; try ring
  have hc4 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*Q*(P*Q - 1))) = -(R - 1)*(-P*Q + P + Q)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd2, hd3, hd0]; try ring
  have hc5 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(Q*(P*Q - 1)*(P*Q - P - Q))) = P*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd3, hd0, hd1]; try ring
  have hc6 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*(P*Q - 1)*(P*Q - P - Q))) = Q*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd2, hd0, hd1]; try ring
  have halg : ∀ (D c0 c1 c2 c3 c4 c5 c6 t : ℚ), D * (1 - (c0 + c1 + c2 + c3 + c4 + c5 + c6) - t) = D - (D * c0 + D * c1 + D * c2 + D * c3 + D * c4 + D * c5 + D * c6) - D * t := by intros; ring
  rw [halg]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) * ((c + 1) * a + (c + 1) * b + (c + 7) * c + 8) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #11(ii) (`thm:order3`(4)): multiplier `y4 > 0` on `ConeO3`. -/
theorem check11_part2a_y4_pos (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < (R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*Q*(P*Q - 1)) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hden : (0 : ℚ) < P*Q*(P*Q - 1) := by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * (a + b + 3) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) < (R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * ((((2) * a + (6) * b + (3) * c + 22) * a + ((6) * b + (6) * c + 44) * b + (c + 20) * c + 78) * a + (((2) * b + (3) * c + 22) * b + (c + 20) * c + 78) * b + ((2) * c + 29) * c + 86) by positivity) (by ring)
  exact lt_of_lt_of_eq (div_pos hnum hden) (by field_simp [ne_of_gt hden]; try ring)

/-- Check #11(ii) (`thm:order3`(4)): multiplier `y5 > 0` on `ConeO3`. -/
theorem check11_part2a_y5_pos (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < (R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(Q*(P*Q - 1)*(P*Q - P - Q)) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hden : (0 : ℚ) < Q*(P*Q - 1)*(P*Q - P - Q) := by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) < (R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * ((((2) * a + (6) * b + (3) * c + 22) * a + ((6) * b + (6) * c + 44) * b + (c + 20) * c + 78) * a + (((2) * b + (3) * c + 22) * b + (c + 20) * c + 78) * b + ((2) * c + 29) * c + 86) by positivity) (by ring)
  exact lt_of_lt_of_eq (div_pos hnum hden) (by field_simp [ne_of_gt hden]; try ring)

/-- Check #11(ii) (`thm:order3`(4)): multiplier `y6 > 0` on `ConeO3`. -/
theorem check11_part2a_y6_pos (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < (R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*(P*Q - 1)*(P*Q - P - Q)) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hden : (0 : ℚ) < P*(P*Q - 1)*(P*Q - P - Q) := by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 3) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) < (R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * ((((2) * a + (6) * b + (3) * c + 22) * a + ((6) * b + (6) * c + 44) * b + (c + 20) * c + 78) * a + (((2) * b + (3) * c + 22) * b + (c + 20) * c + 78) * b + ((2) * c + 29) * c + 86) by positivity) (by ring)
  exact lt_of_lt_of_eq (div_pos hnum hden) (by field_simp [ne_of_gt hden]; try ring)

def slack_2a (P Q R : ℚ) (d : Orb18) : ℚ :=
  phi18 d P Q R - ((-P*(P - 1)*(Q - 1)/(P*Q - 1)) * M18 (0, 2, 1) d P Q R + (-Q*(P - 1)*(Q - 1)/(P*Q - 1)) * M18 (2, 0, 1) d P Q R + (-(P - 1)*(Q - 1)/(P*Q - 1)) * M18 (1, 1, 1) d P Q R + (-(P - 1)*(Q - 1)*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/((P*Q - 1)*(P*Q - P - Q))) * M18 (0, 0, 0) d P Q R + ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*Q*(P*Q - 1))) * M18 (1, 1, 0) d P Q R + ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(Q*(P*Q - 1)*(P*Q - P - Q))) * M18 (1, 2, 0) d P Q R + ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*(P*Q - 1)*(P*Q - P - Q))) * M18 (2, 1, 0) d P Q R)

theorem slack_2a_cleared (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) :
    (P*Q*(P*Q - 1)*(P*Q - P - Q)) * slack_2a P Q R d = (P*Q*(P*Q - 1)*(P*Q - P - Q)) * phi18 d P Q R - ((P^2*Q*(P - 1)*(Q - 1)*(-P*Q + P + Q)) * M18 (0, 2, 1) d P Q R + (P*Q^2*(P - 1)*(Q - 1)*(-P*Q + P + Q)) * M18 (2, 0, 1) d P Q R + (P*Q*(P - 1)*(Q - 1)*(-P*Q + P + Q)) * M18 (1, 1, 1) d P Q R + (-P*Q*(P - 1)*(Q - 1)*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)) * M18 (0, 0, 0) d P Q R + (-(R - 1)*(-P*Q + P + Q)*(P^2*Q - P^2 + P*Q^2 - Q^2)) * M18 (1, 1, 0) d P Q R + (P*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)) * M18 (1, 2, 0) d P Q R + (Q*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)) * M18 (2, 1, 0) d P Q R) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  have hd1 : (P*Q - P - Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring))
  have hd2 : (P : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 3) by positivity) (by ring))
  have hd3 : (Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) by positivity) (by ring))
  have hc0 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-P*(P - 1)*(Q - 1)/(P*Q - 1)) = P^2*Q*(P - 1)*(Q - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc1 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-Q*(P - 1)*(Q - 1)/(P*Q - 1)) = P*Q^2*(P - 1)*(Q - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc2 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-(P - 1)*(Q - 1)/(P*Q - 1)) = P*Q*(P - 1)*(Q - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc3 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * (-(P - 1)*(Q - 1)*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/((P*Q - 1)*(P*Q - P - Q))) = -P*Q*(P - 1)*(Q - 1)*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd0, hd1]; try ring
  have hc4 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*Q*(P*Q - 1))) = -(R - 1)*(-P*Q + P + Q)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd2, hd3, hd0]; try ring
  have hc5 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(Q*(P*Q - 1)*(P*Q - P - Q))) = P*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd3, hd0, hd1]; try ring
  have hc6 : (P*Q*(P*Q - 1)*(P*Q - P - Q)) * ((R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2)/(P*(P*Q - 1)*(P*Q - P - Q))) = Q*(R - 1)*(P^2*Q - P^2 + P*Q^2 - Q^2) := by field_simp [hd2, hd0, hd1]; try ring
  unfold slack_2a
  have halg : ∀ (D ph c0 c1 c2 c3 c4 c5 c6 m0 m1 m2 m3 m4 m5 m6 : ℚ), D * (ph - (c0 * m0 + c1 * m1 + c2 * m2 + c3 * m3 + c4 * m4 + c5 * m5 + c6 * m6)) = D * ph - ((D * c0) * m0 + (D * c1) * m1 + (D * c2) * m2 + (D * c3) * m3 + (D * c4) * m4 + (D * c5) * m5 + (D * c6) * m6) := by intros; ring
  rw [halg]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]

theorem slack_2a_D_pos (P Q R : ℚ) (h : ConeO3 P Q R) : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * (a + b + 3) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)

theorem c11a_orb_001 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (0, 0, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (0, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_011 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (0, 1, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (0, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + 2) * (a + b + c + 5) ^ 2 * (a + b + 3) ^ 2 * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (4) * c + 17) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (0, 2, 0) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (0, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 4) ^ 2 * (a + b + c + 5) ^ 2 * (a + b + 3) ^ 3 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (0, 2, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (0, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) ^ 2 * (a + b + c + 5) ^ 2 * (a + b + 3) ^ 3 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_101 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (1, 0, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (1, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + 2) * (a + b + c + 5) ^ 2 * (a + b + 3) ^ 2 * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (2) * c + 13) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_110 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (1, 1, 0) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (1, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)


end Fuglede.Zp2q2r.Order3
