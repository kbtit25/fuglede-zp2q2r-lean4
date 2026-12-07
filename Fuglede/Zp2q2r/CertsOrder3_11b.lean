module

public import Fuglede.Zp2q2r.Basic


@[expose] public section

/-! # Order 3 Check #11(iii) (`sol_2b`) -/

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order3

/-- Check #11(iii) (`thm:order3`(4)): exact equality `opt_2b = P^2 * R` and all 3 `y_k > 0` on `ConeO3`. -/
theorem check11_part2b_opt_eq (P Q R : ℚ) (h : ConeO3 P Q R) :
    0 < P * (R - 1) / Q ∧
    0 < P ^ 2 * (R - 1) / (Q * (P * Q - P - Q)) ∧
    0 < P * (R - 1) / (P * Q - P - Q) ∧
    1 - (-(P ^ 2 - Q) / Q + (-P ^ 2 * (P - 1) * (Q - 1) * (R - 1) / (P * Q - P - Q)) + (1 - P) +
      (-(P ^ 2 * Q - P ^ 2 - P * Q + Q) / Q) + (P * (R - 1) / Q) +
      (P ^ 2 * (R - 1) / (Q * (P * Q - P - Q))) + (P * (R - 1) / (P * Q - P - Q))) = P ^ 2 * R := by
  rcases h with ⟨hR, hP, hQ⟩
  have hQ0 : 0 < Q := by linarith
  have hD : 0 < P * Q - P - Q := by nlinarith
  refine ⟨div_pos (by nlinarith) hQ0, div_pos (by nlinarith) (mul_pos hQ0 hD), div_pos (by nlinarith) hD, ?_⟩
  field_simp [ne_of_gt hQ0, ne_of_gt hD]; ring

def slack_2b (P Q R : ℚ) (d : Orb18) : ℚ :=
  phi18 d P Q R - (((-P^2 + Q)/Q) * M18 (0, 2, 1) d P Q R + (-P^2*(P - 1)*(Q - 1)*(R - 1)/(P*Q - P - Q)) * M18 (0, 0, 0) d P Q R + (1 - P) * M18 (1, 1, 1) d P Q R + ((-P^2*Q + P^2 + P*Q - Q)/Q) * M18 (0, 1, 1) d P Q R + (P*(R - 1)/Q) * M18 (1, 1, 0) d P Q R + (P^2*(R - 1)/(Q*(P*Q - P - Q))) * M18 (1, 2, 0) d P Q R + (P*(R - 1)/(P*Q - P - Q)) * M18 (2, 1, 0) d P Q R)

private theorem slack_2b_cleared (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) :
    (Q*(P*Q - P - Q)) * slack_2b P Q R d = (Q*(P*Q - P - Q)) * phi18 d P Q R - (((P^2 - Q)*(-P*Q + P + Q)) * M18 (0, 2, 1) d P Q R + (-P^2*Q*(P - 1)*(Q - 1)*(R - 1)) * M18 (0, 0, 0) d P Q R + (Q*(P - 1)*(-P*Q + P + Q)) * M18 (1, 1, 1) d P Q R + ((-P*Q + P + Q)*(P^2*Q - P^2 - P*Q + Q)) * M18 (0, 1, 1) d P Q R + (-P*(R - 1)*(-P*Q + P + Q)) * M18 (1, 1, 0) d P Q R + (P^2*(R - 1)) * M18 (1, 2, 0) d P Q R + (P*Q*(R - 1)) * M18 (2, 1, 0) d P Q R) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) by positivity) (by ring))
  have hd1 : (P*Q - P - Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring))
  have hc0 : (Q*(P*Q - P - Q)) * ((-P^2 + Q)/Q) = (P^2 - Q)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc1 : (Q*(P*Q - P - Q)) * (-P^2*(P - 1)*(Q - 1)*(R - 1)/(P*Q - P - Q)) = -P^2*Q*(P - 1)*(Q - 1)*(R - 1) := by field_simp [hd1]; try ring
  have hc2 : (Q*(P*Q - P - Q)) * (1 - P) = Q*(P - 1)*(-P*Q + P + Q) := by ring
  have hc3 : (Q*(P*Q - P - Q)) * ((-P^2*Q + P^2 + P*Q - Q)/Q) = (-P*Q + P + Q)*(P^2*Q - P^2 - P*Q + Q) := by field_simp [hd0]; try ring
  have hc4 : (Q*(P*Q - P - Q)) * (P*(R - 1)/Q) = -P*(R - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc5 : (Q*(P*Q - P - Q)) * (P^2*(R - 1)/(Q*(P*Q - P - Q))) = P^2*(R - 1) := by field_simp [hd0, hd1]; try ring
  have hc6 : (Q*(P*Q - P - Q)) * (P*(R - 1)/(P*Q - P - Q)) = P*Q*(R - 1) := by field_simp [hd1]; try ring
  unfold slack_2b
  have halg : ∀ (D ph c0 c1 c2 c3 c4 c5 c6 m0 m1 m2 m3 m4 m5 m6 : ℚ), D * (ph - (c0 * m0 + c1 * m1 + c2 * m2 + c3 * m3 + c4 * m4 + c5 * m5 + c6 * m6)) = D * ph - ((D * c0) * m0 + (D * c1) * m1 + (D * c2) * m2 + (D * c3) * m3 + (D * c4) * m4 + (D * c5) * m5 + (D * c6) * m6) := by intros; ring
  rw [halg]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]

private theorem slack_2b_D_pos (P Q R : ℚ) (h : ConeO3 P Q R) : (0 : ℚ) < Q*(P*Q - P - Q) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring)

private theorem c11b_orb_001 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (0, 0, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (0, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_011 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (0, 1, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (0, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + 2) * (a + b + c + 5) ^ 2 * (a + b + 3) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (0, 2, 0) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (0, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (0, 2, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (0, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_101 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (1, 0, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (1, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + 2) * (a + b + c + 5) ^ 2 * (a + b + 3) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_110 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (1, 1, 0) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (1, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_111 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (1, 1, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (1, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_120 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (1, 2, 0) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (1, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (c + 2) * (a + b + 3) * (a + b + c + 5) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_121 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (1, 2, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (1, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (c + 2) * (a + 1) * (a + b + 3) * (a + b + c + 5) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_200 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (2, 0, 0) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (2, 0, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_201 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (2, 0, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (2, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_210 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (2, 1, 0) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (2, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c11b_orb_211 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2b P Q R (2, 1, 1) := by
  have hD : (0 : ℚ) < Q*(P*Q - P - Q) := slack_2b_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2b_cleared P Q R h (2, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #11(iii) (`thm:order3`(4)): all 13 allowed slacks of `sol_2b` are `≥ 0` on `ConeO3`. -/
theorem check11_part2b_slacks (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d ≠ orbZeroFreq) (h1 : d ≠ (1, 0, 0)) (h2 : d ≠ (0, 1, 0)) (h3 : d ≠ (2, 2, 0)) (h4 : d ≠ (2, 2, 1)) :
    0 ≤ slack_2b P Q R d := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c11b_orb_001 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c11b_orb_011 P Q R h
  · exact c11b_orb_020 P Q R h
  · exact c11b_orb_021 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c11b_orb_101 P Q R h
  · exact c11b_orb_110 P Q R h
  · exact c11b_orb_111 P Q R h
  · exact c11b_orb_120 P Q R h
  · exact c11b_orb_121 P Q R h
  · exact c11b_orb_200 P Q R h
  · exact c11b_orb_201 P Q R h
  · exact c11b_orb_210 P Q R h
  · exact c11b_orb_211 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)

end Fuglede.Zp2q2r.Order3
