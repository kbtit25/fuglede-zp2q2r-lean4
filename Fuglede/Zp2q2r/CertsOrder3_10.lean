module

public import Fuglede.Zp2q2r.Basic


@[expose] public section

/-! # Order 3 Check #10 (4-term dual) -/

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order3

/-- Check #10 (`thm:order3`(2--3)): exact equality `opt = QR` and `yQR > 0` on `ConeO3`. -/
theorem check10_4term_opt_eq_QR (P Q R : ℚ) (h : ConeO3 P Q R) :
    0 < Q * (R - 1) / (P * (P * Q - P - Q)) ∧
    1 - (-(Q - 1) + (-Q * (R - 1) * (P * Q - P - Q + 1) / (P * Q - P - Q)) +
      (Q * (R - 1) / (P * (P * Q - P - Q))) + (P - 1) * (Q * (R - 1) / (P * (P * Q - P - Q)))) = Q * R := by
  rcases h with ⟨hR, hP, hQ⟩
  have hD : 0 < P * Q - P - Q := by nlinarith
  have hP0 : 0 < P := by linarith
  constructor
  · exact div_pos (by nlinarith) (mul_pos hP0 hD)
  · field_simp [ne_of_gt hD, ne_of_gt hP0]; ring

def slack_10_O3 (P Q R : ℚ) (d : Orb18) : ℚ :=
  phi18 d P Q R - ((1 - Q) * M18 (2, 0, 1) d P Q R + (-Q*(R - 1)*(P*Q - P - Q + 1)/(P*Q - P - Q)) * M18 (0, 0, 0) d P Q R + (Q*(R - 1)/(P*(P*Q - P - Q))) * M18 (2, 1, 0) d P Q R + (Q*(P - 1)*(R - 1)/(P*(P*Q - P - Q))) * M18 (1, 1, 0) d P Q R)

private theorem slack_10_O3_cleared (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) :
    (P*(P*Q - P - Q)) * slack_10_O3 P Q R d = (P*(P*Q - P - Q)) * phi18 d P Q R - ((P*(Q - 1)*(-P*Q + P + Q)) * M18 (2, 0, 1) d P Q R + (-P*Q*(R - 1)*(P*Q - P - Q + 1)) * M18 (0, 0, 0) d P Q R + (Q*(R - 1)) * M18 (2, 1, 0) d P Q R + (Q*(P - 1)*(R - 1)) * M18 (1, 1, 0) d P Q R) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (P*Q - P - Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring))
  have hd1 : (P : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 3) by positivity) (by ring))
  have hc0 : (P*(P*Q - P - Q)) * (1 - Q) = P*(Q - 1)*(-P*Q + P + Q) := by ring
  have hc1 : (P*(P*Q - P - Q)) * (-Q*(R - 1)*(P*Q - P - Q + 1)/(P*Q - P - Q)) = -P*Q*(R - 1)*(P*Q - P - Q + 1) := by field_simp [hd0]; try ring
  have hc2 : (P*(P*Q - P - Q)) * (Q*(R - 1)/(P*(P*Q - P - Q))) = Q*(R - 1) := by field_simp [hd1, hd0]; try ring
  have hc3 : (P*(P*Q - P - Q)) * (Q*(P - 1)*(R - 1)/(P*(P*Q - P - Q))) = Q*(P - 1)*(R - 1) := by field_simp [hd1, hd0]; try ring
  unfold slack_10_O3
  have halg : ∀ (D ph c0 c1 c2 c3 m0 m1 m2 m3 : ℚ), D * (ph - (c0 * m0 + c1 * m1 + c2 * m2 + c3 * m3)) = D * ph - ((D * c0) * m0 + (D * c1) * m1 + (D * c2) * m2 + (D * c3) * m3) := by intros; ring
  rw [halg]
  rw [hc0, hc1, hc2, hc3]

private theorem slack_10_O3_D_pos (P Q R : ℚ) (h : ConeO3 P Q R) : (0 : ℚ) < P*(P*Q - P - Q) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 3) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring)

private theorem c10_orb_001 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (0, 0, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (0, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_011 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (0, 1, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (0, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 3) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (0, 2, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (0, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 3) * (((a + (3) * b + (2) * c + 11) * a + ((3) * b + (4) * c + 21) * b + (c + 13) * c + 37) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 32) * b + ((2) * c + 16) * c + 33) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (0, 2, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (0, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 3) * (((a + (3) * b + (2) * c + 10) * a + ((3) * b + (4) * c + 20) * b + (c + 12) * c + 30) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 30) * b + ((2) * c + 14) * c + 23) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_100 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (1, 0, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (1, 0, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 2) * (a + b + 3) * ((b) * a + (b + c + 5) * b + c + 2) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_101 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (1, 0, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (1, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_110 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (1, 1, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (1, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_111 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (1, 1, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (1, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_120 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (1, 2, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (1, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (((a + (3) * b + (2) * c + 11) * a + ((3) * b + (4) * c + 21) * b + (c + 13) * c + 37) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 32) * b + ((2) * c + 16) * c + 33) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_121 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (1, 2, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (1, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (((a + (3) * b + (2) * c + 10) * a + ((3) * b + (4) * c + 20) * b + (c + 12) * c + 30) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 30) * b + ((2) * c + 14) * c + 23) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_200 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (2, 0, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (2, 0, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 2) * (a + b + 3) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_201 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (2, 0, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (2, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_210 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (2, 1, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (2, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_211 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (2, 1, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (2, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_220 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (2, 2, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (2, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10_orb_221 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_10_O3 P Q R (2, 2, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_10_O3_cleared P Q R h (2, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #10 (`thm:order3`(2--3)): all 16 non-`Q` slacks `≥ 0` on `ConeO3`. -/
theorem check10_4term_slacks_O3 (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d ≠ orbZeroFreq) (hdQ : d ≠ (0, 1, 0)) :
    0 ≤ slack_10_O3 P Q R d := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c10_orb_001 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c10_orb_011 P Q R h
  · exact c10_orb_020 P Q R h
  · exact c10_orb_021 P Q R h
  · exact c10_orb_100 P Q R h
  · exact c10_orb_101 P Q R h
  · exact c10_orb_110 P Q R h
  · exact c10_orb_111 P Q R h
  · exact c10_orb_120 P Q R h
  · exact c10_orb_121 P Q R h
  · exact c10_orb_200 P Q R h
  · exact c10_orb_201 P Q R h
  · exact c10_orb_210 P Q R h
  · exact c10_orb_211 P Q R h
  · exact c10_orb_220 P Q R h
  · exact c10_orb_221 P Q R h

def slack_10_strict_O3 (P Q R : ℚ) (d : Orb18) : ℚ :=
  phi18 d P Q R - ((1 - Q) * M18 (2, 0, 1) d P Q R + (-Q*(R - 1)*(P*Q - P - Q + 1)/(P*Q - P - Q)) * M18 (0, 0, 0) d P Q R + (Q*(R - 1)/(P*(P*Q - P - Q))) * M18 (2, 1, 0) d P Q R + (Q*(P - 1)*(R - 1)/(P*(P*Q - P - Q))) * M18 (1, 1, 0) d P Q R)

private theorem slack_10_strict_O3_cleared (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) :
    (P*(P*Q - P - Q)) * slack_10_strict_O3 P Q R d = (P*(P*Q - P - Q)) * phi18 d P Q R - ((P*(Q - 1)*(-P*Q + P + Q)) * M18 (2, 0, 1) d P Q R + (-P*Q*(R - 1)*(P*Q - P - Q + 1)) * M18 (0, 0, 0) d P Q R + (Q*(R - 1)) * M18 (2, 1, 0) d P Q R + (Q*(P - 1)*(R - 1)) * M18 (1, 1, 0) d P Q R) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (P*Q - P - Q : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring))
  have hd1 : (P : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 3) by positivity) (by ring))
  have hc0 : (P*(P*Q - P - Q)) * (1 - Q) = P*(Q - 1)*(-P*Q + P + Q) := by ring
  have hc1 : (P*(P*Q - P - Q)) * (-Q*(R - 1)*(P*Q - P - Q + 1)/(P*Q - P - Q)) = -P*Q*(R - 1)*(P*Q - P - Q + 1) := by field_simp [hd0]; try ring
  have hc2 : (P*(P*Q - P - Q)) * (Q*(R - 1)/(P*(P*Q - P - Q))) = Q*(R - 1) := by field_simp [hd1, hd0]; try ring
  have hc3 : (P*(P*Q - P - Q)) * (Q*(P - 1)*(R - 1)/(P*(P*Q - P - Q))) = Q*(P - 1)*(R - 1) := by field_simp [hd1, hd0]; try ring
  unfold slack_10_strict_O3
  have halg : ∀ (D ph c0 c1 c2 c3 m0 m1 m2 m3 : ℚ), D * (ph - (c0 * m0 + c1 * m1 + c2 * m2 + c3 * m3)) = D * ph - ((D * c0) * m0 + (D * c1) * m1 + (D * c2) * m2 + (D * c3) * m3) := by intros; ring
  rw [halg]
  rw [hc0, hc1, hc2, hc3]

private theorem slack_10_strict_O3_D_pos (P Q R : ℚ) (h : ConeO3 P Q R) : (0 : ℚ) < P*(P*Q - P - Q) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 3) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by ring)

private theorem c10s_orb_121 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < slack_10_strict_O3 P Q R (1, 2, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_strict_O3_D_pos P Q R h
  apply pos_of_mul_pos_right _ (le_of_lt hD)
  rw [slack_10_strict_O3_cleared P Q R h (1, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (((a + (3) * b + (2) * c + 10) * a + ((3) * b + (4) * c + 20) * b + (c + 12) * c + 30) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 30) * b + ((2) * c + 14) * c + 23) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10s_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < slack_10_strict_O3 P Q R (0, 2, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_strict_O3_D_pos P Q R h
  apply pos_of_mul_pos_right _ (le_of_lt hD)
  rw [slack_10_strict_O3_cleared P Q R h (0, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * (a + b + c + 5) * (a + b + 3) * (((a + (3) * b + (2) * c + 10) * a + ((3) * b + (4) * c + 20) * b + (c + 12) * c + 30) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 30) * b + ((2) * c + 14) * c + 23) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10s_orb_120 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < slack_10_strict_O3 P Q R (1, 2, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_strict_O3_D_pos P Q R h
  apply pos_of_mul_pos_right _ (le_of_lt hD)
  rw [slack_10_strict_O3_cleared P Q R h (1, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (((a + (3) * b + (2) * c + 11) * a + ((3) * b + (4) * c + 21) * b + (c + 13) * c + 37) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 32) * b + ((2) * c + 16) * c + 33) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10s_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < slack_10_strict_O3 P Q R (0, 2, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_strict_O3_D_pos P Q R h
  apply pos_of_mul_pos_right _ (le_of_lt hD)
  rw [slack_10_strict_O3_cleared P Q R h (0, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * (a + b + 3) * (((a + (3) * b + (2) * c + 11) * a + ((3) * b + (4) * c + 21) * b + (c + 13) * c + 37) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 32) * b + ((2) * c + 16) * c + 33) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10s_orb_221 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < slack_10_strict_O3 P Q R (2, 2, 1) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_strict_O3_D_pos P Q R h
  apply pos_of_mul_pos_right _ (le_of_lt hD)
  rw [slack_10_strict_O3_cleared P Q R h (2, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c10s_orb_220 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 < slack_10_strict_O3 P Q R (2, 2, 0) := by
  have hD : (0 : ℚ) < P*(P*Q - P - Q) := slack_10_strict_O3_D_pos P Q R h
  apply pos_of_mul_pos_right _ (le_of_lt hD)
  rw [slack_10_strict_O3_cleared P Q R h (2, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) ^ 2 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #10 (`thm:order3`(2--3)): strict positivity of all 6 `Q^2`-orbit slacks on `ConeO3`. -/
theorem check10_4term_strict_Q2_O3 (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d.2.1 = 2) :
    0 < slack_10_strict_O3 P Q R d := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c10s_orb_020 P Q R h
  · exact c10s_orb_021 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c10s_orb_120 P Q R h
  · exact c10s_orb_121 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c10s_orb_220 P Q R h
  · exact c10s_orb_221 P Q R h

end Fuglede.Zp2q2r.Order3
