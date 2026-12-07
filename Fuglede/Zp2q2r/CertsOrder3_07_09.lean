module

public import Fuglede.Zp2q2r.Basic


@[expose] public section

/-! # Order 3 Checks #07 and #09 (`F2`) -/

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order3

def slack_07_O3 (P Q R : ℚ) (d : Orb18) : ℚ :=
  phi18 d P Q R - ((1 - Q) * M18 (2, 1, 1) d P Q R + (Q*(1 - R)) * M18 (1, 0, 0) d P Q R)

private theorem slack_07_O3_cleared (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) :
    (1) * slack_07_O3 P Q R d = (1) * phi18 d P Q R - ((1 - Q) * M18 (2, 1, 1) d P Q R + (Q*(1 - R)) * M18 (1, 0, 0) d P Q R) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hc0 : (1) * (1 - Q) = 1 - Q := by ring
  have hc1 : (1) * (Q*(1 - R)) = Q*(1 - R) := by ring
  unfold slack_07_O3
  have halg : ∀ (D ph c0 c1 m0 m1 : ℚ), D * (ph - (c0 * m0 + c1 * m1)) = D * ph - ((D * c0) * m0 + (D * c1) * m1) := by intros; ring
  rw [halg]
  rw [hc0, hc1]

private theorem slack_07_O3_D_pos (P Q R : ℚ) (h : ConeO3 P Q R) : (0 : ℚ) < 1 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (1 : ℚ) by positivity) (by ring)

private theorem c07_orb_001 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (0, 0, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (0, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_011 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (0, 1, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (0, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (0, 2, 0) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (0, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (0, 2, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (0, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_101 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (1, 0, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (1, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_110 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (1, 1, 0) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (1, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (b + c + 3) * (a + b + c + 5) * (a + b + 2) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_111 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (1, 1, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (1, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + 2) * (a + b + c + 5) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_120 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (1, 2, 0) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (1, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_121 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (1, 2, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (1, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_200 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (2, 0, 0) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (2, 0, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (b + 1) * (a + b + c + 5) * (a + b + 3) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_201 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (2, 0, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (2, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 3) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_210 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (2, 1, 0) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (2, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 3) * ((a + (2) * b + c + 7) * a + (b + c + 6) * b + (2) * c + 9) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_211 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (2, 1, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (2, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 3) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_220 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (2, 2, 0) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (2, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c07_orb_221 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_07_O3 P Q R (2, 2, 1) := by
  have hD : (0 : ℚ) < 1 := slack_07_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_07_O3_cleared P Q R h (2, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #07 (`thm:order3`(2--3)): 2-freq dual slacks `≥ 0` (Order 3). -/
theorem check07_PQ2_BQ0_slacks_O3 (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d ≠ orbZeroFreq) (hd1 : d ≠ (1, 0, 0)) (hd2 : d ≠ (0, 1, 0)) :
    0 ≤ slack_07_O3 P Q R d := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c07_orb_001 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c07_orb_011 P Q R h
  · exact c07_orb_020 P Q R h
  · exact c07_orb_021 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c07_orb_101 P Q R h
  · exact c07_orb_110 P Q R h
  · exact c07_orb_111 P Q R h
  · exact c07_orb_120 P Q R h
  · exact c07_orb_121 P Q R h
  · exact c07_orb_200 P Q R h
  · exact c07_orb_201 P Q R h
  · exact c07_orb_210 P Q R h
  · exact c07_orb_211 P Q R h
  · exact c07_orb_220 P Q R h
  · exact c07_orb_221 P Q R h

/-- Check #09 (`thm:order3`(1)): Family F2 `opt > QR / 2` on `ConeO3`. -/
theorem check09_F2_opt_O3 (P Q R : ℚ) (h : ConeO3 P Q R) :
    Q * R / 2 < 1 - ((-Q * R * (P - 1) * (Q - 1) * (R - 1) / H_poly P Q R)
      + (-R * (Q - 1) * (P * Q - P - Q) / H_poly P Q R)
      + (-Q * (R - 1) * (P * R - P - R) / H_poly P Q R)) := by
  have hH : 0 < H_poly P Q R := H_poly_pos_O3 h
  have h2H : 0 < 2 * H_poly P Q R := by linarith
  rw [← sub_pos]
  apply pos_of_mul_pos_left _ (le_of_lt h2H)
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hne : H_poly P Q R ≠ 0 := ne_of_gt hH
  have hrew : (1 - (-Q * R * (P - 1) * (Q - 1) * (R - 1) / H_poly P Q R +
      -R * (Q - 1) * (P * Q - P - Q) / H_poly P Q R +
      -Q * (R - 1) * (P * R - P - R) / H_poly P Q R) - Q * R / 2) * (2 * H_poly P Q R) =
      2 * H_poly P Q R + 2 * Q * R * (P - 1) * (Q - 1) * (R - 1) +
      2 * R * (Q - 1) * (P * Q - P - Q) + 2 * Q * (R - 1) * (P * R - P - R) - Q * R * H_poly P Q R := by
    field_simp [hne]; ring
  rw [hrew]
  exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + c + 5) * (a + 2) * ((a + (2) * b + 4) * a + (b + c + 6) * b + c + 5) by positivity) (by simp only [H_poly, hPeq, hQeq, hReq]; ring)

def slack_F2_O3 (P Q R : ℚ) (d : Orb18) : ℚ :=
  phi18 d P Q R - ((-Q*R*(P - 1)*(Q - 1)*(R - 1)/(2*P*Q*R - P*Q - P*R - Q*R)) * M18 (0, 0, 0) d P Q R + (-R*(Q - 1)*(P*Q - P - Q)/(2*P*Q*R - P*Q - P*R - Q*R)) * M18 (2, 0, 1) d P Q R + (-Q*(R - 1)*(P*R - P - R)/(2*P*Q*R - P*Q - P*R - Q*R)) * M18 (2, 2, 0) d P Q R)

private theorem slack_F2_O3_cleared (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) :
    (2*P*Q*R - P*Q - P*R - Q*R) * slack_F2_O3 P Q R d = (2*P*Q*R - P*Q - P*R - Q*R) * phi18 d P Q R - ((-Q*R*(P - 1)*(Q - 1)*(R - 1)) * M18 (0, 0, 0) d P Q R + (R*(Q - 1)*(-P*Q + P + Q)) * M18 (2, 0, 1) d P Q R + (Q*(R - 1)*(-P*R + P + R)) * M18 (2, 2, 0) d P Q R) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (2*P*Q*R - P*Q - P*R - Q*R : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((((2) * a + (4) * b + (2) * c + 17) * a + ((2) * b + (2) * c + 20) * b + (8) * c + 42) * a + ((3) * b + (3) * c + 20) * b + (7) * c + 29) by positivity) (by ring))
  have hc0 : (2*P*Q*R - P*Q - P*R - Q*R) * (-Q*R*(P - 1)*(Q - 1)*(R - 1)/(2*P*Q*R - P*Q - P*R - Q*R)) = -Q*R*(P - 1)*(Q - 1)*(R - 1) := by field_simp [hd0]; try ring
  have hc1 : (2*P*Q*R - P*Q - P*R - Q*R) * (-R*(Q - 1)*(P*Q - P - Q)/(2*P*Q*R - P*Q - P*R - Q*R)) = R*(Q - 1)*(-P*Q + P + Q) := by field_simp [hd0]; try ring
  have hc2 : (2*P*Q*R - P*Q - P*R - Q*R) * (-Q*(R - 1)*(P*R - P - R)/(2*P*Q*R - P*Q - P*R - Q*R)) = Q*(R - 1)*(-P*R + P + R) := by field_simp [hd0]; try ring
  unfold slack_F2_O3
  have halg : ∀ (D ph c0 c1 c2 m0 m1 m2 : ℚ), D * (ph - (c0 * m0 + c1 * m1 + c2 * m2)) = D * ph - ((D * c0) * m0 + (D * c1) * m1 + (D * c2) * m2) := by intros; ring
  rw [halg]
  rw [hc0, hc1, hc2]

private theorem slack_F2_O3_D_pos (P Q R : ℚ) (h : ConeO3 P Q R) : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < ((((2) * a + (4) * b + (2) * c + 17) * a + ((2) * b + (2) * c + 20) * b + (8) * c + 42) * a + ((3) * b + (3) * c + 20) * b + (7) * c + 29) by positivity) (by ring)

private theorem c09_orb_001 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (0, 0, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (0, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_010 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (0, 1, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (0, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_011 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (0, 1, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (0, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 3) * (a + 2) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (0, 2, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (0, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 4) * (a + b + c + 5) * (a + 2) * (((a + (2) * b + c + 9) * a + (b + c + 11) * b + (4) * c + 23) * a + ((2) * b + (2) * c + 13) * b + (4) * c + 17) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (0, 2, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (0, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 3) * (a + 2) * (a + b + c + 4) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_100 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (1, 0, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (1, 0, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 2) * (a + 2) * ((a + (2) * b + 4) * a + (b + c + 6) * b + c + 5) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_101 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (1, 0, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (1, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_110 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (1, 1, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (1, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_111 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (1, 1, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (1, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_120 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (1, 2, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (1, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + 2) * (((a + (2) * b + c + 9) * a + (b + c + 11) * b + (4) * c + 23) * a + ((2) * b + (2) * c + 13) * b + (4) * c + 17) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_121 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (1, 2, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (1, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) * (a + b + c + 4) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_200 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (2, 0, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (2, 0, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) * (((2) * a + (3) * b + c + 9) * a + (b + c + 7) * b + (2) * c + 9) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_201 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (2, 0, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (2, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 3) * (a + 2) * (a + b + 2) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_210 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (2, 1, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (2, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 3) * (a + 2) * (a + b + 2) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_211 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (2, 1, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (2, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_220 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (2, 2, 0) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (2, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) * (((a + (2) * b + c + 9) * a + (b + c + 11) * b + (4) * c + 23) * a + ((2) * b + (2) * c + 13) * b + (4) * c + 17) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

private theorem c09_orb_221 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_F2_O3 P Q R (2, 2, 1) := by
  have hD : (0 : ℚ) < 2*P*Q*R - P*Q - P*R - Q*R := slack_F2_O3_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_F2_O3_cleared P Q R h (2, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + c + 5) * (a + b + 2) * (a + 2) * (a + b + c + 4) ^ 2 * (a + b + 3) ^ 2 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #09 (`thm:order3`(1)): Family F2 all 17 non-zero dual slacks `≥ 0` on `ConeO3`. -/
theorem check09_F2_slacks_O3 (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d ≠ orbZeroFreq) :
    0 ≤ slack_F2_O3 P Q R d := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c09_orb_001 P Q R h
  · exact c09_orb_010 P Q R h
  · exact c09_orb_011 P Q R h
  · exact c09_orb_020 P Q R h
  · exact c09_orb_021 P Q R h
  · exact c09_orb_100 P Q R h
  · exact c09_orb_101 P Q R h
  · exact c09_orb_110 P Q R h
  · exact c09_orb_111 P Q R h
  · exact c09_orb_120 P Q R h
  · exact c09_orb_121 P Q R h
  · exact c09_orb_200 P Q R h
  · exact c09_orb_201 P Q R h
  · exact c09_orb_210 P Q R h
  · exact c09_orb_211 P Q R h
  · exact c09_orb_220 P Q R h
  · exact c09_orb_221 P Q R h

end Fuglede.Zp2q2r.Order3
