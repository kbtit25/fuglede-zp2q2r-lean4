module

public import Fuglede.Zp2q2r.CertsOrder3_11a_1


@[expose] public section

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order3

theorem c11a_orb_111 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (1, 1, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (1, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_120 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (1, 2, 0) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (1, 2, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_121 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (1, 2, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (1, 2, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_200 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (2, 0, 0) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (2, 0, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + b + 2) ^ 2 * (a + b + 3) ^ 2 * (a + b + c + 5) ^ 3 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_201 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (2, 0, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (2, 0, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (show (0 : ℚ) ≤ (a + 1) * (a + b + 2) ^ 2 * (a + b + 3) ^ 2 * (a + b + c + 5) ^ 3 * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (2) * c + 7) by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_210 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (2, 1, 0) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (2, 1, 0)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

theorem c11a_orb_211 (P Q R : ℚ) (h : ConeO3 P Q R) : 0 ≤ slack_2a P Q R (2, 1, 1) := by
  have hD : (0 : ℚ) < P*Q*(P*Q - 1)*(P*Q - P - Q) := slack_2a_D_pos P Q R h
  apply nonneg_of_mul_nonneg_right _ hD
  rw [slack_2a_cleared P Q R h (2, 1, 1)]
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #11(ii) (`thm:order3`(4)): all 13 allowed slacks of `sol_2a` are `≥ 0` on `ConeO3`. -/
theorem check11_part2a_slacks (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d ≠ orbZeroFreq) (h1 : d ≠ (1, 0, 0)) (h2 : d ≠ (0, 1, 0)) (h3 : d ≠ (2, 2, 0)) (h4 : d ≠ (2, 2, 1)) :
    0 ≤ slack_2a P Q R d := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c11a_orb_001 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c11a_orb_011 P Q R h
  · exact c11a_orb_020 P Q R h
  · exact c11a_orb_021 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c11a_orb_101 P Q R h
  · exact c11a_orb_110 P Q R h
  · exact c11a_orb_111 P Q R h
  · exact c11a_orb_120 P Q R h
  · exact c11a_orb_121 P Q R h
  · exact c11a_orb_200 P Q R h
  · exact c11a_orb_201 P Q R h
  · exact c11a_orb_210 P Q R h
  · exact c11a_orb_211 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)

end Fuglede.Zp2q2r.Order3
