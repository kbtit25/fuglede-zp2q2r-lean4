module

public import Fuglede.Zp2q2r.Basic


@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order3

/-- Check #12 (`thm:order3`(5)): Step 5 Regime 1 (`Delta_12 ≥ 0`) physical identity `V_1(d)`. -/
def V1_s5_O3 (P Q R : ℚ) (d : Orb18) : ℚ :=
  M18 (1, 1, 0) d P Q R
    + (((P - 1) * (Q - 1) - (P + Q - 2) * (R - 1)) / ((R - 1) * (P * Q - 1))) * M18 (1, 1, 1) d P Q R
    - (R * (P - 1) ^ 2 / ((R - 1) * (P * Q - 1))) * M18 (0, 2, 1) d P Q R
    - (R * (Q - 1) ^ 2 / ((R - 1) * (P * Q - 1))) * M18 (2, 0, 1) d P Q R

/-- Check #12 (`thm:order3`(5)): Regime 1 `-V_1(0) > 0` on `ConeO3`. -/
theorem check12_s5_r1_v0_neg (P Q R : ℚ) (h : ConeO3 P Q R) :
    (0 : ℚ) < R*(P - 1)^2/((R - 1)*(P*Q - 1)) + R*(Q - 1)^2/((R - 1)*(P*Q - 1)) - 1 - ((P - 1)*(Q - 1) - (R - 1)*(P + Q - 2))/((R - 1)*(P*Q - 1)) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  have hden : (0 : ℚ) < (R - 1)*(P*Q - 1) := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) < (a + 2) * ((a + (2) * b + c + 6) * a + (b + c + 6) * b + (c + 6) * c + 12) := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r1_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : V1_s5_O3 P Q R (0, 2, 0) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  unfold V1_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < (R - 1)*(P*Q - 1) := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r1_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : V1_s5_O3 P Q R (0, 2, 1) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  unfold V1_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < P*Q - 1 := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + c + 5) * (a + 2) * (((a + (3) * b + c + 8) * a + ((3) * b + (2) * c + 16) * b + (4) * c + 18) * a + ((b + c + 8) * b + (4) * c + 18) * b + (3) * c + 10) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r1_orb_111 (P Q R : ℚ) (h : ConeO3 P Q R) : V1_s5_O3 P Q R (1, 1, 1) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  unfold V1_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring)

private theorem c12r1_orb_120 (P Q R : ℚ) (h : ConeO3 P Q R) : V1_s5_O3 P Q R (1, 2, 0) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  unfold V1_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring)

private theorem c12r1_orb_200 (P Q R : ℚ) (h : ConeO3 P Q R) : V1_s5_O3 P Q R (2, 0, 0) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  unfold V1_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < (R - 1)*(P*Q - 1) := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + c + 4) * (a + b + c + 5) * (a + b + 2) * (a + b + 3) * (a + 2) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r1_orb_201 (P Q R : ℚ) (h : ConeO3 P Q R) : V1_s5_O3 P Q R (2, 0, 1) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  unfold V1_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < P*Q - 1 := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + 3) * (a + 2) * (((a + (3) * b + (2) * c + 10) * a + ((3) * b + (4) * c + 20) * b + (c + 12) * c + 30) * a + ((b + (2) * c + 10) * b + (c + 12) * c + 30) * b + ((2) * c + 15) * c + 26) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r1_orb_210 (P Q R : ℚ) (h : ConeO3 P Q R) : V1_s5_O3 P Q R (2, 1, 0) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P*Q - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < ((a + (2) * b + c + 8) * a + (b + c + 8) * b + (3) * c + 14) by positivity) (by ring))
  unfold V1_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring)

/-- Check #12 (`thm:order3`(5)): Regime 1 `V_1(d) ≤ 0` on all 7 allowed orbits (Order 3). -/
theorem check12_s5_r1_allowed_nonpos (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d ∈ ({(2, 0, 0), (0, 2, 0), (2, 1, 0), (1, 2, 0), (2, 0, 1), (0, 2, 1), (1, 1, 1)} : Finset Orb18)) :
    V1_s5_O3 P Q R d ≤ 0 := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c12r1_orb_020 P Q R h
  · exact c12r1_orb_021 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c12r1_orb_111 P Q R h
  · exact c12r1_orb_120 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c12r1_orb_200 P Q R h
  · exact c12r1_orb_201 P Q R h
  · exact c12r1_orb_210 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)

/-- Check #12 (`thm:order3`(5)): Step 5 Regime 2 (`Delta_12 < 0`) 3-term physical identity `V_2(d)`. -/
def V2_s5_O3 (P Q R : ℚ) (d : Orb18) : ℚ :=
  M18 (1, 1, 0) d P Q R
    - ((P - R) / (R - 1)) * M18 (0, 2, 1) d P Q R
    - ((Q - 1) / (P - 1)) * M18 (2, 0, 1) d P Q R

/-- Check #12 (`thm:order3`(5)): Regime 2 `-V_2(0) > 0` on `ConeO3`. -/
theorem check12_s5_r2_v0_neg (P Q R : ℚ) (h : ConeO3 P Q R) :
    (0 : ℚ) < (P - R)/(R - 1) - 1 + (Q - 1)/(P - 1) := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 2) by positivity) (by ring))
  have hd1 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hden : (0 : ℚ) < (P - 1)*(R - 1) := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) * (a + b + 2) by positivity) (by ring)
  have hnum : (0 : ℚ) < ((b + c + 3) * a + (b + 3) * b + c + 4) := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

/-- Check #12 (`thm:order3`(5)): Regime 2 exact evaluation `V_2((1, 2, 0)) = Q * Delta_12 / (R - 1) < 0`. -/
theorem check12_s5_r2_at_120 (P Q R : ℚ) (h : ConeO3 P Q R)
    (hDelta : (P - 1) * (Q - 1) - (P + Q - 2) * (R - 1) < 0) :
    V2_s5_O3 P Q R (1, 2, 0) = Q * ((P - 1) * (Q - 1) - (P + Q - 2) * (R - 1)) / (R - 1) ∧
    V2_s5_O3 P Q R (1, 2, 0) < 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  have hR1 : 0 < R - 1 := by linarith
  have hP1 : 0 < P - 1 := by linarith
  have hQ0 : 0 < Q := by linarith
  have heq : V2_s5_O3 P Q R (1, 2, 0) = Q * ((P - 1) * (Q - 1) - (P + Q - 2) * (R - 1)) / (R - 1) := by
    simp [V2_s5_O3, M18, cPP]; field_simp [ne_of_gt hR1, ne_of_gt hP1]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < -(Q * ((P - 1) * (Q - 1) - (P + Q - 2) * (R - 1))) / (R - 1) := div_pos (by linarith [mul_neg_of_pos_of_neg hQ0 hDelta]) hR1
  rw [neg_div] at hpos; linarith

private theorem c12r2_orb_020 (P Q R : ℚ) (h : ConeO3 P Q R) : V2_s5_O3 P Q R (0, 2, 0) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 2) by positivity) (by ring))
  unfold V2_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < R - 1 := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + c + 5) * ((b + 2) * a + (b + c + 5) * b + c + 5) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r2_orb_021 (P Q R : ℚ) (h : ConeO3 P Q R) : V2_s5_O3 P Q R (0, 2, 1) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 2) by positivity) (by ring))
  unfold V2_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < 1 := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (1 : ℚ) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + c + 5) * ((b + 1) * a + (b + c + 5) * b + c + 3) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r2_orb_111 (P Q R : ℚ) (h : ConeO3 P Q R) : V2_s5_O3 P Q R (1, 1, 1) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 2) by positivity) (by ring))
  unfold V2_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring)

private theorem c12r2_orb_200 (P Q R : ℚ) (h : ConeO3 P Q R) : V2_s5_O3 P Q R (2, 0, 0) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 2) by positivity) (by ring))
  unfold V2_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < 1 := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (1 : ℚ) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + c + 5) * (a + b + 3) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r2_orb_201 (P Q R : ℚ) (h : ConeO3 P Q R) : V2_s5_O3 P Q R (2, 0, 1) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 2) by positivity) (by ring))
  unfold V2_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  have hden : (0 : ℚ) < 1 := by (try simp only [hPeq, hQeq, hReq]); exact lt_of_lt_of_eq (show (0 : ℚ) < (1 : ℚ) by positivity) (by ring)
  have hnum : (0 : ℚ) ≤ (a + b + 3) * ((a + b + c + 5) * a + b + c + 3) := by positivity
  refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring

private theorem c12r2_orb_210 (P Q R : ℚ) (h : ConeO3 P Q R) : V2_s5_O3 P Q R (2, 1, 0) ≤ 0 := by
  rcases h with ⟨hR, hP, hQ⟩
  obtain ⟨a, ha, hReq⟩ : ∃ a : ℚ, 0 ≤ a ∧ R = 2 + a := ⟨R - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hPeq⟩ : ∃ b : ℚ, 0 ≤ b ∧ P = 3 + a + b := ⟨P - R - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - P - 2, by linarith, by linarith⟩
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + 1) by positivity) (by ring))
  have hd1 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < (a + b + 2) by positivity) (by ring))
  unfold V2_s5_O3
  simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, H_poly, ite_true, ite_false]
  rw [← neg_nonneg]
  exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0, hd1]; (try simp only [hPeq, hQeq, hReq]); ring)

/-- Check #12 (`thm:order3`(5)): Regime 2 `V_2(d) ≤ 0` on all remaining 6 allowed orbits (Order 3). -/
theorem check12_s5_r2_other_nonpos (P Q R : ℚ) (h : ConeO3 P Q R) (d : Orb18) (hd : d ∈ ({(2, 0, 0), (0, 2, 0), (2, 1, 0), (2, 0, 1), (0, 2, 1), (1, 1, 1)} : Finset Orb18)) :
    V2_s5_O3 P Q R d ≤ 0 := by
  rcases d with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c12r2_orb_020 P Q R h
  · exact c12r2_orb_021 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c12r2_orb_111 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exact c12r2_orb_200 P Q R h
  · exact c12r2_orb_201 P Q R h
  · exact c12r2_orb_210 P Q R h
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroFreq, Prod.mk.injEq]; all_goals decide)


end Fuglede.Zp2q2r.Order3
