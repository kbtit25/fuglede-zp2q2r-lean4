module

public import Fuglede.Zp2q2r.Basic


@[expose] public section

/-!
# Order 2 ($2 \le P < R < Q$, $\mathbb{Z}_{p^2 q r^2}$) Continuous-Cone Certificates
-/

set_option maxHeartbeats 2000000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Fuglede.Zp2q2r.Order2

/-- Check #01 (`thm:order2`(1)): `f_3(g) ≥ 0` on all 17 non-zero orbits (Order 2). -/
theorem check01_f3_nonneg_O2 (P Q R : ℚ) (h : ConeO2 P Q R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ H_poly P Q R + Q * (P * R - P - R) * uPP g.1.val P + P * (Q * R - Q - R) * uPP g.2.1.val Q + P * Q * uPP g.1.val P * uPP g.2.1.val Q * uR g.2.2.val R := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 20 * a * b + 8 * a * c + 42 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 7 * c + 29 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 20 * a * b + 8 * a * c + 42 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 7 * c + 29 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 10 * a * b + 4 * a * c + 23 * a + b ^ 2 + b * c + 8 * b + 3 * c + 15 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 10 * a * b + 4 * a * c + 23 * a + b ^ 2 + b * c + 8 * b + 3 * c + 15 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 14 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 30 * a ^ 2 * b + a ^ 2 * c ^ 2 + 18 * a ^ 2 * c + 68 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 18 * a * b ^ 2 + a * b * c ^ 2 + 22 * a * b * c + 91 * a * b + 4 * a * c ^ 2 + 47 * a * c + 132 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 23 * b ^ 2 + 2 * b * c ^ 2 + 27 * b * c + 82 * b + 4 * c ^ 2 + 37 * c + 85 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 14 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 30 * a ^ 2 * b + a ^ 2 * c ^ 2 + 18 * a ^ 2 * c + 68 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 18 * a * b ^ 2 + a * b * c ^ 2 + 22 * a * b * c + 91 * a * b + 4 * a * c ^ 2 + 47 * a * c + 132 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 23 * b ^ 2 + 2 * b * c ^ 2 + 27 * b * c + 82 * b + 4 * c ^ 2 + 37 * c + 85 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 11 * a * b + 5 * a * c + 26 * a + 2 * b ^ 2 + 2 * b * c + 14 * b + 6 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 9 * a ^ 2 + a * b ^ 2 + a * b * c + 11 * a * b + 5 * a * c + 26 * a + 2 * b ^ 2 + 2 * b * c + 14 * b + 6 * c + 24 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 10 * a ^ 2 + a * b ^ 2 + a * b * c + 12 * a * b + 5 * a * c + 31 * a + 2 * b ^ 2 + 2 * b * c + 16 * b + 6 * c + 30 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 14 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 30 * a ^ 2 * b + a ^ 2 * c ^ 2 + 19 * a ^ 2 * c + 71 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 18 * a * b ^ 2 + a * b * c ^ 2 + 23 * a * b * c + 95 * a * b + 5 * a * c ^ 2 + 57 * a * c + 154 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 24 * b ^ 2 + 2 * b * c ^ 2 + 30 * b * c + 94 * b + 6 * c ^ 2 + 54 * c + 120 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 15 * a ^ 2 * b + 6 * a ^ 2 * c + 41 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 35 * a * b + 12 * a * c + 63 * a + 4 * b ^ 2 + 4 * b * c + 26 * b + 8 * c + 34 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 15 * a ^ 2 * b + 6 * a ^ 2 * c + 41 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 35 * a * b + 12 * a * c + 63 * a + 4 * b ^ 2 + 4 * b * c + 26 * b + 8 * c + 34 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 14 * a ^ 2 * b + 6 * a ^ 2 * c + 41 * a ^ 2 + 3 * a * b ^ 2 + 3 * a * b * c + 28 * a * b + 11 * a * c + 61 * a + 2 * b ^ 2 + 2 * b * c + 16 * b + 6 * c + 30 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 26 * a ^ 2 * b + 7 * a ^ 2 * c + 43 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 17 * a * b ^ 2 + a * b * c ^ 2 + 18 * a * b * c + 75 * a * b + a * c ^ 2 + 20 * a * c + 75 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 22 * b ^ 2 + 2 * b * c ^ 2 + 24 * b * c + 70 * b + 2 * c ^ 2 + 20 * c + 50 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)

/-- Check #01 (`thm:order2`(1)): `f_3(0) > PQ / 2` on Order 2. -/
theorem check01_f3_origin_O2 (P Q R : ℚ) (h : ConeO2 P Q R) :
    (P*Q/2) < (P*Q*(P*Q*R - P*Q - R)/(2*P*Q*R - P*Q - P*R - Q*R)) := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rw [← sub_pos]
  have hd0 : (2*P*Q*R - P*Q - P*R - Q*R : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < 2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 2 * a * b ^ 2 + 2 * a * b * c + 20 * a * b + 8 * a * c + 42 * a + 3 * b ^ 2 + 3 * b * c + 20 * b + 7 * c + 29 by positivity) (by ring))
  have hden : (0 : ℚ) < 4 * a ^ 3 + 8 * a ^ 2 * b + 4 * a ^ 2 * c + 34 * a ^ 2 + 4 * a * b ^ 2 + 4 * a * b * c + 40 * a * b + 16 * a * c + 84 * a + 6 * b ^ 2 + 6 * b * c + 40 * b + 14 * c + 58 := by positivity
  have hnum : (0 : ℚ) < a ^ 4 + 3 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 26 * a ^ 2 * b + 7 * a ^ 2 * c + 43 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 17 * a * b ^ 2 + a * b * c ^ 2 + 18 * a * b * c + 75 * a * b + a * c ^ 2 + 20 * a * c + 75 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 22 * b ^ 2 + 2 * b * c ^ 2 + 24 * b * c + 70 * b + 2 * c ^ 2 + 20 * c + 50 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring

/-- Check #02 (`thm:order2`(6)): `f_{2,odd}(g) ≥ 0` on all 17 non-zero orbits (Order 2, `P=2`). -/
theorem check02_f2odd_nonneg_O2 (Q R : ℚ) (hR : 3 ≤ R) (hQ : R + 2 ≤ Q) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ (5 * Q * R - 4 * Q - 4 * R) + Q * R * vPP g.1.val 2 + 2 * Q * (R - 2) * uPP g.1.val 2 + 4 * (Q * R - Q - R) * uPP g.2.1.val Q + 4 * Q * uPP g.1.val 2 * uPP g.2.1.val Q * uR g.2.2.val R := by
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + b := ⟨R - 3, by linarith, by ring⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 24 * b + 8 * c + 28 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 24 * b + 8 * c + 28 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 8 * b ^ 2 * c + 44 * b ^ 2 + 4 * b * c ^ 2 + 52 * b * c + 148 * b + 8 * c ^ 2 + 68 * c + 140 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 8 * b ^ 2 * c + 44 * b ^ 2 + 4 * b * c ^ 2 + 52 * b * c + 148 * b + 8 * c ^ 2 + 68 * c + 140 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 28 * b + 12 * c + 48 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 28 * b + 12 * c + 48 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 32 * b + 12 * c + 60 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 8 * b ^ 2 * c + 48 * b ^ 2 + 4 * b * c ^ 2 + 60 * b * c + 188 * b + 12 * c ^ 2 + 108 * c + 240 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 8 * b ^ 2 + 8 * b * c + 52 * b + 16 * c + 68 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 8 * b ^ 2 + 8 * b * c + 52 * b + 16 * c + 68 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 2 + 4 * b * c + 32 * b + 12 * c + 60 by positivity) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 4 * b ^ 3 + 8 * b ^ 2 * c + 44 * b ^ 2 + 4 * b * c ^ 2 + 48 * b * c + 140 * b + 4 * c ^ 2 + 40 * c + 100 by positivity) (by simp only [hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)

/-- Check #02 (`thm:order2`(6)): `f_{2,odd}(0) > 4Q / 3` on Order 2 (`P=2`). -/
theorem check02_f2odd_origin_O2 (Q R : ℚ) (hR : 3 ≤ R) (hQ : R + 2 ≤ Q) :
    (4*Q/3) < ((6*Q*R + 4*Q*(Q - 1)*(R - 1) + 2*Q*(R - 2) - 4*Q - 4*R + (Q - 1)*(4*Q*R - 4*Q - 4*R))/(5*Q*R - 4*Q - 4*R)) := by
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + b := ⟨R - 3, by linarith, by ring⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rw [← sub_pos]
  have hd0 : (5*Q*R - 4*Q - 4*R : ℚ) ≠ 0 := ne_of_gt (by simp only [hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < 5 * b ^ 2 + 5 * b * c + 32 * b + 11 * c + 43 by positivity) (by ring))
  have hden : (0 : ℚ) < 15 * b ^ 2 + 15 * b * c + 96 * b + 33 * c + 129 := by positivity
  have hnum : (0 : ℚ) < 4 * b ^ 3 + 8 * b ^ 2 * c + 48 * b ^ 2 + 4 * b * c ^ 2 + 52 * b * c + 172 * b + 4 * c ^ 2 + 52 * c + 160 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring

/-- Check #04 (`thm:order2`(1)): `f'_{PQ}` non-M orbits `≥ 0` on `ConeO2Odd`. -/
theorem check04_fp_PQ_O2 (P Q R : ℚ) (h : ConeO2Odd P Q R) (hM : 0 ≤ 2 * P ^ 2 * Q * R - P ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 * R + P * Q ^ 2 - P * Q * R + Q * R) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ (P - 1) * H_poly P Q R + (P - 1) * Q * (P * R - P - R) * uPP g.1.val P + P * (Q * R - Q - R) * vPP g.1.val P * vPP g.2.1.val Q + (P - 1) * P * Q * uPP g.1.val P * vPP g.2.1.val Q * uR g.2.2.val R := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 3 + a := ⟨P - 3, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 5 + a + b := ⟨R - P - 2, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 7 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 4 + 4 * a ^ 3 * b + 2 * a ^ 3 * c + 32 * a ^ 3 + 2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 42 * a ^ 2 * b + 19 * a ^ 2 * c + 179 * a ^ 2 + 10 * a * b ^ 2 + 10 * a * b * c + 134 * a * b + 57 * a * c + 416 * a + 13 * b ^ 2 + 13 * b * c + 138 * b + 56 * c + 347 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 4 + 4 * a ^ 3 * b + 2 * a ^ 3 * c + 32 * a ^ 3 + 2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 42 * a ^ 2 * b + 19 * a ^ 2 * c + 179 * a ^ 2 + 10 * a * b ^ 2 + 10 * a * b * c + 134 * a * b + 57 * a * c + 416 * a + 13 * b ^ 2 + 13 * b * c + 138 * b + 56 * c + 347 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq hM (by ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq hM (by ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq hM (by ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq hM (by ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 17 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 22 * a ^ 2 * b + 10 * a ^ 2 * c + 101 * a ^ 2 + 5 * a * b ^ 2 + 5 * a * b * c + 72 * a * b + 31 * a * c + 247 * a + 6 * b ^ 2 + 6 * b * c + 72 * b + 30 * c + 210 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + 2 * a ^ 4 * c + 23 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 4 * a ^ 3 * b * c + 51 * a ^ 3 * b + a ^ 3 * c ^ 2 + 33 * a ^ 3 * c + 203 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 33 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 43 * a ^ 2 * b * c + 305 * a ^ 2 * b + 10 * a ^ 2 * c ^ 2 + 192 * a ^ 2 * c + 853 * a ^ 2 + 5 * a * b ^ 3 + 10 * a * b ^ 2 * c + 108 * a * b ^ 2 + 5 * a * b * c ^ 2 + 139 * a * b * c + 751 * a * b + 31 * a * c ^ 2 + 463 * a * c + 1692 * a + 6 * b ^ 3 + 12 * b ^ 2 * c + 108 * b ^ 2 + 6 * b * c ^ 2 + 138 * b * c + 642 * b + 30 * c ^ 2 + 390 * c + 1260 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + 2 * a ^ 4 * c + 23 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 4 * a ^ 3 * b * c + 51 * a ^ 3 * b + a ^ 3 * c ^ 2 + 33 * a ^ 3 * c + 203 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 33 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 43 * a ^ 2 * b * c + 305 * a ^ 2 * b + 10 * a ^ 2 * c ^ 2 + 192 * a ^ 2 * c + 853 * a ^ 2 + 5 * a * b ^ 3 + 10 * a * b ^ 2 * c + 108 * a * b ^ 2 + 5 * a * b * c ^ 2 + 139 * a * b * c + 751 * a * b + 31 * a * c ^ 2 + 463 * a * c + 1692 * a + 6 * b ^ 3 + 12 * b ^ 2 * c + 108 * b ^ 2 + 6 * b * c ^ 2 + 138 * b * c + 642 * b + 30 * c ^ 2 + 390 * c + 1260 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 2 * a ^ 4 * b + a ^ 4 * c + 19 * a ^ 4 + a ^ 3 * b ^ 2 + a ^ 3 * b * c + 26 * a ^ 3 * b + 12 * a ^ 3 * c + 135 * a ^ 3 + 7 * a ^ 2 * b ^ 2 + 7 * a ^ 2 * b * c + 116 * a ^ 2 * b + 51 * a ^ 2 * c + 449 * a ^ 2 + 16 * a * b ^ 2 + 16 * a * b * c + 216 * a * b + 92 * a * c + 704 * a + 12 * b ^ 2 + 12 * b * c + 144 * b + 60 * c + 420 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + a ^ 4 * c + 20 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 3 * a ^ 3 * b * c + 47 * a ^ 3 * b + 15 * a ^ 3 * c + 156 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 32 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 34 * a ^ 2 * b * c + 267 * a ^ 2 * b + 2 * a ^ 2 * c ^ 2 + 89 * a ^ 2 * c + 598 * a ^ 2 + 5 * a * b ^ 3 + 10 * a * b ^ 2 * c + 103 * a * b ^ 2 + 5 * a * b * c ^ 2 + 113 * a * b * c + 637 * a * b + 10 * a * c ^ 2 + 225 * a * c + 1115 * a + 6 * b ^ 3 + 12 * b ^ 2 * c + 102 * b ^ 2 + 6 * b * c ^ 2 + 114 * b * c + 534 * b + 12 * c ^ 2 + 198 * c + 798 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 6 + 3 * a ^ 5 * b + 2 * a ^ 5 * c + 26 * a ^ 5 + 3 * a ^ 4 * b ^ 2 + 4 * a ^ 4 * b * c + 60 * a ^ 4 * b + a ^ 4 * c ^ 2 + 38 * a ^ 4 * c + 269 * a ^ 4 + a ^ 3 * b ^ 3 + 2 * a ^ 3 * b ^ 2 * c + 42 * a ^ 3 * b ^ 2 + a ^ 3 * b * c ^ 2 + 54 * a ^ 3 * b * c + 454 * a ^ 3 * b + 12 * a ^ 3 * c ^ 2 + 273 * a ^ 3 * c + 1415 * a ^ 3 + 8 * a ^ 2 * b ^ 3 + 16 * a ^ 2 * b ^ 2 * c + 206 * a ^ 2 * b ^ 2 + 8 * a ^ 2 * b * c ^ 2 + 259 * a ^ 2 * b * c + 1628 * a ^ 2 * b + 53 * a ^ 2 * c ^ 2 + 936 * a ^ 2 * c + 3996 * a ^ 2 + 21 * a * b ^ 3 + 42 * a * b ^ 2 * c + 427 * a * b ^ 2 + 21 * a * b * c ^ 2 + 529 * a * b * c + 2781 * a * b + 102 * a * c ^ 2 + 1541 * a * c + 5759 * a + 18 * b ^ 3 + 36 * b ^ 2 * c + 318 * b ^ 2 + 18 * b * c ^ 2 + 390 * b * c + 1818 * b + 72 * c ^ 2 + 978 * c + 3318 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + a ^ 4 * c + 20 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 3 * a ^ 3 * b * c + 47 * a ^ 3 * b + 15 * a ^ 3 * c + 156 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 32 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 34 * a ^ 2 * b * c + 267 * a ^ 2 * b + 2 * a ^ 2 * c ^ 2 + 89 * a ^ 2 * c + 598 * a ^ 2 + 5 * a * b ^ 3 + 10 * a * b ^ 2 * c + 103 * a * b ^ 2 + 5 * a * b * c ^ 2 + 113 * a * b * c + 637 * a * b + 10 * a * c ^ 2 + 225 * a * c + 1115 * a + 6 * b ^ 3 + 12 * b ^ 2 * c + 102 * b ^ 2 + 6 * b * c ^ 2 + 114 * b * c + 534 * b + 12 * c ^ 2 + 198 * c + 798 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys]

/-- Check #04 (`thm:order2`(1)): `f''_{PQ}` non-M orbits `≥ 0` on `ConeO2Odd`. -/
theorem check04_fpp_PQ_O2 (P Q R : ℚ) (h : ConeO2Odd P Q R) (hM : 2 * P ^ 2 * Q * R - P ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 * R + P * Q ^ 2 - P * Q * R + Q * R ≤ 0) (g : Orb18) (hg : g ≠ orbZeroPhys) :
    0 ≤ (Q - 1) * (Q * R - Q - R) - (Q - 1) * (P * R - Q * R + Q) * uPP g.1.val P + Q * (P - 1) * uPP g.1.val P * vPP g.2.1.val Q * uR g.2.2.val R + (Q * R - Q - R) * vPP g.1.val P * vPP g.2.1.val Q := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 3 + a := ⟨P - 3, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 5 + a + b := ⟨R - P - 2, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 7 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rcases g with ⟨i0, i1, i2⟩; fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 3 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 3 * a * b ^ 2 + 4 * a * b * c + 34 * a * b + a * c ^ 2 + 21 * a * c + 93 * a + b ^ 3 + 2 * b ^ 2 * c + 17 * b ^ 2 + b * c ^ 2 + 21 * b * c + 93 * b + 4 * c ^ 2 + 51 * c + 161 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 3 * a ^ 2 * b + 2 * a ^ 2 * c + 17 * a ^ 2 + 3 * a * b ^ 2 + 4 * a * b * c + 34 * a * b + a * c ^ 2 + 21 * a * c + 93 * a + b ^ 3 + 2 * b ^ 2 * c + 17 * b ^ 2 + b * c ^ 2 + 21 * b * c + 93 * b + 4 * c ^ 2 + 51 * c + 161 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 14 * a ^ 2 + a * b ^ 2 + a * b * c + 16 * a * b + 7 * a * c + 59 * a + 2 * b ^ 2 + 2 * b * c + 24 * b + 10 * c + 70 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 20 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 42 * a ^ 2 * b + a ^ 2 * c ^ 2 + 27 * a ^ 2 * c + 143 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 24 * a * b ^ 2 + a * b * c ^ 2 + 31 * a * b * c + 179 * a * b + 7 * a * c ^ 2 + 111 * a * c + 424 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 36 * b ^ 2 + 2 * b * c ^ 2 + 46 * b * c + 214 * b + 10 * c ^ 2 + 130 * c + 420 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 20 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 42 * a ^ 2 * b + a ^ 2 * c ^ 2 + 27 * a ^ 2 * c + 143 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 24 * a * b ^ 2 + a * b * c ^ 2 + 31 * a * b * c + 179 * a * b + 7 * a * c ^ 2 + 111 * a * c + 424 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 36 * b ^ 2 + 2 * b * c ^ 2 + 46 * b * c + 214 * b + 10 * c ^ 2 + 130 * c + 420 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 * b + a ^ 3 * c + 4 * a ^ 3 + 2 * a ^ 2 * b ^ 2 + 3 * a ^ 2 * b * c + 21 * a ^ 2 * b + a ^ 2 * c ^ 2 + 17 * a ^ 2 * c + 52 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 20 * a * b ^ 2 + a * b * c ^ 2 + 27 * a * b * c + 117 * a * b + 7 * a * c ^ 2 + 81 * a * c + 212 * a + 3 * b ^ 3 + 6 * b ^ 2 * c + 42 * b ^ 2 + 3 * b * c ^ 2 + 54 * b * c + 189 * b + 12 * c ^ 2 + 117 * c + 276 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (neg_nonneg.mpr hM) (by ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 3 * b + a ^ 3 * c + 5 * a ^ 3 + 4 * a ^ 2 * b ^ 2 + 5 * a ^ 2 * b * c + 39 * a ^ 2 * b + a ^ 2 * c ^ 2 + 20 * a ^ 2 * c + 70 * a ^ 2 + 2 * a * b ^ 3 + 4 * a * b ^ 2 * c + 39 * a * b ^ 2 + 2 * a * b * c ^ 2 + 48 * a * b * c + 214 * a * b + 9 * a * c ^ 2 + 110 * a * c + 307 * a + 5 * b ^ 3 + 10 * b ^ 2 * c + 72 * b ^ 2 + 5 * b * c ^ 2 + 88 * b * c + 319 * b + 16 * c ^ 2 + 163 * c + 402 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + 2 * a ^ 4 * c + 22 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 4 * a ^ 3 * b * c + 50 * a ^ 3 * b + a ^ 3 * c ^ 2 + 32 * a ^ 3 * c + 188 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 34 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 44 * a ^ 2 * b * c + 302 * a ^ 2 * b + 10 * a ^ 2 * c ^ 2 + 185 * a ^ 2 * c + 780 * a ^ 2 + 6 * a * b ^ 3 + 12 * a * b ^ 2 * c + 123 * a * b ^ 2 + 6 * a * b * c ^ 2 + 156 * a * b * c + 786 * a * b + 33 * a * c ^ 2 + 462 * a * c + 1575 * a + 9 * b ^ 3 + 18 * b ^ 2 * c + 144 * b ^ 2 + 9 * b * c ^ 2 + 180 * b * c + 747 * b + 36 * c ^ 2 + 423 * c + 1242 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [H_poly, uPP, vPP, uR, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ 2 * a ^ 3 * b + a ^ 3 * c + 5 * a ^ 3 + 4 * a ^ 2 * b ^ 2 + 5 * a ^ 2 * b * c + 39 * a ^ 2 * b + a ^ 2 * c ^ 2 + 20 * a ^ 2 * c + 70 * a ^ 2 + 2 * a * b ^ 3 + 4 * a * b ^ 2 * c + 39 * a * b ^ 2 + 2 * a * b * c ^ 2 + 48 * a * b * c + 214 * a * b + 9 * a * c ^ 2 + 110 * a * c + 307 * a + 5 * b ^ 3 + 10 * b ^ 2 * c + 72 * b ^ 2 + 5 * b * c ^ 2 + 88 * b * c + 319 * b + 16 * c ^ 2 + 163 * c + 402 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; simp_all [orbZeroPhys]

/-- Check #04 (`thm:order2`(1)): `-M(P, Q, R) > 0` on `3 ≤ P`, `P + 2 ≤ R`, `2P + 1 ≤ Q`. -/
theorem check04_negM_pos_O2 (P Q R : ℚ) (hP : 3 ≤ P) (hR : P + 2 ≤ R) (hQ : 2 * P + 1 ≤ Q) :
    0 < -(2 * P ^ 2 * Q * R - P ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 * R + P * Q ^ 2 - P * Q * R + Q * R) := by
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 3 + a := ⟨P - 3, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 5 + a + b := ⟨R - P - 2, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 7 + 2 * a + c := ⟨Q - (2 * P + 1), by linarith, by linarith⟩
  exact lt_of_lt_of_eq (show (0 : ℚ) < 2 * a ^ 3 * c + 3 * a ^ 3 + 2 * a ^ 2 * b * c + 5 * a ^ 2 * b + a ^ 2 * c ^ 2 + 22 * a ^ 2 * c + 34 * a ^ 2 + a * b * c ^ 2 + 15 * a * b * c + 30 * a * b + 7 * a * c ^ 2 + 81 * a * c + 121 * a + 3 * b * c ^ 2 + 26 * b * c + 44 * b + 12 * c ^ 2 + 97 * c + 136 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #05 (`thm:order2`(2)): Step 5 physical-identity combination `V(d)` on Order 2. -/
def V_s5_O2 (P Q R : ℚ) (d : Orb18) : ℚ :=
  M18 (1, 1, 0) d P Q R + ((R - P) / (R - 1)) * M18 (0, 1, 1) d P Q R
    - ((Q - 1) / (P - 1)) * M18 (2, 0, 1) d P Q R

/-- Check #05 (`thm:order2`(2)): `-V(0) > 0` on Order 2. -/
theorem check05_s5_v0_neg_O2 (P Q R : ℚ) (h : ConeO2 P Q R) :
    (0 : ℚ) < -(-P + R)/(R - 1) - 1 + (Q - 1)/(P - 1) := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  have hd0 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < a + 1 by positivity) (by ring))
  have hd1 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < a + b + 2 by positivity) (by ring))
  have hden : (0 : ℚ) < a ^ 2 + a * b + 3 * a + b + 2 := by positivity
  have hnum : (0 : ℚ) < a * c + 2 * a + b ^ 2 + b * c + 4 * b + 2 * c + 5 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring

/-- Check #05 (`thm:order2`(2)): `V(d) ≤ 0` on all 7 allowed orbits `d ∉ Z_S5` (Order 2). -/
theorem check05_s5_allowed_nonpos_O2 (P Q R : ℚ) (h : ConeO2 P Q R) (d : Orb18)
    (hd : d ∈ ({(2, 0, 0), (0, 2, 0), (2, 1, 0), (1, 2, 0), (2, 0, 1), (0, 2, 1), (1, 1, 1)} : Finset Orb18)) :
    V_s5_O2 P Q R d ≤ 0 := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  unfold V_s5_O2
  have hd0 : (R - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < a + b + 2 by positivity) (by ring))
  have hd1 : (P - 1 : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < a + 1 by positivity) (by ring))
  rcases d with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; rw [← neg_nonneg]; have hden : (0 : ℚ) < a + b + 2 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 2 + 3 * a * b + a * c + 8 * a + 2 * b ^ 2 + 2 * b * c + 13 * b + 3 * c + 15 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; rw [← neg_nonneg]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) ≤ a * b + b ^ 2 + b * c + 5 * b := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; rw [← neg_nonneg]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; rw [← neg_nonneg]; have hden : (0 : ℚ) < a + b + 2 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 8 * a ^ 2 + a * b ^ 2 + a * b * c + 8 * a * b + 3 * a * c + 16 * a + b + c + 5 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; rw [← neg_nonneg]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 2 + a * b + a * c + 7 * a + 2 * b + 2 * c + 10 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; rw [← neg_nonneg]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 8 * a ^ 2 + a * b ^ 2 + a * b * c + 10 * a * b + 4 * a * c + 19 * a + 2 * b ^ 2 + 2 * b * c + 12 * b + 4 * c + 14 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; rw [← neg_nonneg]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0, hd1]; simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)

/-- Check #06 (`thm:order2`(3)): `opt > 6Q / 5` for `P=2, R=3, Q ≥ 7`. -/
theorem check06_q7_opt (Q : ℚ) (hQ : 7 ≤ Q) :
    (6*Q/5) < (2*Q*(Q - 1)/(3*Q - 6) + Q/(3*Q - 6) - (6 - 2*Q)*(Q - 1)/(3*Q - 6) + 1) := by
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 7 + c := ⟨Q - 7, by linarith, by ring⟩
  rw [← sub_pos]
  have hd0 : (3*Q - 6 : ℚ) ≠ 0 := ne_of_gt (by simp only [hQeq]; exact lt_of_lt_of_eq (show (0 : ℚ) < 3 * c + 15 by positivity) (by ring))
  have hden : (0 : ℚ) < 15 * c + 75 := by positivity
  have hnum : (0 : ℚ) < 2 * c ^ 2 + 34 * c + 140 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring

/-- Check #06 (`thm:order2`(3)): all 17 non-zero dual slacks `≥ 0` for `P=2, R=3, Q ≥ 7`. -/
theorem check06_q7_slacks (Q : ℚ) (hQ : 7 ≤ Q) (d : Orb18) (hd : d ≠ orbZeroFreq) :
    0 ≤ phi18 d 2 Q 3 - ((-2 * Q / (3 * (Q - 2))) * M18 (2, 2, 0) d 2 Q 3 + (-2 * Q * (Q - 1) / (3 * (Q - 2))) * M18 (0, 0, 0) d 2 Q 3 + (-2 * (Q - 3) * (Q - 1) / (3 * (Q - 2))) * M18 (2, 0, 1) d 2 Q 3 + (Q / (3 * (Q - 2))) * M18 (0, 1, 1) d 2 Q 3) := by
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 7 + c := ⟨Q - 7, by linarith, by ring⟩
  have hd0 : (Q - 2 : ℚ) ≠ 0 := ne_of_gt (by simp only [hQeq]; exact lt_of_lt_of_eq (show (0 : ℚ) < c + 5 by positivity) (by ring))
  rcases d with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 2 * c ^ 2 + 16 * c + 14 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 5 * c ^ 3 + 95 * c ^ 2 + 601 * c + 1267 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 4 * c ^ 3 + 70 * c ^ 2 + 404 * c + 770 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 6 * c ^ 2 + 72 * c + 210 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 6 * c ^ 2 + 78 * c + 252 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 5 * c ^ 3 + 93 * c ^ 2 + 573 * c + 1169 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 4 * c ^ 3 + 66 * c ^ 2 + 348 * c + 574 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 4 * c ^ 2 + 50 * c + 154 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 8 * c ^ 2 + 88 * c + 224 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 6 * c ^ 2 + 78 * c + 252 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 10 * c ^ 3 + 188 * c ^ 2 + 1174 * c + 2436 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 3 * c + 15 := by positivity
    have hnum : (0 : ℚ) ≤ 8 * c ^ 3 + 136 * c ^ 2 + 752 * c + 1344 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq]; ring

/-- Check #06 (`thm:order2`(3)): exact rational corner `(P, R, Q) = (2, 3, 5)` (`opt = 15/2 > 30/7`). -/
theorem check06_corner_235 (d : Orb18) (hd : d ≠ orbZeroFreq) :
    (30 : ℚ) / 7 < 1 - (-1 + -4 + -2 + 1 / 2) ∧
    0 ≤ phi18 d 2 5 3 - ((-1) * M18 (2, 2, 0) d 2 5 3 + (-4) * M18 (0, 0, 0) d 2 5 3 +
      (-2) * M18 (2, 0, 1) d 2 5 3 + (1 / 2) * M18 (0, 2, 1) d 2 5 3) := by
  constructor
  · norm_num
  · rcases d with ⟨i0, i1, i2⟩
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      first | (exfalso; exact hd rfl) | (simp (config := { decide := true }) [M18, phi18, cPP, phiPP]; try norm_num)

/-- Check #07 (`thm:order2`(4)): `|A| = PQ^2` 2-freq dual slacks `≥ 0` and `opt = PQ > PR` (Order 2). -/
theorem check07_PQ2_BQ0_O2 (P Q R : ℚ) (h : ConeO2 P Q R) (d : Orb18) (hd : d ≠ orbZeroFreq) (hd1 : d ≠ (1, 0, 0)) (hd2 : d ≠ (0, 1, 0)) :
    P * R < 1 + (Q - 1) + (P - 1) * Q ∧ 0 ≤ phi18 d P Q R - (-(Q - 1) * M18 (2, 1, 1) d P Q R - (P - 1) * Q * M18 (1, 0, 0) d P Q R) := by
  constructor
  · rcases h with ⟨hP, hR, hQ⟩; nlinarith
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rcases d with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a * b + a + b ^ 2 + b * c + 6 * b + c + 5 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 3 * a ^ 2 * b + 2 * a ^ 2 * c + 12 * a ^ 2 + 3 * a * b ^ 2 + 4 * a * b * c + 23 * a * b + a * c ^ 2 + 14 * a * c + 44 * a + b ^ 3 + 2 * b ^ 2 * c + 11 * b ^ 2 + b * c ^ 2 + 13 * b * c + 39 * b + 2 * c ^ 2 + 19 * c + 45 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 * b + a ^ 2 + a * b ^ 2 + a * b * c + 7 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + c + 5 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 * b + a ^ 2 * c + 3 * a ^ 2 + a * b ^ 2 + 2 * a * b * c + 9 * a * b + a * c ^ 2 + 9 * a * c + 18 * a + b ^ 2 + 2 * b * c + 8 * b + c ^ 2 + 8 * c + 15 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 13 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 26 * a ^ 2 * b + a ^ 2 * c ^ 2 + 16 * a ^ 2 * c + 56 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 14 * a * b ^ 2 + a * b * c ^ 2 + 17 * a * b * c + 62 * a * b + 3 * a * c ^ 2 + 33 * a * c + 89 * a + b ^ 3 + 2 * b ^ 2 * c + 11 * b ^ 2 + b * c ^ 2 + 13 * b * c + 39 * b + 2 * c ^ 2 + 19 * c + 45 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 14 * a ^ 2 * b + 6 * a ^ 2 * c + 41 * a ^ 2 + 3 * a * b ^ 2 + 3 * a * b * c + 28 * a * b + 11 * a * c + 61 * a + 2 * b ^ 2 + 2 * b * c + 16 * b + 6 * c + 30 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + 2 * a ^ 3 * c + 13 * a ^ 3 + a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 16 * a ^ 2 * b + a ^ 2 * c ^ 2 + 16 * a ^ 2 * c + 57 * a ^ 2 + 3 * a * b ^ 2 + 6 * a * b * c + 34 * a * b + 3 * a * c ^ 2 + 34 * a * c + 95 * a + 2 * b ^ 2 + 4 * b * c + 20 * b + 2 * c ^ 2 + 20 * c + 50 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + 2 * a ^ 4 * c + 14 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 4 * a ^ 3 * b * c + 31 * a ^ 3 * b + a ^ 3 * c ^ 2 + 19 * a ^ 3 * c + 72 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 20 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 25 * a ^ 2 * b * c + 109 * a ^ 2 * b + 5 * a ^ 2 * c ^ 2 + 60 * a ^ 2 * c + 168 * a ^ 2 + 3 * a * b ^ 3 + 6 * a * b ^ 2 * c + 39 * a * b ^ 2 + 3 * a * b * c ^ 2 + 47 * a * b * c + 155 * a * b + 8 * a * c ^ 2 + 77 * a * c + 179 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 22 * b ^ 2 + 2 * b * c ^ 2 + 26 * b * c + 74 * b + 4 * c ^ 2 + 34 * c + 70 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

/-- Check #07 (`thm:order2`(4)): `P=2` 3-freq dual `opt > 2R` (Order 2). -/
theorem check07_2Q2_BQ2_opt_O2 (Q R : ℚ) (hR : 3 ≤ R) (hQ : R + 2 ≤ Q) :
    (2*R) < (Q*R*(Q - 1)/(Q*R + 2*Q - 2*R) + Q*(R - 2)/(Q*R + 2*Q - 2*R) + R*(Q - 2)*(Q - 1)/(Q*R + 2*Q - 2*R) + 1) := by
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + b := ⟨R - 3, by linarith, by ring⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rw [← sub_pos]
  have hd0 : (Q*R + 2*Q - 2*R : ℚ) ≠ 0 := ne_of_gt (by simp only [hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 by positivity) (by ring))
  have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
  have hnum : (0 : ℚ) < 2 * b ^ 2 * c + 2 * b ^ 2 + 2 * b * c ^ 2 + 14 * b * c + 8 * b + 6 * c ^ 2 + 24 * c + 6 := by positivity
  refine lt_of_lt_of_eq (div_pos hnum hden) ?_
  field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring

/-- Check #07 (`thm:order2`(4)): `P=2` 3-freq dual slacks `≥ 0` (Order 2). -/
theorem check07_2Q2_BQ2_slacks_O2 (Q R : ℚ) (hR : 3 ≤ R) (hQ : R + 2 ≤ Q) (d : Orb18) (hd : d ≠ orbZeroFreq) (hd1 : d ≠ (1, 0, 0)) (hd2 : d ≠ (0, 1, 0)) :
    0 ≤ phi18 d 2 Q R - ((-Q * (R - 2) / (Q * R + 2 * Q - 2 * R)) * M18 (2, 2, 0) d 2 Q R + (-R * (Q - 2) * (Q - 1) / (Q * R + 2 * Q - 2 * R)) * M18 (2, 0, 1) d 2 Q R + (-Q * R * (Q - 1) / (Q * R + 2 * Q - 2 * R)) * M18 (1, 0, 0) d 2 Q R) := by
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + b := ⟨R - 3, by linarith, by ring⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  have hd0 : (Q*R + 2*Q - 2*R : ℚ) ≠ 0 := ne_of_gt (by simp only [hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 by positivity) (by ring))
  rcases d with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ b ^ 4 + 2 * b ^ 3 * c + 12 * b ^ 3 + b ^ 2 * c ^ 2 + 16 * b ^ 2 * c + 50 * b ^ 2 + 4 * b * c ^ 2 + 38 * b * c + 84 * b + 3 * c ^ 2 + 24 * c + 45 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 2 * b ^ 3 + 4 * b ^ 2 * c + 24 * b ^ 2 + 2 * b * c ^ 2 + 30 * b * c + 94 * b + 6 * c ^ 2 + 54 * c + 120 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 2 * b ^ 4 + 6 * b ^ 3 * c + 32 * b ^ 3 + 6 * b ^ 2 * c ^ 2 + 70 * b ^ 2 * c + 190 * b ^ 2 + 2 * b * c ^ 3 + 44 * b * c ^ 2 + 268 * b * c + 496 * b + 6 * c ^ 3 + 78 * c ^ 2 + 336 * c + 480 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ b ^ 5 + 3 * b ^ 4 * c + 18 * b ^ 4 + 3 * b ^ 3 * c ^ 2 + 42 * b ^ 3 * c + 130 * b ^ 3 + b ^ 2 * c ^ 3 + 30 * b ^ 2 * c ^ 2 + 222 * b ^ 2 * c + 474 * b ^ 2 + 6 * b * c ^ 3 + 101 * b * c ^ 2 + 528 * b * c + 877 * b + 9 * c ^ 3 + 114 * c ^ 2 + 477 * c + 660 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ b ^ 4 + 2 * b ^ 3 * c + 12 * b ^ 3 + b ^ 2 * c ^ 2 + 16 * b ^ 2 * c + 50 * b ^ 2 + 4 * b * c ^ 2 + 38 * b * c + 84 * b + 3 * c ^ 2 + 24 * c + 45 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 2 * b ^ 3 + 4 * b ^ 2 * c + 24 * b ^ 2 + 2 * b * c ^ 2 + 30 * b * c + 94 * b + 6 * c ^ 2 + 54 * c + 120 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 2 * b ^ 4 + 6 * b ^ 3 * c + 32 * b ^ 3 + 6 * b ^ 2 * c ^ 2 + 70 * b ^ 2 * c + 190 * b ^ 2 + 2 * b * c ^ 3 + 44 * b * c ^ 2 + 268 * b * c + 496 * b + 6 * c ^ 3 + 78 * c ^ 2 + 336 * c + 480 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ b ^ 5 + 3 * b ^ 4 * c + 18 * b ^ 4 + 3 * b ^ 3 * c ^ 2 + 42 * b ^ 3 * c + 130 * b ^ 3 + b ^ 2 * c ^ 3 + 30 * b ^ 2 * c ^ 2 + 222 * b ^ 2 * c + 474 * b ^ 2 + 6 * b * c ^ 3 + 101 * b * c ^ 2 + 528 * b * c + 877 * b + 9 * c ^ 3 + 114 * c ^ 2 + 477 * c + 660 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 2 * b ^ 4 + 4 * b ^ 3 * c + 28 * b ^ 3 + 2 * b ^ 2 * c ^ 2 + 40 * b ^ 2 * c + 148 * b ^ 2 + 12 * b * c ^ 2 + 136 * b * c + 356 * b + 18 * c ^ 2 + 156 * c + 330 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 4 * b ^ 3 + 8 * b ^ 2 * c + 48 * b ^ 2 + 4 * b * c ^ 2 + 60 * b * c + 188 * b + 12 * c ^ 2 + 108 * c + 240 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 4 * b ^ 4 + 12 * b ^ 3 * c + 64 * b ^ 3 + 12 * b ^ 2 * c ^ 2 + 140 * b ^ 2 * c + 380 * b ^ 2 + 4 * b * c ^ 3 + 88 * b * c ^ 2 + 536 * b * c + 992 * b + 12 * c ^ 3 + 156 * c ^ 2 + 672 * c + 960 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < b ^ 2 + b * c + 8 * b + 5 * c + 19 := by positivity
    have hnum : (0 : ℚ) ≤ 2 * b ^ 5 + 6 * b ^ 4 * c + 36 * b ^ 4 + 6 * b ^ 3 * c ^ 2 + 84 * b ^ 3 * c + 260 * b ^ 3 + 2 * b ^ 2 * c ^ 3 + 60 * b ^ 2 * c ^ 2 + 444 * b ^ 2 * c + 948 * b ^ 2 + 12 * b * c ^ 3 + 202 * b * c ^ 2 + 1056 * b * c + 1754 * b + 18 * c ^ 3 + 228 * c ^ 2 + 954 * c + 1320 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hQeq, hReq]; ring

/-- Check #08 (`thm:order2`(5)): exact equality `opt = PQ` and `y_5 > 0` on `ConeO2`. -/
theorem check08_5A_opt_eq_PQ (P Q R : ℚ) (h : ConeO2 P Q R) :
    0 < Q * (P - 1) / (Q * R - Q - R) ∧
    1 - (-Q * (P - 1) * (Q - 1) * (R - 1) / (Q * R - Q - R) + (1 - Q) + Q * (P - 1) / (Q * R - Q - R)) = P * Q := by
  rcases h with ⟨hP, hR, hQ⟩
  have hden : 0 < Q * R - Q - R := by nlinarith
  constructor
  · exact div_pos (by nlinarith) hden
  · field_simp [ne_of_gt hden]; ring

/-- Check #08 (`thm:order2`(5)): all 16 non-`Q` slacks `≥ 0` on `ConeO2`. -/
theorem check08_5A_slacks_O2 (P Q R : ℚ) (h : ConeO2 P Q R) (d : Orb18) (hd : d ≠ orbZeroFreq) (hdQ : d ≠ (0, 1, 0)) :
    0 ≤ phi18 d P Q R - ((-Q * (P - 1) * (Q - 1) * (R - 1) / (Q * R - Q - R)) * M18 (0, 0, 0) d P Q R + (1 - Q) * M18 (2, 0, 1) d P Q R + (Q * (P - 1) / (Q * R - Q - R)) * M18 (0, 1, 1) d P Q R) := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  have hd0 : (Q*R - Q - R : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 by positivity) (by ring))
  rcases d with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 3 * b + 3 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 12 * a ^ 2 * b + a ^ 2 * c + 2 * a ^ 2 + 3 * a * b ^ 3 + 4 * a * b ^ 2 * c + 24 * a * b ^ 2 + a * b * c ^ 2 + 16 * a * b * c + 49 * a * b + a * c ^ 2 + 9 * a * c + 14 * a + b ^ 4 + 2 * b ^ 3 * c + 12 * b ^ 3 + b ^ 2 * c ^ 2 + 15 * b ^ 2 * c + 47 * b ^ 2 + 3 * b * c ^ 2 + 29 * b * c + 64 * b + 2 * c ^ 2 + 14 * c + 20 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 4 + 4 * a ^ 3 * b + 3 * a ^ 3 * c + 16 * a ^ 3 + 6 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * c + 47 * a ^ 2 * b + 3 * a ^ 2 * c ^ 2 + 34 * a ^ 2 * c + 92 * a ^ 2 + 4 * a * b ^ 3 + 9 * a * b ^ 2 * c + 46 * a * b ^ 2 + 6 * a * b * c ^ 2 + 66 * a * b * c + 174 * a * b + a * c ^ 3 + 20 * a * c ^ 2 + 118 * a * c + 218 * a + b ^ 4 + 3 * b ^ 3 * c + 15 * b ^ 3 + 3 * b ^ 2 * c ^ 2 + 32 * b ^ 2 * c + 82 * b ^ 2 + b * c ^ 3 + 19 * b * c ^ 2 + 108 * b * c + 193 * b + 2 * c ^ 3 + 26 * c ^ 2 + 113 * c + 165 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 5 + 5 * a ^ 4 * b + 3 * a ^ 4 * c + 18 * a ^ 4 + 10 * a ^ 3 * b ^ 2 + 12 * a ^ 3 * b * c + 71 * a ^ 3 * b + 3 * a ^ 3 * c ^ 2 + 40 * a ^ 3 * c + 124 * a ^ 3 + 10 * a ^ 2 * b ^ 3 + 18 * a ^ 2 * b ^ 2 * c + 105 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * c ^ 2 + 118 * a ^ 2 * b * c + 360 * a ^ 2 * b + a ^ 2 * c ^ 3 + 26 * a ^ 2 * c ^ 2 + 186 * a ^ 2 * c + 402 * a ^ 2 + 5 * a * b ^ 4 + 12 * a * b ^ 3 * c + 69 * a * b ^ 3 + 9 * a * b ^ 2 * c ^ 2 + 116 * a * b ^ 2 * c + 348 * a * b ^ 2 + 2 * a * b * c ^ 3 + 51 * a * b * c ^ 2 + 358 * a * b * c + 759 * a * b + 4 * a * c ^ 3 + 66 * a * c ^ 2 + 349 * a * c + 601 * a + b ^ 5 + 3 * b ^ 4 * c + 17 * b ^ 4 + 3 * b ^ 3 * c ^ 2 + 38 * b ^ 3 * c + 112 * b ^ 3 + b ^ 2 * c ^ 3 + 25 * b ^ 2 * c ^ 2 + 172 * b ^ 2 * c + 357 * b ^ 2 + 4 * b * c ^ 3 + 64 * b * c ^ 2 + 329 * b * c + 551 * b + 4 * c ^ 3 + 52 * c ^ 2 + 226 * c + 330 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 5 + 4 * a ^ 4 * b + 2 * a ^ 4 * c + 15 * a ^ 4 + 6 * a ^ 3 * b ^ 2 + 6 * a ^ 3 * b * c + 46 * a ^ 3 * b + a ^ 3 * c ^ 2 + 21 * a ^ 3 * c + 85 * a ^ 3 + 4 * a ^ 2 * b ^ 3 + 6 * a ^ 2 * b ^ 2 * c + 48 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c ^ 2 + 44 * a ^ 2 * b * c + 184 * a ^ 2 * b + 6 * a ^ 2 * c ^ 2 + 76 * a ^ 2 * c + 225 * a ^ 2 + a * b ^ 4 + 2 * a * b ^ 3 * c + 18 * a * b ^ 3 + a * b ^ 2 * c ^ 2 + 25 * a * b ^ 2 * c + 113 * a * b ^ 2 + 7 * a * b * c ^ 2 + 95 * a * b * c + 296 * a * b + 11 * a * c ^ 2 + 111 * a * c + 274 * a + b ^ 4 + 2 * b ^ 3 * c + 14 * b ^ 3 + b ^ 2 * c ^ 2 + 19 * b ^ 2 * c + 71 * b ^ 2 + 5 * b * c ^ 2 + 57 * b * c + 154 * b + 6 * c ^ 2 + 54 * c + 120 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 13 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 27 * a ^ 2 * b + a ^ 2 * c ^ 2 + 17 * a ^ 2 * c + 59 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 15 * a * b ^ 2 + a * b * c ^ 2 + 19 * a * b * c + 71 * a * b + 4 * a * c ^ 2 + 42 * a * c + 107 * a + b ^ 3 + 2 * b ^ 2 * c + 12 * b ^ 2 + b * c ^ 2 + 15 * b * c + 47 * b + 3 * c ^ 2 + 27 * c + 60 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 5 + 4 * a ^ 4 * b + 3 * a ^ 4 * c + 16 * a ^ 4 + 6 * a ^ 3 * b ^ 2 + 9 * a ^ 3 * b * c + 49 * a ^ 3 * b + 3 * a ^ 3 * c ^ 2 + 35 * a ^ 3 * c + 95 * a ^ 3 + 4 * a ^ 2 * b ^ 3 + 9 * a ^ 2 * b ^ 2 * c + 51 * a ^ 2 * b ^ 2 + 6 * a ^ 2 * b * c ^ 2 + 73 * a ^ 2 * b * c + 205 * a ^ 2 * b + a ^ 2 * c ^ 3 + 22 * a ^ 2 * c ^ 2 + 136 * a ^ 2 * c + 253 * a ^ 2 + a * b ^ 4 + 3 * a * b ^ 3 * c + 19 * a * b ^ 3 + 3 * a * b ^ 2 * c ^ 2 + 41 * a * b ^ 2 * c + 125 * a * b ^ 2 + a * b * c ^ 3 + 25 * a * b * c ^ 2 + 168 * a * b * c + 333 * a * b + 3 * a * c ^ 3 + 43 * a * c ^ 2 + 197 * a * c + 288 * a + b ^ 4 + 3 * b ^ 3 * c + 15 * b ^ 3 + 3 * b ^ 2 * c ^ 2 + 32 * b ^ 2 * c + 80 * b ^ 2 + b * c ^ 3 + 19 * b * c ^ 2 + 104 * b * c + 173 * b + 2 * c ^ 3 + 24 * c ^ 2 + 93 * c + 115 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 6 + 5 * a ^ 5 * b + 3 * a ^ 5 * c + 18 * a ^ 5 + 10 * a ^ 4 * b ^ 2 + 12 * a ^ 4 * b * c + 73 * a ^ 4 * b + 3 * a ^ 4 * c ^ 2 + 41 * a ^ 4 * c + 127 * a ^ 4 + 10 * a ^ 3 * b ^ 3 + 18 * a ^ 3 * b ^ 2 * c + 112 * a ^ 3 * b ^ 2 + 9 * a ^ 3 * b * c ^ 2 + 126 * a ^ 3 * b * c + 398 * a ^ 3 * b + a ^ 3 * c ^ 3 + 28 * a ^ 3 * c ^ 2 + 206 * a ^ 3 * c + 443 * a ^ 3 + 5 * a ^ 2 * b ^ 4 + 12 * a ^ 2 * b ^ 3 * c + 78 * a ^ 2 * b ^ 3 + 9 * a ^ 2 * b ^ 2 * c ^ 2 + 132 * a ^ 2 * b ^ 2 * c + 432 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c ^ 3 + 59 * a ^ 2 * b * c ^ 2 + 450 * a ^ 2 * b * c + 996 * a ^ 2 * b + 5 * a ^ 2 * c ^ 3 + 87 * a ^ 2 * c ^ 2 + 469 * a ^ 2 * c + 794 * a ^ 2 + a * b ^ 5 + 3 * a * b ^ 4 * c + 22 * a * b ^ 4 + 3 * a * b ^ 3 * c ^ 2 + 50 * a * b ^ 3 * c + 178 * a * b ^ 3 + a * b ^ 2 * c ^ 3 + 34 * a * b ^ 2 * c ^ 2 + 282 * a * b ^ 2 * c + 663 * a * b ^ 2 + 6 * a * b * c ^ 3 + 112 * a * b * c ^ 2 + 637 * a * b * c + 1127 * a * b + 8 * a * c ^ 3 + 110 * a * c ^ 2 + 487 * a * c + 691 * a + b ^ 5 + 3 * b ^ 4 * c + 17 * b ^ 4 + 3 * b ^ 3 * c ^ 2 + 38 * b ^ 3 * c + 110 * b ^ 3 + b ^ 2 * c ^ 3 + 25 * b ^ 2 * c ^ 2 + 168 * b ^ 2 * c + 333 * b ^ 2 + 4 * b * c ^ 3 + 62 * b * c ^ 2 + 301 * b * c + 461 * b + 4 * c ^ 3 + 48 * c ^ 2 + 186 * c + 230 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 3 + a ^ 2 * b + a ^ 2 * c + 8 * a ^ 2 + 3 * a * b + 3 * a * c + 17 * a + 2 * b + 2 * c + 10 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 10 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 13 * a ^ 2 * b + 5 * a ^ 2 * c + 33 * a ^ 2 + 3 * a * b ^ 2 + 3 * a * b * c + 25 * a * b + 8 * a * c + 44 * a + 2 * b ^ 2 + 2 * b * c + 14 * b + 4 * c + 20 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by field_simp [hd0]; simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + 2 * a ^ 3 * c + 12 * a ^ 3 + a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 15 * a ^ 2 * b + a ^ 2 * c ^ 2 + 15 * a ^ 2 * c + 49 * a ^ 2 + 3 * a * b ^ 2 + 6 * a * b * c + 31 * a * b + 3 * a * c ^ 2 + 31 * a * c + 78 * a + 2 * b ^ 2 + 4 * b * c + 18 * b + 2 * c ^ 2 + 18 * c + 40 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) ≤ a ^ 5 + 3 * a ^ 4 * b + 2 * a ^ 4 * c + 14 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 4 * a ^ 3 * b * c + 31 * a ^ 3 * b + a ^ 3 * c ^ 2 + 19 * a ^ 3 * c + 73 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 20 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 25 * a ^ 2 * b * c + 110 * a ^ 2 * b + 5 * a ^ 2 * c ^ 2 + 61 * a ^ 2 * c + 176 * a ^ 2 + 3 * a * b ^ 3 + 6 * a * b ^ 2 * c + 39 * a * b ^ 2 + 3 * a * b * c ^ 2 + 47 * a * b * c + 158 * a * b + 8 * a * c ^ 2 + 80 * a * c + 196 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 22 * b ^ 2 + 2 * b * c ^ 2 + 26 * b * c + 76 * b + 4 * c ^ 2 + 36 * c + 80 := by positivity
    refine le_of_le_of_eq (div_nonneg hnum (le_of_lt hden)) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring

/-- Check #08 (`thm:order2`(5)): strict positivity of all 6 `Q^2`-orbit slacks (`d.2.1 = 2`). -/
theorem check08_5A_strict_Q2_O2 (P Q R : ℚ) (h : ConeO2 P Q R) (d : Orb18) (hdQ2 : d.2.1 = 2) :
    0 < phi18 d P Q R - ((-Q * (P - 1) * (Q - 1) * (R - 1) / (Q * R - Q - R)) * M18 (0, 0, 0) d P Q R + (1 - Q) * M18 (2, 0, 1) d P Q R + (Q * (P - 1) / (Q * R - Q - R)) * M18 (0, 1, 1) d P Q R) := by
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  have hd0 : (Q*R - Q - R : ℚ) ≠ 0 := ne_of_gt (by simp only [hPeq, hQeq, hReq]; exact lt_of_lt_of_eq (show (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 by positivity) (by ring))
  rcases d with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) < a ^ 4 + 4 * a ^ 3 * b + 3 * a ^ 3 * c + 16 * a ^ 3 + 6 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * c + 47 * a ^ 2 * b + 3 * a ^ 2 * c ^ 2 + 34 * a ^ 2 * c + 92 * a ^ 2 + 4 * a * b ^ 3 + 9 * a * b ^ 2 * c + 46 * a * b ^ 2 + 6 * a * b * c ^ 2 + 66 * a * b * c + 174 * a * b + a * c ^ 3 + 20 * a * c ^ 2 + 118 * a * c + 218 * a + b ^ 4 + 3 * b ^ 3 * c + 15 * b ^ 3 + 3 * b ^ 2 * c ^ 2 + 32 * b ^ 2 * c + 82 * b ^ 2 + b * c ^ 3 + 19 * b * c ^ 2 + 108 * b * c + 193 * b + 2 * c ^ 3 + 26 * c ^ 2 + 113 * c + 165 := by positivity
    refine lt_of_lt_of_eq (div_pos hnum hden) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) < a ^ 5 + 5 * a ^ 4 * b + 3 * a ^ 4 * c + 18 * a ^ 4 + 10 * a ^ 3 * b ^ 2 + 12 * a ^ 3 * b * c + 71 * a ^ 3 * b + 3 * a ^ 3 * c ^ 2 + 40 * a ^ 3 * c + 124 * a ^ 3 + 10 * a ^ 2 * b ^ 3 + 18 * a ^ 2 * b ^ 2 * c + 105 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * c ^ 2 + 118 * a ^ 2 * b * c + 360 * a ^ 2 * b + a ^ 2 * c ^ 3 + 26 * a ^ 2 * c ^ 2 + 186 * a ^ 2 * c + 402 * a ^ 2 + 5 * a * b ^ 4 + 12 * a * b ^ 3 * c + 69 * a * b ^ 3 + 9 * a * b ^ 2 * c ^ 2 + 116 * a * b ^ 2 * c + 348 * a * b ^ 2 + 2 * a * b * c ^ 3 + 51 * a * b * c ^ 2 + 358 * a * b * c + 759 * a * b + 4 * a * c ^ 3 + 66 * a * c ^ 2 + 349 * a * c + 601 * a + b ^ 5 + 3 * b ^ 4 * c + 17 * b ^ 4 + 3 * b ^ 3 * c ^ 2 + 38 * b ^ 3 * c + 112 * b ^ 3 + b ^ 2 * c ^ 3 + 25 * b ^ 2 * c ^ 2 + 172 * b ^ 2 * c + 357 * b ^ 2 + 4 * b * c ^ 3 + 64 * b * c ^ 2 + 329 * b * c + 551 * b + 4 * c ^ 3 + 52 * c ^ 2 + 226 * c + 330 := by positivity
    refine lt_of_lt_of_eq (div_pos hnum hden) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) < a ^ 5 + 4 * a ^ 4 * b + 3 * a ^ 4 * c + 16 * a ^ 4 + 6 * a ^ 3 * b ^ 2 + 9 * a ^ 3 * b * c + 49 * a ^ 3 * b + 3 * a ^ 3 * c ^ 2 + 35 * a ^ 3 * c + 95 * a ^ 3 + 4 * a ^ 2 * b ^ 3 + 9 * a ^ 2 * b ^ 2 * c + 51 * a ^ 2 * b ^ 2 + 6 * a ^ 2 * b * c ^ 2 + 73 * a ^ 2 * b * c + 205 * a ^ 2 * b + a ^ 2 * c ^ 3 + 22 * a ^ 2 * c ^ 2 + 136 * a ^ 2 * c + 253 * a ^ 2 + a * b ^ 4 + 3 * a * b ^ 3 * c + 19 * a * b ^ 3 + 3 * a * b ^ 2 * c ^ 2 + 41 * a * b ^ 2 * c + 125 * a * b ^ 2 + a * b * c ^ 3 + 25 * a * b * c ^ 2 + 168 * a * b * c + 333 * a * b + 3 * a * c ^ 3 + 43 * a * c ^ 2 + 197 * a * c + 288 * a + b ^ 4 + 3 * b ^ 3 * c + 15 * b ^ 3 + 3 * b ^ 2 * c ^ 2 + 32 * b ^ 2 * c + 80 * b ^ 2 + b * c ^ 3 + 19 * b * c ^ 2 + 104 * b * c + 173 * b + 2 * c ^ 3 + 24 * c ^ 2 + 93 * c + 115 := by positivity
    refine lt_of_lt_of_eq (div_pos hnum hden) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < a ^ 2 + 2 * a * b + a * c + 6 * a + b ^ 2 + b * c + 6 * b + 2 * c + 7 := by positivity
    have hnum : (0 : ℚ) < a ^ 6 + 5 * a ^ 5 * b + 3 * a ^ 5 * c + 18 * a ^ 5 + 10 * a ^ 4 * b ^ 2 + 12 * a ^ 4 * b * c + 73 * a ^ 4 * b + 3 * a ^ 4 * c ^ 2 + 41 * a ^ 4 * c + 127 * a ^ 4 + 10 * a ^ 3 * b ^ 3 + 18 * a ^ 3 * b ^ 2 * c + 112 * a ^ 3 * b ^ 2 + 9 * a ^ 3 * b * c ^ 2 + 126 * a ^ 3 * b * c + 398 * a ^ 3 * b + a ^ 3 * c ^ 3 + 28 * a ^ 3 * c ^ 2 + 206 * a ^ 3 * c + 443 * a ^ 3 + 5 * a ^ 2 * b ^ 4 + 12 * a ^ 2 * b ^ 3 * c + 78 * a ^ 2 * b ^ 3 + 9 * a ^ 2 * b ^ 2 * c ^ 2 + 132 * a ^ 2 * b ^ 2 * c + 432 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c ^ 3 + 59 * a ^ 2 * b * c ^ 2 + 450 * a ^ 2 * b * c + 996 * a ^ 2 * b + 5 * a ^ 2 * c ^ 3 + 87 * a ^ 2 * c ^ 2 + 469 * a ^ 2 * c + 794 * a ^ 2 + a * b ^ 5 + 3 * a * b ^ 4 * c + 22 * a * b ^ 4 + 3 * a * b ^ 3 * c ^ 2 + 50 * a * b ^ 3 * c + 178 * a * b ^ 3 + a * b ^ 2 * c ^ 3 + 34 * a * b ^ 2 * c ^ 2 + 282 * a * b ^ 2 * c + 663 * a * b ^ 2 + 6 * a * b * c ^ 3 + 112 * a * b * c ^ 2 + 637 * a * b * c + 1127 * a * b + 8 * a * c ^ 3 + 110 * a * c ^ 2 + 487 * a * c + 691 * a + b ^ 5 + 3 * b ^ 4 * c + 17 * b ^ 4 + 3 * b ^ 3 * c ^ 2 + 38 * b ^ 3 * c + 110 * b ^ 3 + b ^ 2 * c ^ 3 + 25 * b ^ 2 * c ^ 2 + 168 * b ^ 2 * c + 333 * b ^ 2 + 4 * b * c ^ 3 + 62 * b * c ^ 2 + 301 * b * c + 461 * b + 4 * c ^ 3 + 48 * c ^ 2 + 186 * c + 230 := by positivity
    refine lt_of_lt_of_eq (div_pos hnum hden) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) < a ^ 4 + 2 * a ^ 3 * b + 2 * a ^ 3 * c + 12 * a ^ 3 + a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * c + 15 * a ^ 2 * b + a ^ 2 * c ^ 2 + 15 * a ^ 2 * c + 49 * a ^ 2 + 3 * a * b ^ 2 + 6 * a * b * c + 31 * a * b + 3 * a * c ^ 2 + 31 * a * c + 78 * a + 2 * b ^ 2 + 4 * b * c + 18 * b + 2 * c ^ 2 + 18 * c + 40 := by positivity
    refine lt_of_lt_of_eq (div_pos hnum hden) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; have hden : (0 : ℚ) < 1 := by positivity
    have hnum : (0 : ℚ) < a ^ 5 + 3 * a ^ 4 * b + 2 * a ^ 4 * c + 14 * a ^ 4 + 3 * a ^ 3 * b ^ 2 + 4 * a ^ 3 * b * c + 31 * a ^ 3 * b + a ^ 3 * c ^ 2 + 19 * a ^ 3 * c + 73 * a ^ 3 + a ^ 2 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c + 20 * a ^ 2 * b ^ 2 + a ^ 2 * b * c ^ 2 + 25 * a ^ 2 * b * c + 110 * a ^ 2 * b + 5 * a ^ 2 * c ^ 2 + 61 * a ^ 2 * c + 176 * a ^ 2 + 3 * a * b ^ 3 + 6 * a * b ^ 2 * c + 39 * a * b ^ 2 + 3 * a * b * c ^ 2 + 47 * a * b * c + 158 * a * b + 8 * a * c ^ 2 + 80 * a * c + 196 * a + 2 * b ^ 3 + 4 * b ^ 2 * c + 22 * b ^ 2 + 2 * b * c ^ 2 + 26 * b * c + 76 * b + 4 * c ^ 2 + 36 * c + 80 := by positivity
    refine lt_of_lt_of_eq (div_pos hnum hden) ?_
    field_simp [ne_of_gt hden, hd0]; simp only [hPeq, hQeq, hReq]; ring

/-- Check #08 (`thm:order2`(5)): `B[Q] ≠ 0` 2-freq kill (`opt = QR > PQ`) on `ConeO2`. -/
theorem check08_5A_BQ_ne0_O2 (P Q R : ℚ) (h : ConeO2 P Q R) (d : Orb18)
    (hd : d ∈ ({(2, 0, 0), (0, 2, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (2, 1, 0), (1, 2, 0), (1, 1, 1), (1, 2, 1), (2, 2, 1)} : Finset Orb18)) :
    P * Q < Q * R ∧ 0 ≤ phi18 d P Q R - (-(Q - 1) * M18 (2, 1, 1) d P Q R - Q * (R - 1) * M18 (2, 0, 0) d P Q R) := by
  constructor
  · rcases h with ⟨hP, hR, hQ⟩; nlinarith
  rcases h with ⟨hP, hR, hQ⟩
  obtain ⟨a, ha, hPeq⟩ : ∃ a : ℚ, 0 ≤ a ∧ P = 2 + a := ⟨P - 2, by linarith, by ring⟩
  obtain ⟨b, hb, hReq⟩ : ∃ b : ℚ, 0 ≤ b ∧ R = 3 + a + b := ⟨R - P - 1, by linarith, by linarith⟩
  obtain ⟨c, hc, hQeq⟩ : ∃ c : ℚ, 0 ≤ c ∧ Q = 5 + a + b + c := ⟨Q - R - 2, by linarith, by linarith⟩
  rcases d with ⟨i0, i1, i2⟩
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 + 3 * a ^ 2 * b + 2 * a ^ 2 * c + 12 * a ^ 2 + 3 * a * b ^ 2 + 4 * a * b * c + 24 * a * b + a * c ^ 2 + 14 * a * c + 45 * a + b ^ 3 + 2 * b ^ 2 * c + 12 * b ^ 2 + b * c ^ 2 + 14 * b * c + 45 * b + 2 * c ^ 2 + 20 * c + 50 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 2 * c + 2 * a ^ 2 + a * b * c + 2 * a * b + a * c ^ 2 + 8 * a * c + 12 * a + b * c + 2 * b + c ^ 2 + 7 * c + 10 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 3 * a ^ 3 * b + 2 * a ^ 3 * c + 13 * a ^ 3 + 3 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b * c + 27 * a ^ 2 * b + a ^ 2 * c ^ 2 + 16 * a ^ 2 * c + 57 * a ^ 2 + a * b ^ 3 + 2 * a * b ^ 2 * c + 15 * a * b ^ 2 + a * b * c ^ 2 + 18 * a * b * c + 69 * a * b + 3 * a * c ^ 2 + 34 * a * c + 95 * a + b ^ 3 + 2 * b ^ 2 * c + 12 * b ^ 2 + b * c ^ 2 + 14 * b * c + 45 * b + 2 * c ^ 2 + 20 * c + 50 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 4 + 2 * a ^ 3 * b + a ^ 3 * c + 11 * a ^ 3 + a ^ 2 * b ^ 2 + a ^ 2 * b * c + 14 * a ^ 2 * b + 6 * a ^ 2 * c + 41 * a ^ 2 + 3 * a * b ^ 2 + 3 * a * b * c + 28 * a * b + 11 * a * c + 61 * a + 2 * b ^ 2 + 2 * b * c + 16 * b + 6 * c + 30 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (show (0 : ℚ) ≤ a ^ 3 * c + 2 * a ^ 3 + a ^ 2 * b * c + 2 * a ^ 2 * b + a ^ 2 * c ^ 2 + 10 * a ^ 2 * c + 16 * a ^ 2 + 3 * a * b * c + 6 * a * b + 3 * a * c ^ 2 + 23 * a * c + 34 * a + 2 * b * c + 4 * b + 2 * c ^ 2 + 14 * c + 20 by positivity) (by simp only [hPeq, hQeq, hReq]; ring)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · exfalso; first | (exact absurd hd (by decide)) | (simp_all [orbZeroPhys, orbZeroFreq, Prod.mk.injEq]; all_goals decide)
  · simp (config := { decide := true }) only [M18, phi18, cPP, phiPP, uPP, vPP, uR, hPP, H_poly, ite_true, ite_false]; exact le_of_le_of_eq (le_refl 0) (by simp only [hPeq, hQeq, hReq]; ring)

end Fuglede.Zp2q2r.Order2
