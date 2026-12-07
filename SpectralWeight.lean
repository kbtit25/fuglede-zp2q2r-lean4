module

public import WeakTiling

/-! Construct the cyclic Fourier witness using the actual spectrum difference set. -/

public section

open scoped BigOperators ZMod

namespace FugledeP2Q2R

noncomputable def indicator {n : ℕ} (A : Finset (ZMod n)) (x : ZMod n) : ℂ :=
  if x ∈ A then 1 else 0

theorem indicator_apply {n : ℕ} (A : Finset (ZMod n)) (x : ZMod n) :
    indicator A x = (if x ∈ A then 1 else 0) := by rfl

theorem dft_indicator {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (b : ZMod n) :
    𝓕 (indicator A) b = ∑ x ∈ A, character n x (-b) := by
  rw [dft_eq_sum_character]
  simp [indicator, mul_ite, Finset.sum_ite_mem]

noncomputable def correlation {n : ℕ} [NeZero n] (B : Finset (ZMod n)) :
    ZMod n → ℂ := convolution (indicator B) (fun x => indicator B (-x))

theorem correlation_zero_arg {n : ℕ} [NeZero n] (B : Finset (ZMod n)) :
    correlation B 0 = (B.card : ℂ) := by
  simp [correlation, convolution, indicator, Finset.sum_ite_mem]

theorem correlation_eq_zero_of_no_difference {n : ℕ} [NeZero n] (B : Finset (ZMod n))
    (u : ZMod n) (h : ∀ x ∈ B, ∀ y ∈ B, x - y ≠ u) :
    correlation B u = 0 := by
  unfold correlation convolution
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ B
  · have hy : x-u ∉ B := by
      intro hy
      exact h x hx (x-u) hy (by abel)
    simp [indicator, hx, hy, neg_sub]
  · simp [indicator, hx]

/-- The normalized Fourier transform of the spectrum's autocorrelation.
The positivity facts are stated and proved separately. -/
noncomputable def spectralWeight {n : ℕ} [NeZero n] (B : Finset (ZMod n)) :
    ZMod n → ℂ :=
  ((B.card : ℂ)^2)⁻¹ • 𝓕 (correlation B)

theorem dft_spectralWeight {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (b : ZMod n) :
    𝓕 (spectralWeight B) b =
      ((B.card : ℂ)^2)⁻¹ * ((n : ℂ) * correlation B (-b)) := by
  unfold spectralWeight
  rw [map_smul, ZMod.dft_dft]
  rfl

/-- A spectral pair supplies the exact convolution identity, without
assuming any unproved tiling statement. -/
theorem spectral_weak_tiling_identity {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n)) (hA : A.Nonempty) (hAB : IsSpectrum n A B) :
    ∀ z, convolution (indicator A) (spectralWeight B) z = 1 := by
  apply convolution_eq_const_of_fourier_support
  · rw [dft_indicator, dft_spectralWeight, neg_zero, correlation_zero_arg, hAB.1]
    simp only [character_zero_right, Finset.sum_const, nsmul_one, mul_one]
    have ha : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
    field_simp [ha]
  · intro b hb
    rw [dft_indicator, dft_spectralWeight]
    by_cases h : ∃ x ∈ B, ∃ y ∈ B, x - y = -b
    · obtain ⟨x, hx, y, hy, hxy⟩ := h
      have hne : x ≠ y := by
        intro he
        subst y
        apply hb
        simpa using hxy.symm
      have hz := hAB.2 x hx y hy hne
      rw [hxy] at hz
      rw [hz, zero_mul]
    · have hc : correlation B (-b) = 0 := by
        apply correlation_eq_zero_of_no_difference
        intro x hx y hy hxy
        exact h ⟨x, hx, y, hy, hxy⟩
      rw [hc]
      simp


theorem character_neg_conj {n : ℕ} [NeZero n] (x b : ZMod n) :
    character n x (-b) = (starRingEnd ℂ) (character n x b) := by
  rw [character_eq_stdAddChar, character_eq_stdAddChar, mul_neg,
    ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

theorem dft_indicator_neg {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (b : ZMod n) :
    𝓕 (indicator B) (-b) = (starRingEnd ℂ) (𝓕 (indicator B) b) := by
  rw [dft_indicator, dft_indicator, map_sum]
  simp only [neg_neg]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [neg_neg] using character_neg_conj x (-b)

theorem spectralWeight_eq_normSq {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (b : ZMod n) :
    spectralWeight B b = ((Complex.normSq (𝓕 (indicator B) b) / (B.card : ℝ)^2 : ℝ) : ℂ) := by
  unfold spectralWeight correlation
  change ((B.card : ℂ)^2)⁻¹ *
    𝓕 (convolution (indicator B) (fun x => indicator B (-x))) b = _
  rw [dft_convolution, ZMod.dft_comp_neg]
  change ((B.card : ℂ)^2)⁻¹ * (𝓕 (indicator B) b * 𝓕 (indicator B) (-b)) = _
  rw [dft_indicator_neg, Complex.mul_conj]
  push_cast
  ring

theorem spectralWeight_contains_nonneg_real {n : ℕ} [NeZero n]
    (B : Finset (ZMod n)) (b : ZMod n) :
    ∃ r : ℝ, 0 ≤ r ∧ spectralWeight B b = (r : ℂ) := by
  refine ⟨_, div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _), spectralWeight_eq_normSq B b⟩

theorem correlation_eq_filter_card {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (u : ZMod n) :
    correlation B u = ((B.filter (fun x => x - u ∈ B)).card : ℂ) := by
  unfold correlation convolution
  simp only [indicator, neg_sub, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  calc
    _ = ∑ x : ZMod n, if x ∈ B then (if x - u ∈ B then (1 : ℂ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x ∈ B <;> simp [h]
    _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem dft_spectralWeight_contains_nonneg_real {n : ℕ} [NeZero n]
    (B : Finset (ZMod n)) (b : ZMod n) :
    ∃ r : ℝ, 0 ≤ r ∧ 𝓕 (spectralWeight B) b = (r : ℂ) := by
  rw [dft_spectralWeight, correlation_eq_filter_card]
  refine ⟨((B.card : ℝ)^2)⁻¹ * ((n : ℝ) * ((B.filter (fun x => x - -b ∈ B)).card : ℝ)),
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ?_⟩
  push_cast
  rfl


theorem spectralWeight_at_zero {n : ℕ} [NeZero n] (B : Finset (ZMod n))
    (hB : B.Nonempty) : spectralWeight B 0 = 1 := by
  have hc : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
  rw [spectralWeight_eq_normSq, dft_indicator]
  simp [character_zero_right, Complex.normSq_natCast, pow_two, hc]

/-- The actual orthogonality hypothesis gives a normalized weak tiling with
nonnegative real values on both the spatial and Fourier sides. -/
theorem spectral_exists_positiveDefinite_weakTiling {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (hne : A.Nonempty) (hs : Spectral n A) :
    ∃ w : ZMod n → ℂ,
      w 0 = 1 ∧
      (∀ x, ∃ r : ℝ, 0 ≤ r ∧ w x = (r : ℂ)) ∧
      (∀ b, ∃ r : ℝ, 0 ≤ r ∧ 𝓕 w b = (r : ℂ)) ∧
      (∀ z, convolution (indicator A) w z = 1) := by
  obtain ⟨B, hB⟩ := (spectral_iff_exists_isSpectrum n A).mp hs
  have hBn : B.Nonempty := Finset.card_ne_zero.mp (hB.1.symm ▸ Finset.card_ne_zero.mpr hne)
  exact ⟨spectralWeight B, spectralWeight_at_zero B hBn,
    spectralWeight_contains_nonneg_real B, dft_spectralWeight_contains_nonneg_real B,
    spectral_weak_tiling_identity A B hne hB⟩

end FugledeP2Q2R
