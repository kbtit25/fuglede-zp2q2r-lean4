module

public import FourierBasics

/-! Exact cyclic convolution and the Fourier support criterion for an
unnormalized weak tiling identity. -/

@[expose] public section

open scoped BigOperators ZMod

namespace FugledeP2Q2R

noncomputable def convolution {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (z : ZMod n) : ℂ :=
  ∑ x : ZMod n, f x * g (z - x)

theorem character_zero_right {n : ℕ} [NeZero n] (x : ZMod n) :
    character n x 0 = 1 := by
  simp only [character_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one]

theorem character_neg_left {n : ℕ} [NeZero n] (x b : ZMod n) :
    character n (-x) b = character n x (-b) := by
  simp only [character_eq_stdAddChar, neg_mul, mul_neg]

theorem dft_convolution {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (b : ZMod n) :
    𝓕 (convolution f g) b = 𝓕 f b * 𝓕 g b := by
  calc
    _ = ∑ z : ZMod n, ∑ x : ZMod n, f x * (character n z (-b) * g (z - x)) := by
      simp only [dft_eq_sum_character, convolution, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : ZMod n, f x * 𝓕 (fun z => g (z + -x)) b := by
      rw [Finset.sum_comm]
      simp only [dft_eq_sum_character, Finset.mul_sum, sub_eq_add_neg]
    _ = ∑ x : ZMod n, (character n x (-b) * f x) * 𝓕 g b := by
      apply Finset.sum_congr rfl
      intro x _
      rw [dft_translate, character_neg_left]
      ring
    _ = _ := by rw [← Finset.sum_mul, dft_eq_sum_character f]

theorem convolution_eq_const_of_fourier_support
    {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (c : ℂ)
    (h0 : 𝓕 f 0 * 𝓕 g 0 = (n : ℂ) * c)
    (hnonzero : ∀ b, b ≠ 0 → 𝓕 f b * 𝓕 g b = 0) :
    ∀ z, convolution f g z = c := by
  intro z
  rw [fourier_inversion (convolution f g) z]
  have hsum : (∑ b : ZMod n, character n z b * 𝓕 (convolution f g) b) =
      character n z 0 * 𝓕 (convolution f g) 0 := by
    apply Finset.sum_eq_single 0
    · intro b _ hb
      rw [dft_convolution, hnonzero b hb, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum, character_zero_right, one_mul, dft_convolution, h0, ← mul_assoc]
  simp [NeZero.ne (n := (n : ℂ))]

end FugledeP2Q2R
