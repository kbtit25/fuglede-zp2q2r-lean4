module

public import SpectralDuality
public import Mathlib.Analysis.Fourier.ZMod

/-! Compatibility of the audited cyclic character convention with Mathlib's
Fourier equivalence, and its translation/periodicity laws. -/

public section

open scoped BigOperators ZMod

namespace FugledeP2Q2R

theorem dft_eq_sum_character {n : ℕ} [NeZero n] (Φ : ZMod n → ℂ) (b : ZMod n) :
    𝓕 Φ b = ∑ x : ZMod n, character n x (-b) * Φ x := by
  simp only [ZMod.dft_apply, character_eq_stdAddChar, mul_neg, smul_eq_mul]

theorem fourier_inversion {n : ℕ} [NeZero n] (Φ : ZMod n → ℂ) (x : ZMod n) :
    Φ x = (n : ℂ)⁻¹ * ∑ b : ZMod n, character n x b * 𝓕 Φ b := by
  have h := LinearEquiv.symm_apply_apply (ZMod.dft (N := n) (E := ℂ)) Φ
  have hx := congrFun h x
  rw [ZMod.invDFT_apply] at hx
  simp only [character_eq_stdAddChar, smul_eq_mul, mul_comm] at hx ⊢
  exact hx.symm

theorem dft_translate {n : ℕ} [NeZero n] (Φ : ZMod n → ℂ) (t b : ZMod n) :
    𝓕 (fun x => Φ (x + t)) b = character n t b * 𝓕 Φ b := by
  simp only [dft_eq_sum_character, character_eq_stdAddChar]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro x
  change ZMod.stdAddChar (x * -b) * Φ (x + t) =
    ZMod.stdAddChar (t * b) * (ZMod.stdAddChar ((x + t) * -b) * Φ (x + t))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem periodic_iff_fourier_support {n : ℕ} [NeZero n] (Φ : ZMod n → ℂ) (t : ZMod n) :
    (∀ x, Φ (x + t) = Φ x) ↔
      (∀ b, 𝓕 Φ b ≠ 0 → character n t b = 1) := by
  constructor
  · intro ht b hb
    have hf : (fun x => Φ (x + t)) = Φ := funext ht
    have h := dft_translate Φ t b
    rw [hf] at h
    exact (mul_right_cancel₀ hb (show character n t b * 𝓕 Φ b = 1 * 𝓕 Φ b by
      rw [one_mul]; exact h.symm))
  · intro h
    have hf : 𝓕 (fun x => Φ (x + t)) = 𝓕 Φ := by
      funext b
      rw [dft_translate]
      by_cases hb : 𝓕 Φ b = 0
      · simp only [hb, mul_zero]
      · rw [h b hb, one_mul]
    have hΦ := (ZMod.dft (N := n) (E := ℂ)).injective hf
    exact fun x => congrFun hΦ x

end FugledeP2Q2R
