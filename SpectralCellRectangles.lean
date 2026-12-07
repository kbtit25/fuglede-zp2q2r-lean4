module

public import TopMixedOrder
public import SpectralWeight
public import CycleArrays

/-! Vanishing of the two square-square modes forces exact binary rectangular
cells in the actual finite subset. Uses a mixed finite difference, not an
assumption of the structural output of a vanishing-sum theorem. -/

public section

open scoped BigOperators ZMod
open Polynomial

namespace FugledeP2Q2R

theorem rectangle_identity_of_separated_support {n : ℕ} [NeZero n]
    (f : ZMod n → ℂ) (s t : ZMod n)
    (h : ∀ b, 𝓕 f b ≠ 0 → character n s b = 1 ∨ character n t b = 1) :
    ∀ x, f (x + s + t) + f x = f (x + s) + f (x + t) := by
  let g : ZMod n → ℂ := (fun x => f (x + t)) - f
  have hg (b : ZMod n) : 𝓕 g b = (character n t b - 1) * 𝓕 f b := by
    change (𝓕 ((fun x => f (x + t)) - f)) b = _
    rw [map_sub, Pi.sub_apply, dft_translate, sub_mul, one_mul]
  have hper : ∀ x, g (x + s) = g x :=
    (periodic_iff_fourier_support g s).mpr (by
      intro b hb
      rw [hg] at hb
      have hf : 𝓕 f b ≠ 0 := (mul_ne_zero_iff.mp hb).2
      exact (h b hf).resolve_right (fun ht => hb (by rw [ht, sub_self, zero_mul])))
  intro x
  have he := hper x
  change f (x + s + t) - f (x + s) = f (x + t) - f x at he
  linear_combination he

private theorem character_eq_one_of_nsmul_zero_and_dvd {n d : ℕ} [NeZero n]
    (s b : ZMod n) (hs : d • s = 0) (hd : d ∣ b.val) :
    character n s b = 1 := by
  obtain ⟨k,hk⟩ := hd
  have hb : (↑(d * k) : ZMod n) = b := by rw [← hk, ZMod.natCast_zmod_val]
  have hm : (d : ZMod n) * s = 0 := by simpa only [nsmul_eq_mul] using hs
  rw [character_eq_stdAddChar, ← hb, Nat.cast_mul]
  rw [show s * ((d : ZMod n) * k) = ((d : ZMod n) * s) * k by ac_rfl,
    hm, zero_mul, AddChar.map_zero_eq_one]

theorem mask_two_top_orders_imply_rectangle {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (h1 : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (h2 : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (s t : ZMod (P ^ 2 * Q ^ 2 * R)) (hs : P • s = 0) (ht : Q • t = 0) :
    ∀ x, indicator A (x + s + t) + indicator A x =
      indicator A (x + s) + indicator A (x + t) := by
  apply rectangle_identity_of_separated_support
  intro b hb
  by_cases hP' : P ∣ b.val
  · exact Or.inl (character_eq_one_of_nsmul_zero_and_dvd s b hs hP')
  by_cases hQ' : Q ∣ b.val
  · exact Or.inr (character_eq_one_of_nsmul_zero_and_dvd t b ht hQ')
  exfalso
  have hval {d : ℕ} (hd : d ∣ P ^ 2 * Q ^ 2 * R) :
      ZMod.castHom hd (ZMod d) b = 0 ↔ d ∣ b.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
  have hx : (lowTriple P Q R b).1 ≠ 0 := fun h => hP' ((hval _).mp h)
  have hy : (lowTriple P Q R b).2.1 ≠ 0 := fun h => hQ' ((hval _).mp h)
  have horder : cyclotomic (addOrderOf b) ℤ ∣ maskPolynomial A := by
    by_cases hz : (lowTriple P Q R b).2.2 = 0
    · rw [double_square_order_of_low_coordinates hP hQ hR b hx hy hz]
      exact h1
    · have ho := full_order_of_nonzero_lowTriple hP hQ hR b hx hy hz
      simpa only [ho] using h2
  apply hb
  rw [dft_indicator]
  apply (spectral_sum_zero_iff_cyclotomic_order A (-b)).mpr
  simpa only [addOrderOf_neg] using horder

/-- On each actual high-digit cell, the rectangle identity implies that
membership depends on at most one high coordinate. There is no multisets
ambiguity in this binary statement. -/
theorem actual_cell_has_parallel_lines {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (h1 : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (h2 : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (x : ZMod (P ^ 2 * Q ^ 2 * R))
    (u : I → ZMod (P ^ 2 * Q ^ 2 * R)) (v : J → ZMod (P ^ 2 * Q ^ 2 * R))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0) :
    (∃ S : Set I, ∀ i j, x + u i + v j ∈ A ↔ i ∈ S) ∨
    (∃ T : Set J, ∀ i j, x + u i + v j ∈ A ↔ j ∈ T) := by
  classical
  let f (i : I) (j : J) : ℕ := if x + u i + v j ∈ A then 1 else 0
  have hle (i : I) (j : J) : f i j ≤ 1 := by
    dsimp [f]
    split <;> omega
  have hrect (i i' : I) (j j' : J) : f i j + f i' j' = f i j' + f i' j := by
    have hsu : P • (u i - u i') = 0 := by rw [nsmul_sub, hu, hu, sub_self]
    have hsv : Q • (v j - v j') = 0 := by rw [nsmul_sub, hv, hv, sub_self]
    have he := mask_two_top_orders_imply_rectangle hP hQ hR A h1 h2
      (u i - u i') (v j - v j') hsu hsv (x + u i' + v j')
    rw [show x + u i' + v j' + (u i - u i') + (v j - v j') = x + u i + v j by abel,
      show x + u i' + v j' + (u i - u i') = x + u i + v j' by abel,
      show x + u i' + v j' + (v j - v j') = x + u i' + v j by abel] at he
    exact_mod_cast (show (f i j : ℂ) + f i' j' = f i j' + f i' j by
      simpa only [f, indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using he)
  rcases binary_rectangle_decompose f hle hrect with ⟨a,ha⟩ | ⟨b,hb⟩
  · left
    refine ⟨{i | a i = 1}, ?_⟩
    intro i j
    have he := ha i j
    change (if x + u i + v j ∈ A then 1 else 0) = a i at he
    change _ ↔ a i = 1
    by_cases hmem : x + u i + v j ∈ A <;> simp_all <;> omega
  · right
    refine ⟨{j | b j = 1}, ?_⟩
    intro i j
    have he := hb i j
    change (if x + u i + v j ∈ A then 1 else 0) = b j at he
    change _ ↔ b j = 1
    by_cases hmem : x + u i + v j ∈ A <;> simp_all <;> omega

@[expose] noncomputable def alongOrbit {n : ℕ} (r : ℕ) (f : ZMod n → ℂ)
    (w : ZMod n) (x : ZMod n) : ℂ :=
  ∑ i : Fin r, f (x + i.val • w)

theorem character_nsmul_left {n : ℕ} [NeZero n] (k : ℕ) (s b : ZMod n) :
    character n (k • s) b = (character n s b) ^ k := by
  simp only [character_eq_stdAddChar]
  have he : (k • s) * b = k • (s * b) := by simp [nsmul_eq_mul, mul_assoc]
  rw [he, AddChar.map_nsmul_eq_pow]

theorem dft_alongOrbit {n : ℕ} [NeZero n]
    (r : ℕ) (f : ZMod n → ℂ) (w b : ZMod n) :
    𝓕 (alongOrbit r f w) b =
      (∑ i : Fin r, character n w b ^ i.val) * 𝓕 f b := by
  have he : alongOrbit r f w = ∑ i : Fin r, (fun x => f (x + i.val • w)) := by
    funext x
    simp only [alongOrbit, Finset.sum_apply]
  rw [he, map_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [dft_translate, character_nsmul_left]

theorem alongOrbit_support_divisibility {n r : ℕ} [NeZero n] (f : ZMod n → ℂ)
    (w b : ZMod n) (hw : addOrderOf w = r)
    (hb : 𝓕 (alongOrbit r f w) b ≠ 0) : r ∣ b.val := by
  rw [dft_alongOrbit] at hb
  have hsum := (mul_ne_zero_iff.mp hb).1
  have hpow : character n w b ^ r = 1 := by
    rw [← character_nsmul_left]
    have hz : r • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (by rw [hw])
    rw [hz, character_eq_stdAddChar, zero_mul, AddChar.map_zero_eq_one]
  have hone : character n w b = 1 := by
    by_contra hne
    apply hsum
    rw [Fin.sum_univ_eq_sum_range]
    have hh := geom_sum_mul (character n w b) r
    rw [hpow, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
  have hwb : w * b = 0 := by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one, ← character_eq_stdAddChar]
    exact hone
  rw [← hw]
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rwa [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- Averaging the actual support along the singleton direction removes the
full-order frequency. Thus just the square-square mode is needed to obtain
a rectangular identity for the marginal counting function. -/
theorem square_square_mode_implies_marginal_rectangle {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hz : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (w s t : ZMod (P ^ 2 * Q ^ 2 * R)) (hw : addOrderOf w = R)
    (hs : P • s = 0) (ht : Q • t = 0) :
    ∀ x, alongOrbit R (indicator A) w (x + s + t) + alongOrbit R (indicator A) w x =
      alongOrbit R (indicator A) w (x + s) + alongOrbit R (indicator A) w (x + t) := by
  apply rectangle_identity_of_separated_support
  intro b hb
  by_cases hP' : P ∣ b.val
  · exact Or.inl (character_eq_one_of_nsmul_zero_and_dvd s b hs hP')
  by_cases hQ' : Q ∣ b.val
  · exact Or.inr (character_eq_one_of_nsmul_zero_and_dvd t b ht hQ')
  exfalso
  have hr := alongOrbit_support_divisibility (indicator A) w b hw hb
  have hval {d : ℕ} (hd : d ∣ P ^ 2 * Q ^ 2 * R) :
      ZMod.castHom hd (ZMod d) b = 0 ↔ d ∣ b.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
  have hx : (lowTriple P Q R b).1 ≠ 0 := fun h => hP' ((hval _).mp h)
  have hy : (lowTriple P Q R b).2.1 ≠ 0 := fun h => hQ' ((hval _).mp h)
  have hh : (lowTriple P Q R b).2.2 = 0 := (hval _).mpr hr
  have ho := double_square_order_of_low_coordinates hP hQ hR b hx hy hh
  have ht' : 𝓕 (indicator A) b = 0 := by
    rw [dft_indicator]
    apply (spectral_sum_zero_iff_cyclotomic_order A (-b)).mpr
    simpa only [addOrderOf_neg, ho] using hz
  exact hb (by rw [dft_alongOrbit, ht', mul_zero])

end FugledeP2Q2R
