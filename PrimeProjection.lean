module

public import CyclotomicMask

/-! Deleting a prime-power coordinate cannot identify two points of a
spectral set if that prime does not divide the cardinality. This is the
injectivity step, not a claim that the projected pair is spectral. -/

public section

open Polynomial

namespace FugledeP2Q2R

theorem prime_dvd_card_of_pure_cyclotomic_mode {n p j : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (hz : cyclotomic (p ^ (j + 1)) ℤ ∣ maskPolynomial A) :
    p ∣ A.card := by
  simpa using card_dvd_of_prime_power_modes hp A {j} (by simpa using hz)

/-- Reduction modulo m has only k-torsion in its kernel on Z/(mk). -/
theorem addOrderOf_dvd_right_factor_of_cast_eq_zero {m k : ℕ} [NeZero (m * k)]
    (x : ZMod (m * k)) (hx : ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) x = 0) :
    addOrderOf x ∣ k := by
  have hxcast : (x.val : ZMod m) = 0 := by
    rw [← map_natCast (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)),
      ZMod.natCast_zmod_val]
    exact hx
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff x.val m).mp hxcast
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, hc]
  rw [show k * (m * c) = (m * k) * c by ac_rfl, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem spectrum_cast_primePower_injOn {m p e : ℕ} [NeZero (m * p ^ e)]
    (hp : Nat.Prime p) (A B : Finset (ZMod (m * p ^ e)))
    (h : IsSpectrum (m * p ^ e) A B) (hsize : ¬ p ∣ A.card) :
    Set.InjOn (ZMod.castHom (Nat.dvd_mul_right m (p ^ e)) (ZMod m)) (↑B : Set _) := by
  intro x hx y hy hxy
  by_contra hne
  let f := ZMod.castHom (Nat.dvd_mul_right m (p ^ e)) (ZMod m)
  have hf : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨j, _, hj⟩ :=
    (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_right_factor_of_cast_eq_zero (x - y) hf)
  cases j with
  | zero =>
      simp only [pow_zero, AddMonoid.addOrderOf_eq_one_iff, sub_eq_zero] at hj
      exact hne hj
  | succ j =>
      apply hsize
      apply prime_dvd_card_of_pure_cyclotomic_mode (j := j) hp A
      rw [← hj]
      exact isSpectrum_difference_forces_cyclotomic A B h x hx y hy hne

theorem spectralPair_cast_primePower_injective {m p e : ℕ} [NeZero (m * p ^ e)]
    (hp : Nat.Prime p) (A B : Finset (ZMod (m * p ^ e)))
    (h : IsSpectrum (m * p ^ e) A B) (hsize : ¬ p ∣ A.card) :
    let f := ZMod.castHom (Nat.dvd_mul_right m (p ^ e)) (ZMod m)
    Set.InjOn f (↑A : Set _) ∧ Set.InjOn f (↑B : Set _) := by
  exact ⟨spectrum_cast_primePower_injOn hp B A (isSpectrum_swap h) (h.1.symm ▸ hsize),
    spectrum_cast_primePower_injOn hp A B h hsize⟩

end FugledeP2Q2R
