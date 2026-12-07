module

public import FourierBasics
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! Cyclotomic zeros of the actual finite-set mask and their cardinality consequence. -/

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace FugledeP2Q2R

noncomputable def maskPolynomial {n : ℕ} (A : Finset (ZMod n)) : ℤ[X] :=
  ∑ x ∈ A, X ^ x.val

theorem mask_eval_one {n : ℕ} (A : Finset (ZMod n)) :
    (maskPolynomial A).eval 1 = (A.card : ℤ) := by
  simp [maskPolynomial, eval_finsetSum]

theorem mask_aeval {n : ℕ} (A : Finset (ZMod n)) (z : ℂ) :
    aeval z (maskPolynomial A) = ∑ x ∈ A, z ^ x.val := by
  simp [maskPolynomial]

theorem primitive_mask_zero_iff {n d : ℕ} (A : Finset (ZMod n)) {ζ : ℂ}
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    aeval ζ (maskPolynomial A) = 0 ↔ cyclotomic d ℤ ∣ maskPolynomial A := by
  rw [cyclotomic_eq_minpoly hζ hd, minpoly.isIntegrallyClosed_dvd_iff (hζ.isIntegral hd)]

theorem character_eq_mask_power {n : ℕ} [NeZero n] (x b : ZMod n) :
    character n x b = (ZMod.stdAddChar b) ^ x.val := by
  rw [character_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

theorem mask_aeval_character {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (b : ZMod n) :
    aeval (ZMod.stdAddChar b) (maskPolynomial A) = ∑ x ∈ A, character n x b := by
  rw [mask_aeval]
  simp only [character_eq_mask_power]

theorem spectral_sum_zero_iff_cyclotomic {n d : ℕ} [NeZero n] (A : Finset (ZMod n))
    (b : ZMod n) (hd : 0 < d) (hζ : IsPrimitiveRoot (ZMod.stdAddChar b) d) :
    (∑ x ∈ A, character n x b) = 0 ↔ cyclotomic d ℤ ∣ maskPolynomial A := by
  rw [← mask_aeval_character]
  exact primitive_mask_zero_iff A hd hζ

theorem stdAddChar_isPrimitiveRoot_addOrder {n : ℕ} [NeZero n] (b : ZMod n) :
    IsPrimitiveRoot (ZMod.stdAddChar b) (addOrderOf b) := by
  constructor
  · have hz : addOrderOf b • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)
    rw [← AddChar.map_nsmul_eq_pow, hz, AddChar.map_zero_eq_one]
  · intro m hm
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one]
    exact hm

theorem spectral_sum_zero_iff_cyclotomic_order {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (b : ZMod n) :
    (∑ x ∈ A, character n x b) = 0 ↔ cyclotomic (addOrderOf b) ℤ ∣ maskPolynomial A :=
  spectral_sum_zero_iff_cyclotomic A b (addOrderOf_pos b)
    (stdAddChar_isPrimitiveRoot_addOrder b)

theorem isSpectrum_difference_forces_cyclotomic {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B)
    (b : ZMod n) (hb : b ∈ B) (c : ZMod n) (hc : c ∈ B) (hne : b ≠ c) :
    cyclotomic (addOrderOf (b - c)) ℤ ∣ maskPolynomial A :=
  (spectral_sum_zero_iff_cyclotomic_order A (b - c)).mp (h.2 b hb c hc hne)

/-- Distinct positive cyclotomic factors are relatively prime in the domain
of integral polynomials (no assertion of an integral Bézout identity). -/
theorem cyclotomic_isRelPrime_int {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) :
    IsRelPrime (cyclotomic i ℤ) (cyclotomic j ℤ) := by
  rw [(cyclotomic.irreducible hi).isRelPrime_iff_not_dvd]
  intro h
  exact hij (cyclotomic_injective (eq_of_monic_of_associated
    (cyclotomic.monic i ℤ) (cyclotomic.monic j ℤ)
    (Irreducible.associated_of_dvd (cyclotomic.irreducible hi) (cyclotomic.irreducible hj) h)))

/-- If distinct positive powers indexed by successors in J all vanish,
there is one factor of p in the size for each index. -/
theorem card_dvd_of_prime_power_modes {n p : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (J : Finset ℕ)
    (h : ∀ j ∈ J, cyclotomic (p ^ (j + 1)) ℤ ∣ maskPolynomial A) :
    p ^ J.card ∣ A.card := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let S : ℕ → ℤ[X] := fun j => cyclotomic (p ^ (j + 1)) ℤ
  have hprod : (∏ j ∈ J, S j) ∣ maskPolynomial A := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      apply cyclotomic_isRelPrime_int (pow_pos hp.pos _) (pow_pos hp.pos _)
      intro he
      exact hij (Nat.succ.inj ((Nat.pow_right_injective hp.two_le) he))
    · exact h
  obtain ⟨F, hF⟩ := hprod
  have hF' := congrArg (fun f : ℤ[X] => f.eval 1) hF
  have hp' : ((p ^ J.card : ℕ) : ℤ) ∣ (A.card : ℤ) := by
    refine ⟨F.eval 1, ?_⟩
    simpa [S, eval_mul, eval_prod, Finset.prod_const, Int.natCast_pow, mask_eval_one] using hF'
  exact Int.natCast_dvd_natCast.mp hp'

end FugledeP2Q2R
