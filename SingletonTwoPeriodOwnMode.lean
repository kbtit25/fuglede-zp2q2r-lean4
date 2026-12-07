module
public import EvenDivisor
public import SingletonTwoEvenBalancedDoubleInput

public section
open scoped BigOperators
open Polynomial
namespace FugledeP2Q2R

theorem two_cyclotomic_zero_of_half_period {m : ℕ} [NeZero (m*2)]
    (hm : ¬2 ∣ m) (A : Finset (ZMod (m*2)))
    (hper : ∀ x : ZMod (m*2), x + (m : ZMod (m*2)) ∈ A ↔ x ∈ A) :
    cyclotomic 2 ℤ ∣ maskPolynomial A := by
  classical
  let n := m*2
  let w : ZMod n := m
  have hw : addOrderOf w = 2 := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left 2 m)
    simpa only [w,n,Nat.mul_div_cancel _ (by decide : 0 < 2)] using he
  have hww : w*w ≠ 0 := by
    intro h
    have h0 : ((m*m : ℕ) : ZMod n) = 0 := by rw [Nat.cast_mul]; exact h
    exact hm (Nat.dvd_of_mul_dvd_mul_left
      (Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne n)))
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hone : character n w w ≠ 1 := by
    rw [character_eq_stdAddChar]
    intro h
    apply hww
    exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
  have himg : A.image (fun x => x+w) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact (hper y).mpr hy
    · intro hx
      refine Finset.mem_image.mpr ⟨x-w, (hper (x-w)).mp ?_, by abel⟩
      simpa [w] using hx
  have heq : (∑ x ∈ A, character n (x+w) w) = ∑ x ∈ A, character n x w := by
    have hsum := Finset.sum_image (s := A) (g := fun x : ZMod n => x+w)
      (f := fun x => character n x w) (fun x _ y _ he => add_right_cancel he)
    rw [himg] at hsum
    exact hsum.symm
  have hmul (x : ZMod n) :
      character n (x+w) w = character n x w * character n w w := by
    simp only [character_eq_stdAddChar,add_mul,AddChar.map_add_eq_mul]
  simp only [hmul,← Finset.sum_mul] at heq
  have hz' : (∑ x ∈ A, character n x w) * (character n w w - 1) = 0 := by
    rw [mul_sub,mul_one,heq,sub_self]
  have hz := (mul_eq_zero.mp hz').resolve_right (sub_ne_zero.mpr hone)
  have ht := (spectral_sum_zero_iff_cyclotomic_order A w).mp hz
  rwa [hw] at ht

/-- An actual small square zero on B contradicts the remaining mixed
balanced signature with nonzero order two on A. -/
theorem singleton_two_mixed_balanced_prime_square_zero_contradiction {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*2)
    (hAtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hm : MixedPrimeParts P Q B)
    (hBP2 : cyclotomic (P^2) ℤ ∣ maskPolynomial B) : False := by
  have hb := h.1.trans hs
  have hpN : ¬P^2 ∣ B.card := by
    rw [hb,pow_two,mul_assoc]
    intro hv
    exact hP.coprime_iff_not_dvd.mp (((Nat.coprime_primes hP hQ).mpr hPQ.ne).mul_right
      ((Nat.coprime_primes hP Nat.prime_two).mpr hP2.ne'))
      (Nat.dvd_of_mul_dvd_mul_left hP.pos hv)
  have hBP : ¬cyclotomic P ℤ ∣ maskPolynomial B := by
    intro hz
    apply hpN
    have hh := card_dvd_of_prime_power_modes hP B ({0,1} : Finset ℕ) (by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa only [zero_add,pow_one] using hz
      · exact hBP2)
    simpa using hh
  obtain ⟨D,E,_,he,_,hu,_,hE⟩ := hm
  have hqn : Q ∣ P^2*Q^2*2 := ⟨P^2*Q*2,by ring⟩
  have hAq := opposite_pure_mode_of_nonempty_prime_part hQ hqn A B E h
    (hu ▸ Finset.subset_union_right) he hE
  have hper := balanced_two_periodic_of_missing_smaller_prime hP hQ hP2 hPQ A B
    (isSpectrum_swap h) (hs.trans (by ring)) hAtop hAq hBP
  have hoddP : ¬2 ∣ P := fun hd => hP2.ne ((Nat.dvd_prime hP).mp hd |>.resolve_left (by decide))
  have hQ2 := hP2.trans hPQ
  have hoddQ : ¬2 ∣ Q := fun hd => hQ2.ne ((Nat.dvd_prime hQ).mp hd |>.resolve_left (by decide))
  have hodd : ¬2 ∣ P^2*Q^2 := fun hd => by
    rcases Nat.prime_two.dvd_mul.mp hd with he | he
    · exact hoddP (Nat.prime_two.dvd_of_dvd_pow he)
    · exact hoddQ (Nat.prime_two.dvd_of_dvd_pow he)
  exact hA2 (two_cyclotomic_zero_of_half_period hodd A hper)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.two_cyclotomic_zero_of_half_period
#print axioms FugledeP2Q2R.singleton_two_mixed_balanced_prime_square_zero_contradiction
