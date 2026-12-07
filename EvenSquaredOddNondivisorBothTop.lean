module

public import LargeNondivisorInterface
public import SingletonTwoBothPrimitiveAndDoubleZeroSplit
public import SingletonTwoSplitRank

/-! An odd large size on the squared-two group with a primitive zero. -/

public section
open Polynomial
namespace FugledeP2Q2R

/-- An odd large spectral member in the squared-two group, if its
own primitive mode vanishes and its size lacks a Q² factor, is actually
Q-periodic. The partner's primitive mode is not required. -/
theorem even_square_odd_large_own_top_zero_forces_Q_period {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : 2 ≠ Q) (hR2 : 2 ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hOdd : ¬2 ∣ A.card) (hQval : ¬Q^2 ∣ A.card)
    (hlarge : 2*Q*R < A.card)
    (hAt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    ∀ x ∈ A, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → x+t ∈ A := by
  have h2val : ¬2^2 ∣ A.card := fun hd => hOdd ((by decide : (2 : ℕ) ∣ 2^2).trans hd)
  have hAm := (both_double_square_modes_of_large_card Nat.prime_two hQ hR hQ2 hR2 hQR
    A B h h2val hQval hlarge).1
  have hBR : ¬cyclotomic 2 ℤ ∣ maskPolynomial B := by
    intro hb
    exact hOdd (h.1 ▸ prime_dvd_card_of_pure_cyclotomic_mode
      (j := 0) Nat.prime_two B (by simpa using hb))
  obtain ⟨D,E,hDE,hU,hDp,hEq⟩ :=
    periodic_parts_of_primitive_and_double_square_zero Nat.prime_two hQ hR A hAm hAt
  have hd : ¬ D.Nonempty := by
    intro hne
    have hD : D ⊆ A := hU ▸ Finset.subset_union_left
    have h2n : 2 ∣ 2^2*Q^2*R := ((by decide : (2 : ℕ) ∣ 2^2).trans
      (Nat.dvd_mul_right (2^2) (Q^2))).trans (Nat.dvd_mul_right _ _)
    exact hBR (opposite_pure_mode_of_nonempty_prime_part Nat.prime_two h2n B A D
      (isSpectrum_swap h) hD hne hDp)
  have hE : E = A := by rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hU
  exact hE ▸ hEq

/-- Every odd large member of the stated valuation profile with its own
primitive zero is impossible using only the lower spectral-to-tiling
implication on Z/(4QR). No common-complement input is needed. -/
theorem no_even_square_odd_large_own_top_zero_of_lower {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : 2 ≠ Q) (hR2 : 2 ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hOdd : ¬2 ∣ A.card) (hQval : ¬Q^2 ∣ A.card)
    (hlarge : 2*Q*R < A.card)
    (hAt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hQlower : ∀ C : Finset (ZMod (2^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C) :
    False := by
  have h2val : ¬2^2 ∣ A.card := fun hd => hOdd ((by decide : (2 : ℕ) ∣ 2^2).trans hd)
  have hA : A.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hlarge)
  have en : 2^2*Q^2*R = (2^2*Q*R)*Q := by ring
  have hd : Q ∣ 2^2*Q^2*R := ⟨2^2*Q*R,by rw [en,mul_comm]⟩
  have ht : Q • (((2^2*Q^2*R)/Q : ℕ) : ZMod (2^2*Q^2*R)) = 0 := by
    rw [nsmul_eq_mul,← Nat.cast_mul,mul_comm Q,Nat.div_mul_cancel hd,ZMod.natCast_self]
  have hper := even_square_odd_large_own_top_zero_forces_Q_period
    hQ hR hQ2 hR2 hQR A B h hOdd hQval hlarge hAt
  have hcard := card_dvd_of_periodic_spectrum en hQ.pos A B hA h
    (fun x hx => hper x hx _ ht) hQlower
  exact hlarge.not_ge (card_le_low_group_of_divisor_without_square
    Nat.prime_two hQ hR hcard h2val hQval)

/-- The manuscript's squared-two odd nondivisor size kQR, 2<k<Q,
forces both primitive modes nonzero as soon as the single lower
spectral-to-tiling implication on Z/(4QR) is supplied. -/
theorem even_square_odd_nondivisor_modes_nonzero_of_lower {Q R k : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : 2 ≠ Q) (hR2 : 2 ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hOdd : ¬2 ∣ A.card) (hs : A.card = k*Q*R) (hk : 2 < k) (hkQ : k < Q)
    (hQlower : ∀ C : Finset (ZMod (2^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C) :
    (¬cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
    (¬cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B) := by
  have hQval : ¬Q^2 ∣ A.card := by
    intro hd
    rw [hs,pow_two,show k*Q*R = Q*(k*R) by ac_rfl] at hd
    rcases hQ.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hQ.pos hd) with hdk | hdR
    · exact (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_two.trans hk) hkQ) hdk
    · exact (hQ.coprime_iff_not_dvd.mp ((Nat.coprime_primes hQ hR).mpr hQR)) hdR
  have hlarge : 2*Q*R < A.card := by
    rw [hs]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hk hQ.pos) hR.pos
  exact ⟨fun hAt => no_even_square_odd_large_own_top_zero_of_lower
      hQ hR hQ2 hR2 hQR A B h hOdd hQval hlarge hAt hQlower,
    fun hBt => no_even_square_odd_large_own_top_zero_of_lower hQ hR hQ2 hR2 hQR
      B A (isSpectrum_swap h) (h.1.symm ▸ hOdd) (h.1.symm ▸ hQval) (h.1.symm ▸ hlarge) hBt hQlower⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_square_odd_large_own_top_zero_forces_Q_period
#print axioms FugledeP2Q2R.no_even_square_odd_large_own_top_zero_of_lower
#print axioms FugledeP2Q2R.even_square_odd_nondivisor_modes_nonzero_of_lower
