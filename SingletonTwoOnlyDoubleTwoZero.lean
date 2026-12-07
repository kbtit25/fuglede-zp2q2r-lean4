module
public import SingletonTwoOddFinal
public import SingletonTwoEvenOneModeFinal
public import SingletonTwoTopNonzeroPlaneEven
public import LargeNondivisorInterface

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- The only unresolved singleton-two configurations of this forward
dispatcher have both pure order-two modes and both primitive modes zero. -/
theorem singleton_two_tiles_or_both_top_and_two_zero {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPmiss : SingletonTwoLowerSpectralToTiles (Q^2*2))
    (hQmiss : SingletonTwoLowerSpectralToTiles (P^2*2))
    (hPlow : SingletonTwoLowerSpectralToTiles (P*Q^2*2))
    (hQlow : SingletonTwoLowerSpectralToTiles (P^2*Q*2))
    (hRlow : SingletonTwoLowerSpectralToTiles (P^2*Q^2))
    (hPc : SingletonTwoLowerCommonComplement (P*Q^2*2))
    (hQc : SingletonTwoLowerCommonComplement (P^2*Q*2)) :
    (Tiles _ A ∧ Tiles _ B) ∨
      ((cyclotomic 2 ℤ ∣ maskPolynomial A) ∧
       (cyclotomic 2 ℤ ∣ maskPolynomial B) ∧
       (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) ∧
       (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)) := by
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have hQ2 := hP2.trans hPQ
  by_cases hAe : 2 ∣ A.card
  · by_cases hAm : cyclotomic 2 ℤ ∣ maskPolynomial A
    · by_cases hBm : cyclotomic 2 ℤ ∣ maskPolynomial B
      · by_cases hAp : NoCoordPlane (lowTriple P Q 2 '' (↑A : Set _))
        · by_cases hBp : NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _))
          · obtain ⟨hAt,hBt⟩ := singleton_two_both_top_zero_of_nonplanar hP hQ hP2.ne' hQ2.ne'
              A B h hAp hBp
            exact Or.inr ⟨hAm,hBm,hAt,hBt⟩
          · exact Or.inl (tiles_both_of_one_low_plane hP hQ Nat.prime_two
              A B hA h hBp hPlow hQlow hRlow)
        · exact Or.inl (tiles_both_of_one_low_plane hP hQ Nat.prime_two
            B A hB (isSpectrum_swap h) hAp hPlow hQlow hRlow).symm
      · exact Or.inl (tiles_both_singleton_two_even_one_nonzero_two hP hQ hPQ hP2 B A hB
          (isSpectrum_swap h) (h.1.symm ▸ hAe) hBm hPmiss hQmiss hPlow hQlow hRlow).symm
    · exact Or.inl (tiles_both_singleton_two_even_one_nonzero_two hP hQ hPQ hP2 A B hA h
        hAe hAm hPmiss hQmiss hPlow hQlow hRlow)
  · exact Or.inl (tiles_both_singleton_two_odd_size hP hQ hPQ hP2 A B hA h hAe
      hPmiss hQmiss hPlow hQlow hRlow hPc hQc)
/-- Every remaining singleton-two case is balanced or an even
nondivisor of bounded multiplier, with four fixed Fourier zeros. -/
theorem singleton_two_tiles_or_even_radical_residual {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPmiss : SingletonTwoLowerSpectralToTiles (Q^2*2))
    (hQmiss : SingletonTwoLowerSpectralToTiles (P^2*2))
    (hPlow : SingletonTwoLowerSpectralToTiles (P*Q^2*2))
    (hQlow : SingletonTwoLowerSpectralToTiles (P^2*Q*2))
    (hRlow : SingletonTwoLowerSpectralToTiles (P^2*Q^2))
    (hPc : SingletonTwoLowerCommonComplement (P*Q^2*2))
    (hQc : SingletonTwoLowerCommonComplement (P^2*Q*2)) :
    (Tiles _ A ∧ Tiles _ B) ∨
      (∃ k : ℕ, 0 < k ∧ k < P ∧ A.card = P*Q*2*k ∧
        (cyclotomic 2 ℤ ∣ maskPolynomial A) ∧
        (cyclotomic 2 ℤ ∣ maskPolynomial B) ∧
        (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) ∧
        (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)) := by
  have hQ2 := hP2.trans hPQ
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  rcases singleton_two_tiles_or_both_top_and_two_zero hP hQ hPQ hP2 A B hA h
    hPmiss hQmiss hPlow hQlow hRlow hPc hQc with hT | ⟨hA2,hB2,hAt,hBt⟩
  · exact Or.inl hT
  have hev : 2 ∣ A.card := prime_dvd_card_of_pure_cyclotomic_mode (j := 0)
    Nat.prime_two A (by simpa using hA2)
  by_cases hp : P ∣ A.card
  · by_cases hq : Q ∣ A.card
    · rcases small_cardinality_reduction hP hQ Nat.prime_two hPQ hP2.ne' hQ2.ne'
        A B hA h hp hq hev with hTA | ⟨k,hk,hkP,hAk⟩
      · rcases small_cardinality_reduction hP hQ Nat.prime_two hPQ hP2.ne' hQ2.ne'
          B A hB (isSpectrum_swap h) (h.1.symm ▸ hp) (h.1.symm ▸ hq) (h.1.symm ▸ hev) with
          hTB | ⟨k,hk,hkP,hBk⟩
        · exact Or.inl ⟨hTA,hTB⟩
        · exact Or.inr ⟨k,hk,hkP,h.1.symm.trans hBk,hA2,hB2,hAt,hBt⟩
      · exact Or.inr ⟨k,hk,hkP,hAk,hA2,hB2,hAt,hBt⟩
    · have hc : (Q*Q).Coprime (P^2*2) := by
        rw [← pow_two]
        exact (Nat.coprime_pow_primes 2 2 hQ hP hPQ.ne.symm).mul_right
          (by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hQ Nat.prime_two hQ2.ne')
      exact Or.inl (tiles_both_of_missing_odd_square_of_eq hQ hQ2 hc
        (by ring) A B hA h hq hQmiss)
  · have hc : (P*P).Coprime (Q^2*2) := by
      rw [← pow_two]
      exact (Nat.coprime_pow_primes 2 2 hP hQ hPQ.ne).mul_right
        (by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hP Nat.prime_two hP2.ne')
    exact Or.inl (tiles_both_of_missing_odd_square_of_eq hP hP2 hc
      (by ring) A B hA h hp hPmiss)

/-- The generic large both-top-zero exclusion removes every remaining
even nondivisor at singleton two, irrespective of its pure odd modes. -/
theorem singleton_two_tiles_or_even_balanced_residual {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPmiss : SingletonTwoLowerSpectralToTiles (Q^2*2))
    (hQmiss : SingletonTwoLowerSpectralToTiles (P^2*2))
    (hPlow : SingletonTwoLowerSpectralToTiles (P*Q^2*2))
    (hQlow : SingletonTwoLowerSpectralToTiles (P^2*Q*2))
    (hRlow : SingletonTwoLowerSpectralToTiles (P^2*Q^2))
    (hPc : SingletonTwoLowerCommonComplement (P*Q^2*2))
    (hQc : SingletonTwoLowerCommonComplement (P^2*Q*2)) :
    (Tiles _ A ∧ Tiles _ B) ∨
      (A.card = P*Q*2 ∧ (cyclotomic 2 ℤ ∣ maskPolynomial A) ∧
       (cyclotomic 2 ℤ ∣ maskPolynomial B) ∧
       (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) ∧
       (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)) := by
  have hQ2 := hP2.trans hPQ
  rcases singleton_two_tiles_or_even_radical_residual hP hQ hPQ hP2 A B hA h
    hPmiss hQmiss hPlow hQlow hRlow hPc hQc with hT | ⟨k,hk,hkP,hcard,hA2,hB2,hAt,hBt⟩
  · exact Or.inl hT
  by_cases hk1 : k = 1
  · exact Or.inr ⟨by simpa only [hk1,mul_one] using hcard,hA2,hB2,hAt,hBt⟩
  have hk1' : 1 < k := by omega
  have hcp := (Nat.coprime_primes hP hQ).mpr hPQ.ne
  have hcp2 := (Nat.coprime_primes hP Nat.prime_two).mpr hP2.ne'
  have hcq2 := (Nat.coprime_primes hQ Nat.prime_two).mpr hQ2.ne'
  have hckP := hP.coprime_iff_not_dvd.mpr (fun he => hkP.not_ge (Nat.le_of_dvd hk he))
  have hckQ := hQ.coprime_iff_not_dvd.mpr
    (fun he => (hkP.trans hPQ).not_ge (Nat.le_of_dvd hk he))
  have hPval : ¬P^2 ∣ A.card := by
    rw [hcard,pow_two,show P*Q*2*k = P*(Q*2*k) by ring]
    intro hd
    exact hP.coprime_iff_not_dvd.mp ((hcp.mul_right hcp2).mul_right hckP)
      (Nat.dvd_of_mul_dvd_mul_left hP.pos hd)
  have hQval : ¬Q^2 ∣ A.card := by
    rw [hcard,pow_two,show P*Q*2*k = Q*(P*2*k) by ring]
    intro hd
    exact hQ.coprime_iff_not_dvd.mp ((hcp.symm.mul_right hcq2).mul_right hckQ)
      (Nat.dvd_of_mul_dvd_mul_left hQ.pos hd)
  have hl : P*Q*2 < A.card := by
    rw [hcard]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hk1'
      (Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) (by decide : 0 < 2))
  exact (not_large_both_top_zero_without_square hP hQ Nat.prime_two hPQ.ne hP2.ne' hQ2.ne'
    A B h hPval hQval hl hAt hBt hPlow hQlow).elim

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_tiles_or_both_top_and_two_zero
#print axioms FugledeP2Q2R.singleton_two_tiles_or_even_radical_residual
#print axioms FugledeP2Q2R.singleton_two_tiles_or_even_balanced_residual
