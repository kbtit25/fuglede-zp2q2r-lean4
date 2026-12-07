module
public import SingletonTwoOddFinal
public import SingletonTwoCoprimeOneMode
public import SingletonTwoEvenDoubleZero

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- All even singleton-two cases with a nonzero order-two mode on A
reduce to the balanced double-square nonzero case, where the spectrum
B vanishes at order two. -/
theorem singleton_two_even_one_nonzero_two_tiles_or_double_square {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hev : 2 ∣ A.card) (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hPmiss : SingletonTwoLowerSpectralToTiles (Q^2*2))
    (hQmiss : SingletonTwoLowerSpectralToTiles (P^2*2))
    (hPlow : SingletonTwoLowerSpectralToTiles (P*Q^2*2))
    (hQlow : SingletonTwoLowerSpectralToTiles (P^2*Q*2))
    (hRlow : SingletonTwoLowerSpectralToTiles (P^2*Q^2)) :
    (Tiles _ A ∧ Tiles _ B) ∨
      (A.card = P*Q*2 ∧ cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A ∧
       cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B ∧
       cyclotomic 2 ℤ ∣ maskPolynomial B ∧
       ¬ cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) := by
  have hQ2 := hP2.trans hPQ
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hp : P ∣ A.card
  · by_cases hq : Q ∣ A.card
    · have hsize : (Tiles _ A ∧ Tiles _ B) ∨
          ∃ u : ℕ, 0 < u ∧ u < P ∧ A.card = P*Q*2*u := by
        rcases small_cardinality_reduction hP hQ Nat.prime_two hPQ hP2.ne' hQ2.ne'
          A B hA h hp hq hev with hTA | ⟨u,hu,huP,hAu⟩
        · rcases small_cardinality_reduction hP hQ Nat.prime_two hPQ hP2.ne' hQ2.ne'
            B A hB (isSpectrum_swap h) (h.1.symm ▸ hp) (h.1.symm ▸ hq) (h.1.symm ▸ hev) with
            hTB | ⟨u,hu,huP,hBu⟩
          · exact Or.inl ⟨hTA,hTB⟩
          · exact Or.inr ⟨u,hu,huP,h.1.symm.trans hBu⟩
        · exact Or.inr ⟨u,hu,huP,hAu⟩
      rcases hsize with hT | ⟨u,hu,huP,hAu⟩
      · exact Or.inl hT
      by_cases hu1 : u = 1
      · have hs : A.card = P*Q*2 := by rw [hAu,hu1,mul_one]
        by_cases hAp : NoCoordPlane (lowTriple P Q 2 '' (↑A : Set _))
        · by_cases hBp : NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _))
          · obtain ⟨hAt,hBt⟩ := singleton_two_both_top_zero_of_nonplanar hP hQ hP2.ne' hQ2.ne'
              A B h hAp hBp
            by_cases hB2 : cyclotomic 2 ℤ ∣ maskPolynomial B
            · by_cases hAd : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A
              · exact Or.inl (tiles_both_singleton_two_even_balanced_of_double_zero hP hQ hPQ.ne hP2 hQ2
                  A B h hs hAt hBt hA2 hAd)
              · exact Or.inr ⟨hs,hAt,hBt,hB2,hAd⟩
            · exact Or.inl (tiles_both_singleton_two_even_balanced_both_tops_and_missing_two
                hP hQ hPQ.ne hP2 hQ2 A B h hs hAt hBt hA2 hB2)
          · exact Or.inl (tiles_both_of_one_low_plane hP hQ Nat.prime_two
              A B hA h hBp hPlow hQlow hRlow)
        · exact Or.inl (tiles_both_of_one_low_plane hP hQ Nat.prime_two
            B A hB (isSpectrum_swap h) hAp hPlow hQlow hRlow).symm
      · have hucP : P.Coprime u := hP.coprime_iff_not_dvd.mpr
          (fun hd => huP.not_ge (Nat.le_of_dvd hu hd))
        have hucQ : Q.Coprime u := hQ.coprime_iff_not_dvd.mpr
          (fun hd => (huP.trans hPQ).not_ge (Nat.le_of_dvd hu hd))
        have h2P := (Nat.coprime_primes hP Nat.prime_two).mpr hP2.ne'
        have h2Q := (Nat.coprime_primes hQ Nat.prime_two).mpr hQ2.ne'
        have hs : A.card = P*Q*(2*u) := by rw [hAu,mul_assoc]
        exact (no_singleton_two_coprime_excess_of_one_nonzero_two_mode hP hQ hPQ hP2
          A B h hs (by omega) (h2P.mul_right hucP) (h2Q.mul_right hucQ)
          hA2 hPlow hQlow hRlow).elim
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
end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_even_one_nonzero_two_tiles_or_double_square
