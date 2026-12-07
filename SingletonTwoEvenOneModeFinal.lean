module
public import SingletonTwoEvenOneModeRouter
public import SingletonTwoPeriodOwnMode
public import SingletonTwoBalancedDoubleNonzero

public section
open Polynomial
namespace FugledeP2Q2R

/-- Entire even branch at singleton two with A's order-two mode nonzero.
The nonplanar balanced residual is impossible by the explicit CRT
complement and the ensuing actual half-period. -/
theorem tiles_both_singleton_two_even_one_nonzero_two {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hev : 2 ∣ A.card) (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hPmiss : SingletonTwoLowerSpectralToTiles (Q^2*2))
    (hQmiss : SingletonTwoLowerSpectralToTiles (P^2*2))
    (hPlow : SingletonTwoLowerSpectralToTiles (P*Q^2*2))
    (hQlow : SingletonTwoLowerSpectralToTiles (P^2*Q*2))
    (hRlow : SingletonTwoLowerSpectralToTiles (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  have hQ2 := hP2.trans hPQ
  rcases singleton_two_even_one_nonzero_two_tiles_or_double_square hP hQ hPQ hP2 A B hA h hev hA2
    hPmiss hQmiss hPlow hQlow hRlow with hT | ⟨hs,hAt,hBt,_,hAs⟩
  · exact hT
  rcases singleton_two_even_balanced_tiles_or_mixed_with_square_nonzero hP hQ hPQ.ne hP2 hQ2
    A B h hs hBt hA2 with hT | ⟨hm,hAp,hAq⟩
  · exact hT
  have hBP := (singleton_two_balanced_double_nonzero_forces_partner_squares
    hP hQ hPQ.ne hP2.ne' hQ2.ne' A B h hs hAp hAq hAs).1
  exact (singleton_two_mixed_balanced_prime_square_zero_contradiction
    hP hQ hPQ hP2 A B h hs hAt hA2 hm hBP).elim
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_singleton_two_even_one_nonzero_two
