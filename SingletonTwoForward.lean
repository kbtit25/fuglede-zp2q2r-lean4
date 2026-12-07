module
public import SingletonTwoOnlyDoubleTwoZero
public import SingletonTwoEvenBalancedBothTwoZero
public import SingletonTwoEvenBalancedAllLows

public section
open Polynomial
namespace FugledeP2Q2R

/-- The full forward singleton-two proof, for the actual cyclic group and
any nonempty spectral pair. The lower spectral-to-tiling and periodic
common-complement assertions are explicit and are not proved here. -/
theorem tiles_both_singleton_two_forward {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPmiss : SingletonTwoLowerSpectralToTiles (Q^2*2))
    (hQmiss : SingletonTwoLowerSpectralToTiles (P^2*2))
    (hPlow : PeriodicDescentInputs (P*Q^2*2))
    (hQlow : PeriodicDescentInputs (P^2*Q*2))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have hQ2 := hP2.trans hPQ
  rcases singleton_two_tiles_or_even_balanced_residual hP hQ hPQ hP2 A B hA h hPmiss hQmiss
    hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile hPlow.commonComplement
    hQlow.commonComplement with hT | ⟨hs,_,_,hAt,hBt⟩
  · exact hT
  by_cases hAA : (¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A)
  · by_cases hBB : (¬cyclotomic P ℤ ∣ maskPolynomial B) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial B)
    · exact singleton_two_even_balanced_two_top_odd_modes hP hQ hPQ hP2 A B h
        (hs.trans (by ring)) hAt hBt hAA hBB hRlow hQlow.spectralTile
    · push Not at hBB
      exact (tiles_both_singleton_two_balanced_low_odd_zeros_and_top hP hQ hPQ.ne
        hP2.ne' hQ2.ne' B A (isSpectrum_swap h) (h.1.trans hs) hBB.1 hBB.2
        hBt hRlow.spectralTile).symm
  · push Not at hAA
    exact tiles_both_singleton_two_balanced_low_odd_zeros_and_top hP hQ hPQ.ne
      hP2.ne' hQ2.ne' A B h hs hAA.1 hAA.2 hAt hRlow.spectralTile

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_singleton_two_forward
