module
public import OddSmallSingletonForwardDispatch
public import OddBalancedSmallSingletonLoneTop

public section
namespace FugledeP2Q2R

/-- The full forward implication in the all-odd case with the singleton
below the larger squared prime, relative to the stated smaller results. -/
theorem tiles_of_spectrum_odd_small_singleton {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hRQ : R < Q)
    (hPodd : 3 ≤ P) (hRodd : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPmiss : ∀ C : Finset (ZMod (Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQmiss : ∀ C : Finset (ZMod (P^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) : Tiles _ A := by
  rcases odd_small_singleton_tiles_or_balanced_lone_top_all_square_lows hP hQ hR hPQ hPR hRQ
    hPodd hRodd A B hA h hPmiss hQmiss hPlow hQlow hRlow with hT | ⟨hs,_,_,hmode⟩
  · exact hT
  rcases hmode with ⟨ha,_,hp,hq⟩ | ⟨hb,_,hp,hq⟩
  · exact (tiles_both_balanced_small_singleton_lone_top_low_zeros hP hQ hR hPQ.ne hPR hRQ
      A B h hs hp hq ha hPlow.spectralTile hQlow.spectralTile).1
  · exact (tiles_both_balanced_small_singleton_lone_top_low_zeros hP hQ hR hPQ.ne hPR hRQ
      B A (isSpectrum_swap h) (h.1.trans hs) hp hq hb hPlow.spectralTile hQlow.spectralTile).2
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_of_spectrum_odd_small_singleton
