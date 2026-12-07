module
public import OddLargestSingletonLoneTopNonzero
public import OddBalancedLargestSingletonZeroSide
public import LoneTopTetraPeriodic

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- Complete balanced lone-top branch when all primes are odd and the
singleton prime is largest. Only the stated lower inputs are used. -/
theorem tiles_both_odd_largest_singleton_lone_top {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAt : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸
    Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hPR := (hPQ.trans hQR).ne
  by_cases hBp : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))
  · by_cases hm : (¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A)
    · exact tiles_both_balanced_lone_top_missing_a_pure_square_low hP hQ hR hP3
        (hP3.trans hPQ.le) (hP3.trans (hPQ.trans hQR).le) hPQ.ne hPR hQR.ne
          A B h hs hAt hBt hm hBp hPlow hQlow
    · by_cases hAR : cyclotomic R ℤ ∣ maskPolynomial A
      · push Not at hm
        exact tiles_both_ordered_odd_balanced_missing_top_and_all_pure_lows hP hQ hR hP3 hPQ hQR
          A B h hs hm.1 hm.2 hAR hAt hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile
      · exact tiles_both_odd_largest_singleton_lone_top_nonzero_singleton hP hQ hR hP3 hPQ hQR
          A B h hs hAt hBt hAR hBp hPlow hQlow
  · exact tiles_both_of_one_low_plane hP hQ hR A B hA h hBp
      hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_odd_largest_singleton_lone_top
