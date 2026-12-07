module
public import OddBalancedBothTopOneSingletonDoubleZero
public import OddBalancedBothTopOneSingletonDoubleNonzero

public section
open Polynomial
namespace FugledeP2Q2R

/-- At balanced cardinality, two primitive zeros and at least one
nonzero singleton pure mode suffice for the forward implication. -/
theorem tiles_both_odd_balanced_two_tops_with_nonzero_singleton
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPodd : 2 < P) (hRodd : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hRB : (¬cyclotomic R ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic R ℤ ∣ maskPolynomial B))
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  have go (C D : Finset (ZMod (P^2*Q^2*R))) (hCD : IsSpectrum _ C D)
      (hc : C.card = P*Q*R)
      (htC : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial C)
      (htD : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial D)
      (hcR : ¬cyclotomic R ℤ ∣ maskPolynomial C) :
      Tiles _ C ∧ Tiles _ D := by
    classical
    by_cases hcm : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial C
    · exact tiles_both_balanced_both_primitive_zero_nonzero_singleton_and_double_zero
        hP hQ hR hPQ hPR hQR hRodd C D hCD hc htC htD hcR hcm
          hPlow.spectralTile hQlow.spectralTile hPlow.commonComplement hQlow.commonComplement
    · exact tiles_both_odd_balanced_two_tops_of_nonzero_singleton_and_double_square
        hP hQ hR hPQ hPR hQR hPodd hRodd C D hCD hc htC htD hcR hcm hPlow hQlow hRlow
  rcases hRB with ha | hb
  · exact go A B h hs hAt hBt ha
  · exact (go B A (isSpectrum_swap h) (h.1.trans hs) hBt hAt hb).symm
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_odd_balanced_two_tops_with_nonzero_singleton
