module
public import BalancedLowZerosSmallSingleton
public import OddBalancedCrossedTiles
public import OddBalancedSameLow
public import SingletonPeriodicModes

public section
open Polynomial
namespace FugledeP2Q2R

/-- Both primitive zeros at the balanced size when the singleton
is not largest and the squared primes are odd. -/
theorem tiles_both_balanced_both_top_small_singleton {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hRQ : R < Q) (hPodd : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  let n := P^2*Q^2*R
  have hQodd := hPodd.trans hPQ
  have hQR : Q ≠ R := hRQ.ne.symm
  have hAn : A.Nonempty := Finset.card_pos.mp (hs.symm ▸
    Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hBn : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hAn)
  have hsB := h.1.trans hs
  have hPper (C D : Finset (ZMod n)) (hC : C.Nonempty) (hCD : IsSpectrum _ C D)
      (hp : ∀ x ∈ C, ∀ t : ZMod n, P • t = 0 → x+t ∈ C) :
      Tiles _ C ∧ Tiles _ D :=
    tiles_both_of_torsion_closure_of_eq hP.pos
      (show n = (P*Q^2*R)*P by dsimp [n]; ring) C D hC hCD hp
      hPlow.spectralTile hPlow.commonComplement
  have hQper (C D : Finset (ZMod n)) (hC : C.Nonempty) (hCD : IsSpectrum _ C D)
      (hq : ∀ x ∈ C, ∀ t : ZMod n, Q • t = 0 → x+t ∈ C) :
      Tiles _ C ∧ Tiles _ D :=
    tiles_both_of_torsion_closure_of_eq hQ.pos
      (show n = (P^2*Q*R)*Q by dsimp [n]; ring) C D hC hCD hq
      hQlow.spectralTile hQlow.commonComplement
  have hRper (C D : Finset (ZMod n)) (hC : C.Nonempty) (hCD : IsSpectrum _ C D)
      (hr : ∀ x ∈ C, ∀ t : ZMod n, R • t = 0 → x+t ∈ C) :
      Tiles _ C ∧ Tiles _ D :=
    tiles_both_of_torsion_closure_of_eq hR.pos rfl C D hC hCD hr
      hRlow.spectralTile hRlow.commonComplement
  have crossed (C D : Finset (ZMod n)) (hC : C.Nonempty) (hD : D.Nonempty)
      (hCD : IsSpectrum _ C D) (hc : C.card = P*Q*R)
      (htC : cyclotomic n ℤ ∣ maskPolynomial C) (htD : cyclotomic n ℤ ∣ maskPolynomial D)
      (hmP : ¬cyclotomic P ℤ ∣ maskPolynomial C)
      (hmQ : ¬cyclotomic Q ℤ ∣ maskPolynomial D) :
      Tiles _ C ∧ Tiles _ D := by
    rcases odd_crossed_periodic_or_tiles_both hP hQ hR hPodd hQodd hPQ.ne hPR hQR
      (hRQ.trans_le (le_max_right _ _)) C D hCD hc htC htD hmP hmQ with
      hp | hr | hq | hr | hT
    · exact hPper C D hC hCD hp
    · exact hRper C D hC hCD hr
    · exact (hQper D C hD (isSpectrum_swap hCD) hq).symm
    · exact (hRper D C hD (isSpectrum_swap hCD) hr).symm
    · exact hT
  by_cases hAP : cyclotomic P ℤ ∣ maskPolynomial A
  · by_cases hAQ : cyclotomic Q ℤ ∣ maskPolynomial A
    · exact tiles_both_balanced_small_singleton_low_odd_zeros_and_top hP hQ hR hPQ hPR hRQ
        A B h hs hAP hAQ hAt hRlow.spectralTile
    · by_cases hBP : cyclotomic P ℤ ∣ maskPolynomial B
      · by_cases hBQ : cyclotomic Q ℤ ∣ maskPolynomial B
        · exact (tiles_both_balanced_small_singleton_low_odd_zeros_and_top hP hQ hR hPQ hPR hRQ
            B A (isSpectrum_swap h) hsB hBP hBQ hBt hRlow.spectralTile).symm
        · exact tiles_both_balanced_same_missing_large hP hQ hR hPQ hPR hQR hQodd
            A B h hs hAP hAQ hBQ hBt hPlow hRlow hQlow.spectralTile
      · exact (crossed B A hBn hAn (isSpectrum_swap h) hsB hBt hAt hBP hAQ).symm
  · by_cases hBQ : cyclotomic Q ℤ ∣ maskPolynomial B
    · exact tiles_both_balanced_same_small_missing_low hP hQ hR hPQ hQR hPodd
        A B h hs hAP hBQ hBt hRlow
    · exact crossed A B hAn hBn h hs hAt hBt hAP hBQ
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_balanced_both_top_small_singleton
