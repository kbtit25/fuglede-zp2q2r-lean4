module
public import OddCoordinatesDispatch
public import OddLargestSingletonLoneTop
public import OddBalancedBothTopOneSingleton
public import OddBalancedSameLow
public import BalancedBothTopPure

public section
open Polynomial
namespace FugledeP2Q2R

/-- With the singleton largest and all primes odd, the only residue of
this forward dispatcher is the crossed balanced case with both singleton
and both primitive modes zero. -/
theorem odd_largest_singleton_tiles_or_balanced_crossed
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPmiss : ∀ C : Finset (ZMod (Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQmiss : ∀ C : Finset (ZMod (P^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∨ (A.card = P*Q*R ∧
      (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) ∧
      (cyclotomic R ℤ ∣ maskPolynomial A) ∧
      (cyclotomic R ℤ ∣ maskPolynomial B) ∧
      (((¬cyclotomic P ℤ ∣ maskPolynomial A) ∧ (¬cyclotomic Q ℤ ∣ maskPolynomial B)) ∨
       ((¬cyclotomic P ℤ ∣ maskPolynomial B) ∧ (¬cyclotomic Q ℤ ∣ maskPolynomial A)))) := by
  classical
  have hPR := (hPQ.trans hQR).ne
  have hQ3 := hP3.trans hPQ.le
  have hR3 := hQ3.trans hQR.le
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  rcases odd_spectral_tiles_or_balanced hP hQ hR hP3 hR3 hPQ hPR hQR.ne A B hA h
    hPmiss hQmiss hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile with hT | hs
  · exact Or.inl hT
  by_cases hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A
  · by_cases hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B
    · by_cases hRm : (¬cyclotomic R ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic R ℤ ∣ maskPolynomial B)
      · exact Or.inl (tiles_both_odd_balanced_two_tops_with_nonzero_singleton hP hQ hR hPQ.ne hPR hQR.ne
          hP3 hR3 A B h hs hAt hBt hRm hPlow hQlow hRlow).1
      · push Not at hRm
        have hRA := hRm.1
        have hRB := hRm.2
        by_cases hAP : cyclotomic P ℤ ∣ maskPolynomial A
        · by_cases hAQ : cyclotomic Q ℤ ∣ maskPolynomial A
          · exact Or.inl (tiles_both_balanced_pure_lows_and_top hP hQ hR hPQ hQR
              A B h hs hAP hAQ hRA hAt hRlow).1
          · by_cases hBP : cyclotomic P ℤ ∣ maskPolynomial B
            · by_cases hBQ : cyclotomic Q ℤ ∣ maskPolynomial B
              · exact Or.inl (tiles_both_balanced_pure_lows_and_top hP hQ hR hPQ hQR
                  B A (isSpectrum_swap h) (h.1.trans hs) hBP hBQ hRB hBt hRlow).2
              · exact Or.inl (tiles_both_balanced_same_missing_large hP hQ hR hPQ hPR hQR.ne hQ3
                  A B h hs hAP hAQ hBQ hBt hPlow hRlow hQlow.spectralTile).1
            · exact Or.inr ⟨hs,hAt,hBt,hRA,hRB,Or.inr ⟨hBP,hAQ⟩⟩
        · by_cases hBQ : cyclotomic Q ℤ ∣ maskPolynomial B
          · exact Or.inl (tiles_both_balanced_same_small_missing_low hP hQ hR hPQ hQR.ne hP3
              A B h hs hAP hBQ hBt hRlow).1
          · exact Or.inr ⟨hs,hAt,hBt,hRA,hRB,Or.inl ⟨hAP,hBQ⟩⟩
    · exact Or.inl (tiles_both_odd_largest_singleton_lone_top hP hQ hR hP3 hPQ hQR
        B A (isSpectrum_swap h) (h.1.trans hs) hBt hAt hPlow hQlow hRlow).2
  · by_cases hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B
    · exact Or.inl (tiles_both_odd_largest_singleton_lone_top hP hQ hR hP3 hPQ hQR
        A B h hs hAt hBt hPlow hQlow hRlow).1
    · rcases full_mode_or_low_plane hP hQ hR hPQ.ne hPR hQR.ne A B h hA with ha | hb | ha | hb
      · exact (hAt ha).elim
      · exact (hBt hb).elim
      · exact Or.inl (tiles_both_of_one_low_plane hP hQ hR B A hB (isSpectrum_swap h) ha
          hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile).2
      · exact Or.inl (tiles_both_of_one_low_plane hP hQ hR A B hA h hb
          hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile).1
end FugledeP2Q2R

#print axioms FugledeP2Q2R.odd_largest_singleton_tiles_or_balanced_crossed
