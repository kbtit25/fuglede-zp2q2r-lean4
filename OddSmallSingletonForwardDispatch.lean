module
public import BalancedBothTopSmallSingleton
public import OddCoordinatesDispatch
public import LoneTopTetraPeriodic

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- With all primes odd and the singleton below the larger squared prime,
only the balanced nonplanar lone-top case where that side has both pure
square-coordinate low zeros remains after the explicit lower inputs. -/
theorem odd_small_singleton_tiles_or_balanced_lone_top_all_square_lows
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hRQ : R < Q)
    (hPodd : 3 ≤ P) (hRodd : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPmiss : ∀ C : Finset (ZMod (Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQmiss : ∀ C : Finset (ZMod (P^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∨ (A.card = P*Q*R ∧
      NoCoordPlane (lowTriple P Q R '' (↑A : Set _)) ∧
      NoCoordPlane (lowTriple P Q R '' (↑B : Set _)) ∧
      (((¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
        (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) ∧
        (cyclotomic P ℤ ∣ maskPolynomial A) ∧ (cyclotomic Q ℤ ∣ maskPolynomial A)) ∨
      ((¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) ∧
        (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
        (cyclotomic P ℤ ∣ maskPolynomial B) ∧ (cyclotomic Q ℤ ∣ maskPolynomial B)))) := by
  classical
  have hQR := hRQ.ne.symm
  have hQodd := hPodd.trans hPQ.le
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  rcases odd_spectral_tiles_or_balanced hP hQ hR hPodd hRodd hPQ hPR hQR A B hA h
    hPmiss hQmiss hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile with hT | hs
  · exact Or.inl hT
  by_cases hAp : NoCoordPlane (lowTriple P Q R '' (↑A : Set _))
  · by_cases hBp : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))
    · by_cases hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A
      · by_cases hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B
        · exact Or.inl (tiles_both_balanced_both_top_small_singleton hP hQ hR hPQ hPR hRQ hPodd
            A B h hs hAt hBt hPlow hQlow hRlow).1
        · by_cases hmissing : (¬cyclotomic P ℤ ∣ maskPolynomial B) ∨
              (¬cyclotomic Q ℤ ∣ maskPolynomial B)
          · exact Or.inl (tiles_both_balanced_lone_top_missing_a_pure_square_low hP hQ hR
              hPodd hQodd hRodd hPQ.ne hPR hQR B A (isSpectrum_swap h) (h.1.trans hs)
              hBt hAt hmissing hAp hPlow hQlow).2
          · push Not at hmissing
            exact Or.inr ⟨hs,hAp,hBp,Or.inr ⟨hBt,hAt,hmissing.1,hmissing.2⟩⟩
      · have hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B := by
          rcases full_mode_or_low_plane hP hQ hR hPQ.ne hPR hQR A B h hA with ha | hb | ha | hb
          · exact (hAt ha).elim
          · exact hb
          · exact (ha hAp).elim
          · exact (hb hBp).elim
        by_cases hmissing : (¬cyclotomic P ℤ ∣ maskPolynomial A) ∨
            (¬cyclotomic Q ℤ ∣ maskPolynomial A)
        · exact Or.inl (tiles_both_balanced_lone_top_missing_a_pure_square_low hP hQ hR
            hPodd hQodd hRodd hPQ.ne hPR hQR A B h hs hAt hBt hmissing hBp hPlow hQlow).1
        · push Not at hmissing
          exact Or.inr ⟨hs,hAp,hBp,Or.inl ⟨hAt,hBt,hmissing.1,hmissing.2⟩⟩
    · exact Or.inl (tiles_both_of_one_low_plane hP hQ hR A B hA h hBp
        hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile).1
  · exact Or.inl (tiles_both_of_one_low_plane hP hQ hR B A hB (isSpectrum_swap h) hAp
      hPlow.spectralTile hQlow.spectralTile hRlow.spectralTile).2

end FugledeP2Q2R

#print axioms FugledeP2Q2R.odd_small_singleton_tiles_or_balanced_lone_top_all_square_lows
