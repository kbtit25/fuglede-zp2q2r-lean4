module
public import EvenSquaredBalancedBothTopCrossed
public import EvenSquaredBalancedBoardSliceParity

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- The case of a missing order two on the first side and a vanishing
order Q on the second side, with both singleton and primitive zeros. -/
theorem tiles_both_even_squared_balanced_uniform_Q
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hAt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (h2A : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hBQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (lower : EvenSquaredForwardInputs Q R) : Tiles _ A ∧ Tiles _ B := by
  classical
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hQ.pos) hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have hBs := h.1.trans hs
  by_cases h2B : cyclotomic 2 ℤ ∣ maskPolynomial B
  · rcases hQR.lt_or_gt with hlt | hlt
    · exact (tiles_both_balanced_pure_lows_and_top Nat.prime_two hQ hR hQ2 hlt B A
        (isSpectrum_swap h) hBs h2B hBQ hBR hBt lower.periodR).symm
    · exact (tiles_both_balanced_small_singleton_low_odd_zeros_and_top Nat.prime_two hQ hR
        hQ2 hR2.ne hlt B A (isSpectrum_swap h) hBs h2B hBQ hBt lower.omitR).symm
  · let e := evenSquareCRTEq hQ hR hQ2.ne' hR2.ne' hQR
    by_cases hBB : EvenSquaredNondegenerateBoard e B
    · by_cases hAQR : cyclotomic (Q*R) ℤ ∣ maskPolynomial A
      · exact tiles_both_even_squared_crossed_of_board_and_QR_zero hQ hR hQ2.ne' hR2.ne' hQR
          A B h hs hAt hAR hAQR hBB lower.periodTwo
      · by_cases hBA : EvenSquaredNondegenerateBoard e A
        · exact tiles_both_even_squared_two_genuine_boards_of_nonzero_QR hQ hR hQ2 hR2 hQR
            A B h hs h2A hBt hAQR hBA hBB lower
        · obtain ⟨D,E,hDE,hu,hD,hE⟩ := even_square_no_genuine_board_periodic_split
            hQ hR hQ2.ne' hR2.ne' hQR B A (isSpectrum_swap h) hAt h2B hBA
          by_cases hnD : D.Nonempty
          · by_cases hnE : E.Nonempty
            · exfalso
              apply even_squared_board_impossible_of_even_joint_slices hQ hR hQ2 hR2 hQR
                A B h hBs h2A hBt hBQ hAQR hBB
              exact even_squared_balanced_joint_QR_slice_even_of_QR_periodic_split hQ hR hQR
                B A D E (isSpectrum_swap h) hBs hDE hu hnD hnE hD hE
            · have he : D = A := by rwa [Finset.not_nonempty_iff_eq_empty.mp hnE,Finset.union_empty] at hu
              exact tiles_both_of_torsion_closure_of_eq hQ.pos (by ring) A B hA h
                (he ▸ hD) lower.periodQ.spectralTile lower.periodQ.commonComplement
          · have he : E = A := by rwa [Finset.not_nonempty_iff_eq_empty.mp hnD,Finset.empty_union] at hu
            exact tiles_both_of_torsion_closure_of_eq hR.pos rfl A B hA h
              (he ▸ hE) lower.periodR.spectralTile lower.periodR.commonComplement
    · have hp := even_squared_balanced_uniform_Q_no_genuine_board_R_periodic hQ hR hQ2 hR2 hQR
        A B h hs h2A hBQ hBt hBB
      exact (tiles_both_of_torsion_closure_of_eq hR.pos rfl B A hB (isSpectrum_swap h)
        hp lower.periodR.spectralTile lower.periodR.commonComplement).symm

theorem tiles_both_even_squared_balanced_two_primitive_two_singleton_zeros
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hAt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (lower : EvenSquaredForwardInputs Q R) : Tiles _ A ∧ Tiles _ B := by
  classical
  have finish (C D : Finset (ZMod (2^2*Q^2*R))) (hCD : IsSpectrum _ C D)
      (hc : C.card = 2*Q*R) (hCt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial C)
      (hDt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial D)
      (hCR : cyclotomic R ℤ ∣ maskPolynomial C) (hDR : cyclotomic R ℤ ∣ maskPolynomial D)
      (h2C : ¬cyclotomic 2 ℤ ∣ maskPolynomial C) : Tiles _ C ∧ Tiles _ D := by
    by_cases hDQ : cyclotomic Q ℤ ∣ maskPolynomial D
    · exact tiles_both_even_squared_balanced_uniform_Q hQ hR hQ2 hR2 hQR C D hCD hc
        hCt hDt h2C hDQ hCR hDR lower
    · exact tiles_both_even_squared_balanced_crossed hQ hR hQ2.ne' hR2.ne' hQR
        C D hCD hc hCt hDt h2C hDQ hCR hDR lower.periodTwo lower.periodQ lower.periodR
  rcases tiles_both_even_squared_both_top_two_low_dispatch hQ hR hQ2 hR2 hQR A B h hs
    hAt hBt hAR hBR lower with ht | h2A | h2B
  · exact ht
  · exact finish A B h hs hAt hBt hAR hBR h2A
  · exact (finish B A (isSpectrum_swap h) (h.1.trans hs) hBt hAt hBR hAR h2B).symm

theorem tiles_of_even_squared_spectrum_forward
    {Q R : ℕ} (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A : Finset (ZMod (2^2*Q^2*R))) (hA : A.Nonempty) (h : Spectral _ A)
    (lower : EvenSquaredForwardInputs Q R) : Tiles _ A := by
  let : NeZero (2^2*Q^2*R) := ⟨mul_ne_zero (mul_ne_zero (by decide)
    (pow_ne_zero _ hQ.ne_zero)) hR.ne_zero⟩
  exact tiles_of_even_squared_spectrum_forward_with_continuations hQ hR hQ2 hR2 hQR A hA h lower
    ⟨fun C D hc hs ht hd cr dr =>
      (tiles_both_even_squared_balanced_two_primitive_two_singleton_zeros hQ hR hQ2 hR2 hQR
        C D hc hs ht hd cr dr lower).1⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_even_squared_balanced_uniform_Q
#print axioms FugledeP2Q2R.tiles_both_even_squared_balanced_two_primitive_two_singleton_zeros
#print axioms FugledeP2Q2R.tiles_of_even_squared_spectrum_forward
