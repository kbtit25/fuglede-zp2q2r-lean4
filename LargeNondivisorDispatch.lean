module

public import LargeNondivisorInterface
public import BothTopClosed
public import LoneTopLargePacking

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- For the large multiple-of-radical sizes, outside lower cosets the
only remaining signatures have one primitive zero and a missing pure
squared-prime low zero on the opposite member. -/
theorem lone_top_signature_of_large_multiple_without_squared_factors
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hR3 : 3 ≤ R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hPval : ¬P^2 ∣ A.card) (hQval : ¬Q^2 ∣ A.card)
    (hlarge : P*Q*R < A.card) (hm : P*Q*R ∣ A.card)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C) :
    ((¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) ∧
      ((¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A))) ∨
    ((¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) ∧
      (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
      ((¬cyclotomic P ℤ ∣ maskPolynomial B) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial B))) := by
  classical
  have hA : A.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hlarge)
  by_cases hAtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A
  · by_cases hBtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B
    · exact (not_large_both_top_zero_without_square hP hQ hR hPQ hPR hQR A B h hPval hQval
        hlarge hAtop hBtop hPlower hQlower).elim
    · exact Or.inr ⟨hBtop,hAtop,
        missing_low_square_prime_of_large_multiple_missing_top_no_plane hP hQ hR hR3 hPQ hPR hQR
          B A (isSpectrum_swap h) (h.1.symm ▸ hPval) (h.1.symm ▸ hQval) (h.1.symm ▸ hlarge)
          (h.1.symm ▸ hm) hBtop hNoA⟩
  · by_cases hBtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B
    · exact Or.inl ⟨hAtop,hBtop,
        missing_low_square_prime_of_large_multiple_missing_top_no_plane hP hQ hR hR3 hPQ hPR hQR
          A B h hPval hQval hlarge hm hAtop hNoB⟩
    · exact (not_both_top_missing_without_low_plane hP hQ hR hPQ hPR hQR
        A B h hA hAtop hBtop hNoA hNoB).elim

end FugledeP2Q2R

#print axioms FugledeP2Q2R.lone_top_signature_of_large_multiple_without_squared_factors
