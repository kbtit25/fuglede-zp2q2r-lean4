module

public import BalancedGridEnumeration
public import BalancedGridMass
public import LowDigitTiling
public import LowPlaneClosure

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- Ordered odd balanced signature with a missing primitive mode in A, all
three pure low zeros in A, and no singleton zero in B: a proper-coset-free
B would have a binary rectangular projected A-cell of impossible mass. -/
theorem balanced_missing_top_pure_lows_incompatible_with_missing_partner_singleton
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hNoPlane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hSingle : ¬ cyclotomic R ℤ ∣ maskPolynomial B) : False := by
  have hbcard : B.card = P*Q*R := h.1.trans hs
  have hB : B.Nonempty := Finset.card_pos.mp
    (hbcard.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have huniq := quotient_unique_balanced_missing_top_of_pure_low_modes
    hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hR0 hTop hNoPlane
  obtain ⟨a,u,v,hu,hv,hm⟩ := exists_balanced_canonical_grid_mass
    hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne A _ huniq 0 0
  exact incompatible_with_balanced_grid_mass hP hQ hR (hPQ.trans hQR).ne hQR.ne
    A B h hB hTop hNoPlane hSingle a u v hu hv hm

/-- The reducible alternative completes this odd balanced spectral-pair
signature after supplying only the three named lower-group implications. -/
theorem tiles_both_ordered_odd_balanced_missing_top_and_partner_singleton
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hSingle : ¬ cyclotomic R ℤ ∣ maskPolynomial B)
    (hPsmall : ∀ S : Finset (ZMod (P*Q^2*R)), S.Nonempty → Spectral _ S → Tiles _ S)
    (hQsmall : ∀ S : Finset (ZMod (P^2*Q*R)), S.Nonempty → Spectral _ S → Tiles _ S)
    (hRsmall : ∀ S : Finset (ZMod (P^2*Q^2)), S.Nonempty → Spectral _ S → Tiles _ S) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  classical
  by_cases hp : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))
  · exact (balanced_missing_top_pure_lows_incompatible_with_missing_partner_singleton
      hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hR0 hTop hp hSingle).elim
  · have hA : A.Nonempty := Finset.card_pos.mp
      (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
    exact tiles_both_of_one_low_plane hP hQ hR A B hA h hp hPsmall hQsmall hRsmall

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_missing_top_pure_lows_incompatible_with_missing_partner_singleton

#print axioms FugledeP2Q2R.tiles_both_ordered_odd_balanced_missing_top_and_partner_singleton
