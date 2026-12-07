module

public import BothFullPeriodicClosure
public import BothFullCharProjection

public section

open Polynomial

namespace FugledeP2Q2R

/-- Large size, with both pure squared-prime low signatures and at least
one singleton zero: this whole branch reaches bilateral tiling via the
exact P²QR quotient. The two lower-order inputs are kept explicit. -/
theorem tiles_both_large_of_both_top_and_one_singleton_zero {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card)
    (hAtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hAlowP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hAlowQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hBlowP : cyclotomic P ℤ ∣ maskPolynomial B)
    (hBlowQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hOne : (cyclotomic R ℤ ∣ maskPolynomial A) ∨ (cyclotomic R ℤ ∣ maskPolynomial B))
    (hlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hcommon : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (P^2*Q*R)), ∀ S : Finset (ZMod (P^2*Q*R)),
        IsSpectrum _ S C → ∀ x : ZMod (P^2*Q*R),
          ∃! p : ZMod (P^2*Q*R) × ZMod (P^2*Q*R), p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles (P ^ 2 * Q ^ 2 * R) A ∧ Tiles (P ^ 2 * Q ^ 2 * R) B := by
  let n := P ^ 2 * Q ^ 2 * R
  have hd : Q ∣ n := dvd_trans (dvd_pow_self Q (by decide))
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
  have hA : A.Nonempty := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hlarge)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have periodicCase (S T : Finset (ZMod n)) (hS : S.Nonempty) (hst : IsSpectrum n S T)
      (hper : ∀ x ∈ S, x + ((n / Q : ℕ) : ZMod n) ∈ S) :
      Tiles n S ∧ Tiles n T :=
    tiles_both_of_torsion_closure_of_eq hQ.pos (show n = (P^2*Q*R)*Q by dsimp [n]; ring)
      S T hS hst (torsion_closure_of_cofactor_step hd hQ.pos S hper) hlower hcommon
  have per : (∀ a ∈ A, a + ((n / Q : ℕ) : ZMod n) ∈ A) ∨
      (∀ b ∈ B, b + ((n / Q : ℕ) : ZMod n) ∈ B) := by
    rcases hOne with hr | hr
    · exact (Q_periodic_side_of_both_top_zero_with_singleton_zero hP hQ hR hPQ hPR hQR
        B A (isSpectrum_swap h) (h.1.symm ▸ hPval) (h.1.symm ▸ hQval)
        (h.1.symm ▸ hlarge) hBtop hAtop hBlowP hBlowQ hAlowP hAlowQ hr).symm
    · exact Q_periodic_side_of_both_top_zero_with_singleton_zero hP hQ hR hPQ hPR hQR
        A B h hPval hQval hlarge hAtop hBtop hAlowP hAlowQ hBlowP hBlowQ hr
  exact per.elim (periodicCase A B hA h)
    (fun hper => (periodicCase B A hB (isSpectrum_swap h) hper).symm)

/-- Exact smaller-order inputs for the periodic descent used in this case
split, keeping tiling and uniform choice of complement distinct. -/
structure PeriodicDescentInputs (m : ℕ) : Prop where
  spectralTile : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C → Tiles m C
  commonComplement : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C →
    ∃ T : Finset (ZMod m), ∀ S : Finset (ZMod m), IsSpectrum m S C →
      ∀ x : ZMod m, ∃! p : ZMod m × ZMod m, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2 = x

/-- Large both-top-zero with at least one singleton zero. No extra P/Q
low-mode zero hypothesis is needed: nonzero low modes force a period. -/
theorem tiles_both_large_top_zero_of_one_singleton_zero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hPval : ¬P^2 ∣ A.card) (hQval : ¬Q^2 ∣ A.card)
    (hlarge : P*Q*R < A.card)
    (hAtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hOne : (cyclotomic R ℤ ∣ maskPolynomial A) ∨ (cyclotomic R ℤ ∣ maskPolynomial B))
    (hPlower : PeriodicDescentInputs (P*Q^2*R))
    (hQlower : PeriodicDescentInputs (P^2*Q*R)) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  let n := P^2*Q^2*R
  have hA : A.Nonempty := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hlarge)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have hdP : P ∣ n := dvd_trans (dvd_pow_self P (by decide))
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
  have hdQ : Q ∣ n := dvd_trans (dvd_pow_self Q (by decide))
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
  have lift {d m : ℕ} (hd : d ∣ n) (hpos : 0 < d) (he : n = m*d)
      (hsmall : PeriodicDescentInputs m)
      (C D : Finset (ZMod n)) (hc : C.Nonempty) (hCD : IsSpectrum n C D)
      (hper : ∀ x ∈ C, x + ((n/d : ℕ) : ZMod n) ∈ C) : Tiles n C ∧ Tiles n D :=
    tiles_both_of_torsion_closure_of_eq hpos he C D hc hCD
      (torsion_closure_of_cofactor_step hd hpos C hper) hsmall.spectralTile hsmall.commonComplement
  have eP : n = (P*Q^2*R)*P := by dsimp [n]; ring
  have eQ : n = (P^2*Q*R)*Q := by dsimp [n]; ring
  rcases both_top_zero_large_card_periodic_or_low_modes hP hQ hR hPQ hPR hQR
    A B h hPval hQval hlarge hAtop hBtop with ha | ha | hb | hb | ⟨haP,haQ,hbP,hbQ⟩
  · exact lift hdP hP.pos eP hPlower A B hA h ha
  · exact lift hdQ hQ.pos eQ hQlower A B hA h ha
  · exact (lift hdP hP.pos eP hPlower B A hB (isSpectrum_swap h) hb).symm
  · exact (lift hdQ hQ.pos eQ hQlower B A hB (isSpectrum_swap h) hb).symm
  · exact tiles_both_large_of_both_top_and_one_singleton_zero hP hQ hR hPQ hPR hQR
      A B h hPval hQval hlarge hAtop hBtop haP haQ hbP hbQ hOne
      hQlower.spectralTile hQlower.commonComplement

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_large_of_both_top_and_one_singleton_zero

#print axioms FugledeP2Q2R.tiles_both_large_top_zero_of_one_singleton_zero
