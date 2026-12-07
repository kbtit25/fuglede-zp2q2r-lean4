module
public import EvenSquaredForwardSize
public import EvenSquaredOddBalancedComplete
public import EvenSquaredOddRPeriodicComplement
public import EvenSquaredLoneTopSmallSingleton
public import EvenSquaredLoneTopRoutes
public import EvenSquaredLargestSingletonCenter
public import EvenSquaredBalancedBothTopOneSingleton
public import OddBalancedSmallSingletonLoneTop
public import LoneTopTetraPeriodic

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

structure EvenSquaredForwardInputs (Q R : ℕ) : Prop where
  omitQ : ∀ C : Finset (ZMod (2^2*R)), C.Nonempty → Spectral _ C → Tiles _ C
  periodTwo : PeriodicDescentInputs (2*Q^2*R)
  periodQ : PeriodicDescentInputs (2^2*Q*R)
  periodR : PeriodicDescentInputs (2^2*Q^2)

abbrev EvenSquaredForwardInputs.omitR {Q R : ℕ} (lower : EvenSquaredForwardInputs Q R) :=
  lower.periodR.spectralTile

/-- In the even-squared lone-top family only the listed ordered
nonzero singleton residue still needs a continuation. -/
theorem tiles_both_even_squared_balanced_lone_top_or_nonzero_singleton
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hs : A.card = 2*Q*R)
    (hAt : ¬cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (lower : EvenSquaredForwardInputs Q R) :
    (Tiles _ A ∧ Tiles _ B) ∨
    (Q < R ∧ (cyclotomic 2 ℤ ∣ maskPolynomial A) ∧
      (cyclotomic Q ℤ ∣ maskPolynomial A) ∧ (¬cyclotomic R ℤ ∣ maskPolynomial A) ∧
      NoCoordPlane (lowTriple 2 Q R '' (↑B : Set _))) := by
  classical
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hplane : NoCoordPlane (lowTriple 2 Q R '' (↑B : Set _))
  · by_cases h2 : cyclotomic 2 ℤ ∣ maskPolynomial A
    · by_cases hq : cyclotomic Q ℤ ∣ maskPolynomial A
      · rcases hQR.lt_or_gt with hQr | hRq
        · by_cases hr : cyclotomic R ℤ ∣ maskPolynomial A
          · exact Or.inl (tiles_both_even_squared_largest_singleton_lone_top_all_low_zeros
              Nat.prime_two hQ hR rfl hQ2 hQr A B h hs h2 hq hr hAt
              lower.periodTwo.spectralTile lower.periodQ.spectralTile lower.omitR)
          · exact Or.inr ⟨hQr,h2,hq,hr,hplane⟩
        · exact Or.inl (tiles_both_balanced_small_singleton_lone_top_low_zeros
            Nat.prime_two hQ hR hQ2.ne hR2.ne hRq A B h hs h2 hq hAt
            lower.periodTwo.spectralTile lower.periodQ.spectralTile)
      · have hper := P_period_of_balanced_lone_top_missing_Q Nat.prime_two hQ hR hQ2 hR2
          hQ2.ne hR2.ne hQR A B h hs hAt hBt hq hplane
        exact Or.inl (tiles_both_of_torsion_closure_of_eq Nat.prime_two.pos (by ring)
          B A hB (isSpectrum_swap h) hper lower.periodTwo.spectralTile
          lower.periodTwo.commonComplement).symm
    · exact Or.inl (tiles_both_even_square_balanced_lone_top_nonzero_two hQ hR hQ2.ne'
        hR2.ne' hQR A B h hs hAt hBt h2 lower.periodTwo.spectralTile lower.periodQ lower.omitR)
  · exact Or.inl (tiles_both_of_one_low_plane Nat.prime_two hQ hR A B hA h hplane
      lower.periodTwo.spectralTile lower.periodQ.spectralTile lower.omitR)


/-- Exact outstanding local branches for the even-squared forward theorem.
The case reductions supply all listed premises from the original pair. -/
structure EvenSquaredBalancedContinuations (Q R : ℕ) : Prop where
  evenBoth : ∀ (A B : Finset (ZMod (2^2*Q^2*R))), IsSpectrum _ A B →
    A.card = 2*Q*R →
    cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A →
    cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B →
    cyclotomic R ℤ ∣ maskPolynomial A →
    cyclotomic R ℤ ∣ maskPolynomial B → Tiles _ A

/-- Forward routing for any spectral set when the first squared prime is 2.
This lemma does not itself discharge the one explicitly typed continuation. -/
theorem tiles_of_even_squared_spectrum_forward_with_continuations
    {Q R : ℕ} (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A : Finset (ZMod (2^2*Q^2*R))) (hA : A.Nonempty) (h : Spectral _ A)
    (lower : EvenSquaredForwardInputs Q R)
    (continuation : EvenSquaredBalancedContinuations Q R) : Tiles _ A := by
  classical
  let : NeZero (2^2*Q^2*R) := ⟨mul_ne_zero (mul_ne_zero (by decide)
    (pow_ne_zero _ hQ.ne_zero)) hR.ne_zero⟩
  obtain ⟨B,h⟩ := h
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  let top (C : Finset (ZMod (2^2*Q^2*R))) := cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial C
  have allTop : top A ∨ top B ∨ Tiles _ A := by
    rcases full_mode_or_low_plane Nat.prime_two hQ hR hQ2.ne hR2.ne hQR A B h hA with ha | hb | ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (tiles_both_of_one_low_plane Nat.prime_two hQ hR B A hB
        (isSpectrum_swap h) ha lower.periodTwo.spectralTile lower.periodQ.spectralTile lower.omitR).2)
    · exact Or.inr (Or.inr (tiles_both_of_one_low_plane Nat.prime_two hQ hR A B hA
        h hb lower.periodTwo.spectralTile lower.periodQ.spectralTile lower.omitR).1)
  have hone (C D : Finset (ZMod (2^2*Q^2*R))) (hC : C.Nonempty) (hCD : IsSpectrum _ C D)
      (hCt : ¬top C) (hDt : top D) (hcard : C.card = Q*R ∨ C.card = 2*Q*R) :
      Tiles _ C ∧ Tiles _ D := by
    rcases hcard with hc | hc
    · have hodd : Odd C.card := hc ▸ (hQ.odd_of_ne_two hQ2.ne').mul (hR.odd_of_ne_two hR2.ne')
      exact tiles_both_even_square_odd_lone_top hQ hR hQ2.ne' hR2.ne' hQR C D hC hCD
        hodd hCt hDt lower.periodTwo.spectralTile lower.periodQ lower.omitR
    · rcases tiles_both_even_squared_balanced_lone_top_or_nonzero_singleton
        hQ hR hQ2 hR2 hQR C D hC hCD hc hCt hDt lower with ht | ⟨hlt,hp,hq,hr,hpl⟩
      · exact ht
      · have hD : D.Nonempty := Finset.card_pos.mp (hCD.1.symm ▸ Finset.card_pos.mpr hC)
        rcases balanced_lone_top_nonzero_singleton_has_prime_period Nat.prime_two hQ hR
          hQ2.ne hR2.ne hQR hR2 C D hCD hc hCt hDt hr hpl with ht | ht
        · exact (tiles_both_of_torsion_closure_of_eq Nat.prime_two.pos (by ring)
            D C hD (isSpectrum_swap hCD) ht lower.periodTwo.spectralTile
            lower.periodTwo.commonComplement).symm
        · exact (tiles_both_of_torsion_closure_of_eq hQ.pos (by ring)
            D C hD (isSpectrum_swap hCD) ht lower.periodQ.spectralTile
            lower.periodQ.commonComplement).symm
  rcases even_squared_tiles_or_odd_even_balanced hQ hR hQ2 hR2 hQR A B hA h
      lower.omitQ lower.periodTwo.spectralTile lower.periodQ.spectralTile lower.omitR with hT | hs
  · exact hT
  · by_cases ha : top A
    · by_cases hb : top B
      · rcases hs with hs | hs
        · exact (tiles_both_even_squared_odd_divisor_both_top_zero_unconditional hQ hR hQ2.ne' hR2.ne' hQR
            A B h hs ha hb).1
        · by_cases hRboth : (cyclotomic R ℤ ∣ maskPolynomial A) ∧ (cyclotomic R ℤ ∣ maskPolynomial B)
          · exact continuation.evenBoth A B h hs ha hb hRboth.1 hRboth.2
          · exact (tiles_both_even_squared_balanced_both_top_one_singleton hQ hR hQR hQ2 hR2
              A B h hs ha hb (not_and_or.mp hRboth) lower.periodTwo lower.periodQ lower.omitR).1
      · exact (hone B A hB (isSpectrum_swap h) hb ha (hs.imp (h.1.trans ·) (h.1.trans ·))).2
    · rcases allTop.resolve_left ha with hb | ht
      · exact (hone A B hA h ha hb hs).1
      · exact ht

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_even_squared_balanced_lone_top_or_nonzero_singleton

#print axioms FugledeP2Q2R.tiles_of_even_squared_spectrum_forward_with_continuations
