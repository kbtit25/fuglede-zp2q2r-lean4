module

public import EvenDivisor
public import BothFullSingletonClosure

public section

open Polynomial

namespace FugledeP2Q2R

/-- A top zero against two missing pure squared-prime modes forces
actual periodicity in the singleton direction. This is the
size-independent entry to the named lower-group lifting theorem. -/
theorem tiles_both_of_top_zero_against_two_missing_square_lows {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPod : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ B A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hmP : ¬cyclotomic P ℤ ∣ maskPolynomial B)
    (hmQ : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (lower : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  let n := P^2*Q^2*R
  have hdP : P ∣ n := dvd_trans (dvd_pow_self P (by decide))
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
  have hdQ : Q ∣ n := dvd_trans (dvd_pow_self Q (by decide))
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
  let s : ZMod n := (n/P : ℕ)
  let t : ZMod n := (n/Q : ℕ)
  have hs : addOrderOf s = P := addOrderOf_cast_cofactor hdP
  have ht : addOrderOf t = Q := addOrderOf_cast_cofactor hdQ
  have hp (x : ZMod n) (hx : x ∈ A) (w : ZMod n) (hw : R • w = 0) :
      x+w ∈ A := (singleton_period_of_missing_both_low_primes hP hQ hR hPod
        A B h hTopA hmP hmQ s t w hs ht hw x).mpr hx
  exact tiles_both_of_torsion_closure_of_eq hR.pos rfl A B hA (isSpectrum_swap h)
    hp lower.spectralTile lower.commonComplement

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_of_top_zero_against_two_missing_square_lows
