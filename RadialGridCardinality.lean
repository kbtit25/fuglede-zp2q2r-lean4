module

public import DivisibilityGridObstruction
public import PrimeEquidistribution
public import BalancedGridMass

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

/-- The arithmetic rectangle obstruction applied to actual low-coordinate
cells. The row/column sums are consequences of Fourier equidistribution,
not stipulated. The remaining exact inputs are the cell decomposition
and the rank-trace divisor. -/
theorem no_actual_scaled_prime_grid {n P Q g d : ℕ}
    [NeZero n] [NeZero P] [NeZero Q]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hPn : P ∣ n) (hQn : Q ∣ n)
    (hd : 0 < d) (hPd : P.Coprime d) (hQd : Q.Coprime d)
    (hg : g < Q) (hng : ¬P ∣ g)
    (A : Finset (ZMod n)) (hs : A.card = d*g*(P*Q))
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hcell : ∀ x : ZMod P, ∀ y : ZMod Q,
      let c := (A.filter (fun a => ZMod.castHom hPn (ZMod P) a = x ∧
        ZMod.castHom hQn (ZMod Q) a = y)).card
      (P ∣ c ∨ Q ∣ c) ∧ d ∣ c) : False := by
  classical
  let f := ZMod.castHom hPn (ZMod P)
  let gq := ZMod.castHom hQn (ZMod Q)
  let F (x : ZMod P) (y : ZMod Q) := (A.filter (fun a => f a = x ∧ gq a = y)).card
  have hrow (x : ZMod P) : ∑ y : ZMod Q, F x y = d*(g*Q) := by
    have hc : (A.filter (fun a => f a = x)).card = ∑ y : ZMod Q, F x y := by
      convert (Finset.card_eq_sum_card_fiberwise
        (s := A.filter (fun a => f a = x)) (f := fun a => gq a)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)) using 1
      simp only [F,Finset.filter_filter]
    have hPcount := card_eq_prime_mul_residueCount hP A hPn hP0 x
    change A.card = P*(A.filter (fun a => f a = x)).card at hPcount
    rw [hc,hs,show d*g*(P*Q) = P*(d*(g*Q)) by ring] at hPcount
    exact (Nat.eq_of_mul_eq_mul_left hP.pos hPcount).symm
  have hcol (y : ZMod Q) : ∑ x : ZMod P, F x y = d*(g*P) := by
    have hc : (A.filter (fun a => gq a = y)).card = ∑ x : ZMod P, F x y := by
      convert (Finset.card_eq_sum_card_fiberwise
        (s := A.filter (fun a => gq a = y)) (f := fun a => f a)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)) using 1
      simp only [F,Finset.filter_filter,and_comm]
    have hQcount := card_eq_prime_mul_residueCount hQ A hQn hQ0 y
    change A.card = Q*(A.filter (fun a => gq a = y)).card at hQcount
    rw [hc,hs,show d*g*(P*Q) = Q*(d*(g*P)) by ring] at hQcount
    exact (Nat.eq_of_mul_eq_mul_left hQ.pos hQcount).symm
  exact no_scaled_two_prime_divisible_count_matrix hP.pos ((Nat.coprime_primes hP hQ).mpr hPQ)
    hd hPd hQd hg hng F (fun x y => (hcell x y).1) (fun x y => (hcell x y).2) hrow hcol

/-- The odd-cardinality R=2 case has no vertical pairs: both actual
members inject into the cofactor and both pure order-two zeros are absent. -/
theorem odd_cardinality_no_vertical_overlap {m : ℕ} [NeZero (m*2)]
    (A B : Finset (ZMod (m*2))) (h : IsSpectrum _ A B)
    (hodd : ¬2 ∣ A.card) :
    (¬cyclotomic 2 ℤ ∣ maskPolynomial A) ∧
    (¬cyclotomic 2 ℤ ∣ maskPolynomial B) ∧
    Set.InjOn (ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m)) (↑A : Set _) ∧
    Set.InjOn (ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m)) (↑B : Set _) := by
  have ha : ¬cyclotomic 2 ℤ ∣ maskPolynomial A := fun he =>
    hodd (prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two A (by simpa using he))
  have hb : ¬cyclotomic 2 ℤ ∣ maskPolynomial B := fun he =>
    hodd (h.1 ▸ prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two B (by simpa using he))
  exact ⟨ha,hb,cast_injOn_of_spectrum_missing_prime Nat.prime_two A B (isSpectrum_swap h) hb,
    cast_injOn_of_spectrum_missing_prime Nat.prime_two B A h ha⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_actual_scaled_prime_grid

#print axioms FugledeP2Q2R.odd_cardinality_no_vertical_overlap
