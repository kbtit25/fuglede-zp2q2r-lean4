module
public import OddSingletonActualSplit
public import BalancedBothTopPure
public import SingletonPeriodicModes
public import SingletonTwoPartSizes

public section
open Polynomial
namespace FugledeP2Q2R

private theorem absent_square_at_balanced_size {P Q R : ℕ} (hP : Nat.Prime P)
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPQ : P ≠ Q) (hPR : P ≠ R) :
    ¬P^2 ∣ P*Q*R := by
  rw [pow_two,mul_assoc P Q R]
  intro he
  exact hP.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right ((Nat.coprime_primes hP hR).mpr hPR))
    (Nat.dvd_of_mul_dvd_mul_left hP.pos he)

private theorem square_mode_forbidden_by_low {n p : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (hval : ¬p^2 ∣ A.card)
    (hmode : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (p^2) ℤ ∣ maskPolynomial A := by
  intro hhi
  have hd := card_dvd_of_prime_power_modes hp A ({0,1} : Finset ℕ) (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa only [zero_add,pow_one] using hmode
    · exact hhi)
  exact hval (by simpa using hd)

/-- At odd balanced size, if the primitive modes vanish on both sides,
a nonzero singleton and nonzero double-square on A lead to bilateral
tiling using only the corresponding explicit period packages. -/
theorem tiles_both_odd_balanced_two_tops_of_nonzero_singleton_and_double_square
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPodd : 2 < P) (hRodd : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : ¬cyclotomic R ℤ ∣ maskPolynomial A)
    (hAd : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  let n := P^2*Q^2*R
  have hPn : P ∣ n := ⟨P*Q^2*R,by dsimp [n]; ring⟩
  have hQn : Q ∣ n := ⟨P^2*Q*R,by dsimp [n]; ring⟩
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    periodic_parts_of_primitive_zero_and_missing_odd_singleton hP hQ hR A B h hRodd hAR hBt
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · have hp := opposite_pure_mode_of_nonempty_prime_part hP hPn A B D h
        (hu ▸ Finset.subset_union_left) hd hD
      have hq := opposite_pure_mode_of_nonempty_prime_part hQ hQn A B E h
        (hu ▸ Finset.subset_union_right) he hE
      have hPval := absent_square_at_balanced_size hP hQ hR hPQ hPR
      have hQval : ¬Q^2 ∣ P*Q*R := by
        rw [mul_comm P Q]
        exact absent_square_at_balanced_size hQ hP hR hPQ.symm hQR
      obtain ⟨T,hT,hPT,hQT,htile⟩ := balanced_low_digit_rectangle_complement
        hP hQ hR hPQ hPR hQR A B h hs
        (square_mode_forbidden_by_low hP A (hs.symm ▸ hPval) hp)
        (square_mode_forbidden_by_low hQ A (hs.symm ▸ hQval) hq) hAd
      have hpT : ¬P^2 ∣ T.card := by
        intro hz
        rw [hT] at hz
        exact hPval (dvd_mul_of_dvd_left hz R)
      have hqT : ¬Q^2 ∣ T.card := by
        intro hz
        rw [hT] at hz
        exact hQval (dvd_mul_of_dvd_left hz R)
      have hPB2 := (tile_or_complement_has_divisor_mode B T htile
        ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ R))
        (show 1 < P^2 by nlinarith [hP.two_le])).resolve_right
        (square_mode_forbidden_by_low hP T hpT hPT)
      have hQB2 := (tile_or_complement_has_divisor_mode B T htile
        ((Nat.dvd_mul_left (Q^2) (P^2)).trans (Nat.dvd_mul_right _ R))
        (show 1 < Q^2 by nlinarith [hQ.two_le])).resolve_right
        (square_mode_forbidden_by_low hQ T hqT hQT)
      have hpB : ¬cyclotomic P ℤ ∣ maskPolynomial B := fun hp =>
        square_mode_forbidden_by_low hP B ((h.1.trans hs).symm ▸ hPval) hp hPB2
      have hqB : ¬cyclotomic Q ℤ ∣ maskPolynomial B := fun hq =>
        square_mode_forbidden_by_low hQ B ((h.1.trans hs).symm ▸ hQval) hq hQB2
      exact tiles_both_of_top_zero_against_two_missing_square_lows hP hQ hR hPodd
        A B hA (isSpectrum_swap h) hAt hpB hqB hRlow
    · have he : D = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp he,Finset.union_empty] at hu
      exact (tiles_both_of_torsion_closure_of_eq hP.pos
        (show n = (P*Q^2*R)*P by dsimp [n]; ring) B A hB (isSpectrum_swap h) (he ▸ hD)
        hPlow.spectralTile hPlow.commonComplement).symm
  · have he : E = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hu
    exact (tiles_both_of_torsion_closure_of_eq hQ.pos
      (show n = (P^2*Q*R)*Q by dsimp [n]; ring) B A hB (isSpectrum_swap h) (he ▸ hE)
      hQlow.spectralTile hQlow.commonComplement).symm
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_odd_balanced_two_tops_of_nonzero_singleton_and_double_square
