module

public import SingletonTwoPartSizes
public import SingletonTwoRankArithmetic
public import OddSingletonCellMass

public section
open Polynomial
namespace FugledeP2Q2R

/-- An actual mixed periodic split is impossible at balanced size when
the projected opposite cells are binary rectangles and singleton order is nonzero. -/
theorem no_mixed_prime_parts_of_balanced_odd_singleton_nonzero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] [NeZero P] [NeZero Q]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPn : P ∣ P^2*Q^2*R) (hQn : Q ∣ P^2*Q^2*R)
    (A B D E : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*R)
    (hd : D.Nonempty) (he : E.Nonempty) (hDE : Disjoint D E) (hu : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → b + t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod (P^2*Q^2*R), Q • t = 0 → b + t ∈ E)
    (hAmix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hBR : ¬cyclotomic R ℤ ∣ maskPolynomial B) : False := by
  classical
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hE : E ⊆ B := hu ▸ Finset.subset_union_right
  have hcomp : B \ D = E := by rw [← hu, Finset.union_sdiff_cancel_left hDE]
  have ha : A.Nonempty := Finset.card_pos.mp (h.1 ▸
    (Finset.card_le_card hD).trans_lt' (Finset.card_pos.mpr hd))
  obtain ⟨c,hc⟩ := (both_prime_parts_dvd_of_periodic_split hP hQ hPQ hPn hQn
    A B D E h hd he hDE hu hDp hEq).1
  have hc0 : 0 < c := by
    by_contra! hn
    have hz : c = 0 := Nat.eq_zero_of_le_zero hn
    exact (Finset.card_pos.mpr hd).ne' (by rw [hc,hz,mul_zero])
  have hc_lt : c < R := by
    have hsum : D.card + E.card = A.card := by
      rw [← Finset.card_union_of_disjoint hDE,hu,h.1]
    have hlt : D.card < A.card := by
      rw [← hsum]
      exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr he)
    rw [hc,hs] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hp0 := opposite_pure_mode_of_nonempty_prime_part hP hPn A B D h hD hd hDp
  have hq0 := opposite_pure_mode_of_nonempty_prime_part hQ hQn A B E h hE he hEq
  have hcR : R.Coprime c := hR.coprime_iff_not_dvd.mpr (fun hd => hc_lt.not_ge (Nat.le_of_dvd hc0 hd))
  apply no_actual_scaled_prime_grid (d := R) (g := 1) hP hQ hPQ hPn hQn hR.pos
    ((Nat.coprime_primes hP hR).mpr hPR) ((Nat.coprime_primes hQ hR).mpr hQR)
    hQ.one_lt (fun hd => hP.ne_one (Nat.dvd_one.mp hd)) A (hs.trans (by ring)) hp0 hq0
  intro x y
  have hr := joint_prime_cell_rank_divisibility hPn hQn A B D h ha hD hDp
    (by simpa only [hcomp] using hEq) x y
  rw [hc,hs] at hr
  exact ⟨joint_square_low_cell_mass_dvd_of_singleton_nonzero hP hQ hR hPQ hPR hQR
      hPn hQn A B h hAmix hBR x y,
    hcR.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hP.pos hQ.pos)
      (by simpa only [mul_assoc] using hr))⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_mixed_prime_parts_of_balanced_odd_singleton_nonzero
