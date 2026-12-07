module
public import SingletonTwoEvenMixedRank

public section
open Polynomial
namespace FugledeP2Q2R

private theorem double_mode_absent_at_single_valuation {n p : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (hnot : ¬p^2 ∣ A.card)
    (hmode : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬ cyclotomic (p^2) ℤ ∣ maskPolynomial A := by
  intro hhigh
  have hh := card_dvd_of_prime_power_modes hp A ({0,1} : Finset ℕ) (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa only [zero_add,pow_one] using hmode
    · exact hhigh)
  apply hnot
  simpa using hh

/-- At even balanced size and a nonzero order-two mode on A, a
top-zero B either gives bilateral tiling by an actual period, or it
splits nontrivially and the two square modes on A are both nonzero. -/
theorem singleton_two_even_balanced_tiles_or_mixed_with_square_nonzero {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : 2 < P) (hQ2 : 2 < Q)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*2)
    (hBtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A) :
    (Tiles _ A ∧ Tiles _ B) ∨
      (MixedPrimeParts P Q B ∧ (¬cyclotomic (P^2) ℤ ∣ maskPolynomial A) ∧
        (¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)) := by
  classical
  let n := P^2*Q^2*2
  have hb := h.1.trans hs
  have hp : P ∣ n := ⟨P*Q^2*2,by dsimp [n]; ring⟩
  have hq : Q ∣ n := ⟨P^2*Q*2,by dsimp [n]; ring⟩
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    singleton_two_top_zero_periodic_split hP hQ hP2 hQ2 A B h hBtop hA2
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · have hDp : D ⊆ B := hu ▸ Finset.subset_union_left
      have hEq : E ⊆ B := hu ▸ Finset.subset_union_right
      have hAZp := opposite_pure_mode_of_nonempty_prime_part hP hp A B D h hDp hd hD
      have hAZq := opposite_pure_mode_of_nonempty_prime_part hQ hq A B E h hEq he hE
      have hPN : ¬P^2 ∣ A.card := by
        rw [hs,pow_two,mul_assoc]
        intro hv
        exact hP.coprime_iff_not_dvd.mp (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right
          ((Nat.coprime_primes hP Nat.prime_two).mpr hP2.ne'))
          (Nat.dvd_of_mul_dvd_mul_left hP.pos hv)
      have hQN : ¬Q^2 ∣ A.card := by
        rw [hs,pow_two,show P*Q*2 = Q*(P*2) by ring]
        intro hv
        exact hQ.coprime_iff_not_dvd.mp (((Nat.coprime_primes hQ hP).mpr hPQ.symm).mul_right
          ((Nat.coprime_primes hQ Nat.prime_two).mpr hQ2.ne'))
          (Nat.dvd_of_mul_dvd_mul_left hQ.pos hv)
      exact Or.inr ⟨⟨D,E,hd,he,hDE,hu,hD,hE⟩,
        double_mode_absent_at_single_valuation hP A hPN hAZp,
        double_mode_absent_at_single_valuation hQ A hQN hAZq⟩
    · have he : D = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp he,Finset.union_empty] at hu
      exact Or.inl (tiles_both_even_balanced_of_period hP hQ hP2 hQ2.ne' hPQ
        (show n = (P*(Q^2*2))*P by dsimp [n]; ring) B A (isSpectrum_swap h)
        (hb.trans (by ring)) (he ▸ hD)).symm
  · have he : E = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hu
    exact Or.inl (tiles_both_even_balanced_of_period hQ hP hQ2 hP2.ne' hPQ.symm
      (show n = (Q*(P^2*2))*Q by dsimp [n]; ring) B A (isSpectrum_swap h)
      (hb.trans (by ring)) (he ▸ hE)).symm
end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_even_balanced_tiles_or_mixed_with_square_nonzero
