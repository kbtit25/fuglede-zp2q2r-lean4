module

public import PrimeProjection
public import ComplementCriterion

/-! Prime-order Fuglede, a proved base case for cyclic reductions. -/

public section

open scoped BigOperators

namespace FugledeP2Q2R

theorem spectral_singleton (n : ℕ) (a : ZMod n) : Spectral n {a} := by
  classical
  refine ⟨{0}, by simp, ?_⟩
  intro b hb c hc hne
  simp only [Finset.mem_singleton] at hb hc
  exact (hne (hb.trans hc.symm)).elim

theorem tiles_singleton {n : ℕ} [NeZero n] (a : ZMod n) : Tiles n {a} := by
  classical
  refine tiles_of_difference_exclusion {a} Finset.univ (by simp [ZMod.card]) ?_
  intro b hb c hc _ _ _ _ _
  simp only [Finset.mem_singleton] at hb hc
  exact hb.trans hc.symm

theorem spectral_univ (n : ℕ) [NeZero n] : Spectral n Finset.univ := by
  classical
  refine ⟨Finset.univ, rfl, ?_⟩
  intro b _ c _ hne
  simp only [character_eq_stdAddChar, mul_comm _ (b - c)]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (sub_ne_zero.mpr hne))

theorem tiles_univ (n : ℕ) [NeZero n] : Tiles n Finset.univ := by
  classical
  refine tiles_of_difference_exclusion Finset.univ {0} (by simp [ZMod.card]) ?_
  intro a _ b _ t ht u hu h
  simp only [Finset.mem_singleton] at ht hu
  simpa [ht, hu, sub_eq_zero] using h

theorem prime_card_one_or_full_of_spectral {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (A : Finset (ZMod p)) (hnon : A.Nonempty) (h : Spectral p A) :
    A.card = 1 ∨ A = Finset.univ := by
  classical
  by_cases hone : A.card = 1
  · exact Or.inl hone
  · right
    obtain ⟨B, hB⟩ := (spectral_iff_exists_isSpectrum p A).mp h
    have ht : 1 < B.card := by
      rw [hB.1]
      have : 0 < A.card := Finset.card_pos.mpr hnon
      omega
    obtain ⟨b, hb, c, hc, hne⟩ := Finset.one_lt_card.mp ht
    have hdvd : addOrderOf (b - c) ∣ p := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hord : addOrderOf (b - c) = p := by
      rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · exact (hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))).elim
      · exact h
    have hz := isSpectrum_difference_forces_cyclotomic A B hB b hb c hc hne
    have hsz := prime_dvd_card_of_pure_cyclotomic_mode (j := 0) hp A
      (by simpa only [Nat.zero_add, pow_one, ← hord] using hz)
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ A)
    rw [Finset.card_univ, ZMod.card]
    exact Nat.le_of_dvd (Finset.card_pos.mpr hnon) hsz

theorem fuglede_prime {p : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod p)) (hnon : A.Nonempty) :
    Spectral p A ↔ Tiles p A := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hs
    rcases prime_card_one_or_full_of_spectral hp A hnon hs with hc | rfl
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      exact tiles_singleton a
    · exact tiles_univ p
  · intro ht
    rcases (Nat.dvd_prime hp).mp (tiles_card_dvd A ht) with hc | hc
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      exact spectral_singleton p a
    · have hA : A = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ A)
        rw [Finset.card_univ, ZMod.card, hc]
      rw [hA]
      exact spectral_univ p

end FugledeP2Q2R
