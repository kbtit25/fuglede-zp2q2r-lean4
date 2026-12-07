module

public import TilingModes
public import Mathlib.Data.Nat.Factorization.Basic

/-! Exact partition of the pure prime-power orders of the ambient period
between genuine tiling partners. This gives the primary level counts used for
constructing canonical complements and spectra. -/

@[expose] public section

open Polynomial

namespace FugledeP2Q2R

noncomputable def primaryLevels {n : ℕ} (p : ℕ) (A : Finset (ZMod n)) : Finset ℕ := by
  classical
  exact (Finset.range (n.factorization p)).filter
    (fun j => cyclotomic (p ^ (j + 1)) ℤ ∣ maskPolynomial A)

theorem mem_primaryLevels {n p j : ℕ} (A : Finset (ZMod n)) :
    j ∈ primaryLevels p A ↔ j < n.factorization p ∧
      cyclotomic (p ^ (j + 1)) ℤ ∣ maskPolynomial A := by simp [primaryLevels]

theorem primaryLevels_card_le {n p : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (hA : A.card ≠ 0) :
    (primaryLevels p A).card ≤ A.card.factorization p := by
  apply (hp.pow_dvd_iff_le_factorization hA).mp
  exact card_dvd_of_prime_power_modes hp A (primaryLevels p A)
    (fun j hj => ((mem_primaryLevels A).mp hj).2)

theorem tiles_primaryLevels_exact {n p : ℕ} [NeZero n] (hp : Nat.Prime p)
    (A T : Finset (ZMod n))
    (h : ∀ x : ZMod n, ∃! s : ZMod n × ZMod n,
      s.1 ∈ A ∧ s.2 ∈ T ∧ s.1 + s.2 = x) :
    primaryLevels p A ∪ primaryLevels p T = Finset.range (n.factorization p) ∧
    Disjoint (primaryLevels p A) (primaryLevels p T) ∧
    (primaryLevels p A).card = A.card.factorization p ∧
    (primaryLevels p T).card = T.card.factorization p := by
  classical
  have hcard : A.card * T.card = n := by
    simpa only [ZMod.card] using card_mul_of_unique_add A T h
  have hAn : A.card ≠ 0 := by
    intro hzero
    simp only [hzero, zero_mul] at hcard
    exact (NeZero.ne n) hcard.symm
  have hTn : T.card ≠ 0 := by
    intro hzero
    simp only [hzero, mul_zero] at hcard
    exact (NeZero.ne n) hcard.symm
  have hent : n.factorization p = A.card.factorization p + T.card.factorization p := by
    conv_lhs => rw [← hcard, Nat.factorization_mul hAn hTn, Finsupp.add_apply]
  have hunion : primaryLevels p A ∪ primaryLevels p T = Finset.range (n.factorization p) := by
    ext j
    simp only [Finset.mem_union, mem_primaryLevels, Finset.mem_range]
    constructor
    · exact fun hj => hj.elim And.left And.left
    · intro hj
      have hdiv : p ^ (j + 1) ∣ n :=
        (hp.pow_dvd_iff_le_factorization (NeZero.ne n)).mpr (Nat.succ_le_of_lt hj)
      have hgt : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (by omega)
      exact (tile_or_complement_has_divisor_mode A T h hdiv hgt).elim
        (fun hz => Or.inl ⟨hj, hz⟩) (fun hz => Or.inr ⟨hj, hz⟩)
  have hin := Finset.card_union_add_card_inter (primaryLevels p A) (primaryLevels p T)
  rw [hunion, Finset.card_range, hent] at hin
  have hAl := primaryLevels_card_le hp A hAn
  have hTl := primaryLevels_card_le hp T hTn
  have hdisj : Disjoint (primaryLevels p A) (primaryLevels p T) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  exact ⟨hunion, hdisj, by omega, by omega⟩

end FugledeP2Q2R
