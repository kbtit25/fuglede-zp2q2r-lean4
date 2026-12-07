module

public import EvenDivisor
public import SingletonTwoOddCheckerboard

/-! From the actual top-vanishing mode to parallel lines in each two-layer cell. -/

public section

open scoped Classical

open Polynomial

namespace FugledeP2Q2R

private theorem disjoint_two_rectangular_slices {I J : Type*} [Nonempty I] [Nonempty J]
    (p₀ p₁ : I → J → Prop) (hd : ∀ i j, ¬ (p₀ i j ∧ p₁ i j))
    (r : I → ℤ) (c : J → ℤ)
    (hD : ∀ i j, (if p₁ i j then (1 : ℤ) else 0) - (if p₀ i j then 1 else 0) = r i + c j) :
    (∃ (X₀ X₁ : Set I), (∀ i j, p₀ i j ↔ i ∈ X₀) ∧ (∀ i j, p₁ i j ↔ i ∈ X₁)) ∨
    (∃ (Y₀ Y₁ : Set J), (∀ i j, p₀ i j ↔ j ∈ Y₀) ∧ (∀ i j, p₁ i j ↔ j ∈ Y₁)) ∨
    (∃ (X : Set I) (Y : Set J), X.Nonempty ∧ Xᶜ.Nonempty ∧ Y.Nonempty ∧ Yᶜ.Nonempty ∧
      (∀ i j, p₀ i j ↔ i ∈ X ∧ j ∈ Y) ∧ (∀ i j, p₁ i j ↔ i ∉ X ∧ j ∉ Y)) := by
  classical
  have h0 i j : p₀ i j ↔ r i + c j = -1 := by
    have he := hD i j
    have hh := hd i j
    by_cases h₀ : p₀ i j <;> by_cases h₁ : p₁ i j <;>
      simp [h₀, h₁] at he ⊢ <;> first | omega | exact (hh ⟨h₀, h₁⟩).elim
  have h1 i j : p₁ i j ↔ r i + c j = 1 := by
    have he := hD i j
    have hh := hd i j
    by_cases h₀ : p₀ i j <;> by_cases h₁ : p₁ i j <;>
      simp [h₀, h₁] at he ⊢ <;> first | omega | exact (hh ⟨h₀, h₁⟩).elim
  by_cases hr : ∃ i i', r i < r i'
  · by_cases hc : ∃ j j', c j < c j'
    · obtain ⟨i₀, i₁, hi⟩ := hr
      obtain ⟨j₀, j₁, hj⟩ := hc
      have hval i j : r i + c j = -1 ∨ r i + c j = 0 ∨ r i + c j = 1 := by
        have he := hD i j
        by_cases h₀ : p₀ i j <;> by_cases h₁ : p₁ i j <;>
          simp [h₀, h₁] at he <;> omega
      have hneg : r i₀ + c j₀ = -1 := by
        rcases hval i₀ j₀ with h | h | h <;>
          rcases hval i₁ j₁ with h' | h' | h' <;> omega
      have hpos : r i₁ + c j₁ = 1 := by
        rcases hval i₁ j₁ with h | h | h <;> omega
      obtain ⟨X, Y, hX, hY⟩ :=
        Fuglede.Zp2q2r.disjoint_slice_oscillation r c hval ⟨i₀, j₀, hneg⟩ ⟨i₁, j₁, hpos⟩
          ⟨i₀, i₁, ne_of_lt hi⟩ ⟨j₀, j₁, ne_of_lt hj⟩
      exact Or.inr (Or.inr ⟨X, Y, ⟨i₀, ((hX i₀ j₀).mp hneg).1⟩,
        ⟨i₁, ((hY i₁ j₁).mp hpos).1⟩, ⟨j₀, ((hX i₀ j₀).mp hneg).2⟩,
        ⟨j₁, ((hY i₁ j₁).mp hpos).2⟩,
        fun i j => (h0 i j).trans (hX i j), fun i j => (h1 i j).trans (hY i j)⟩)
    · let j₀ : J := Classical.choice inferInstance
      have he (j : J) : c j = c j₀ := by
        exact le_antisymm (le_of_not_gt (fun h => hc ⟨j₀, j, h⟩))
          (le_of_not_gt (fun h => hc ⟨j, j₀, h⟩))
      exact Or.inl ⟨{i | r i + c j₀ = -1}, {i | r i + c j₀ = 1},
        fun i j => by simpa only [he j, Set.mem_ofPred_eq] using h0 i j,
        fun i j => by simpa only [he j, Set.mem_ofPred_eq] using h1 i j⟩
  · let i₀ : I := Classical.choice inferInstance
    have he (i : I) : r i = r i₀ := by
      exact le_antisymm (le_of_not_gt (fun h => hr ⟨i₀, i, h⟩))
        (le_of_not_gt (fun h => hr ⟨i, i₀, h⟩))
    exact Or.inr (Or.inl ⟨{j | r i₀ + c j = -1}, {j | r i₀ + c j = 1},
      fun i j => by simpa only [he i, Set.mem_ofPred_eq] using h0 i j,
      fun i j => by simpa only [he i, Set.mem_ofPred_eq] using h1 i j⟩)

/-- A top-vanishing cell over a singleton coordinate of order two
is a union of one common direction of parallel lines on both layers,
as soon as a two-point vertical overlap is excluded by the spectral mate.
This conclusion holds whether the common mass is odd or even. -/
theorem singleton_two_top_zero_cell_has_parallel_lines {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    {I J : Type*} [Fintype I] [Fintype J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (hI : 2 < Fintype.card I) (hJ : 2 < Fintype.card J)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (x w : ZMod (P ^ 2 * Q ^ 2 * 2)) (hw : addOrderOf w = 2)
    (u : I ↪ ZMod (P ^ 2 * Q ^ 2 * 2)) (v : J ↪ ZMod (P ^ 2 * Q ^ 2 * 2))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0) :
    (∃ (X₀ X₁ : Set I),
      (∀ i j, x + u i + v j ∈ B ↔ i ∈ X₀) ∧
      (∀ i j, x + u i + v j + w ∈ B ↔ i ∈ X₁)) ∨
    (∃ (Y₀ Y₁ : Set J),
      (∀ i j, x + u i + v j ∈ B ↔ j ∈ Y₀) ∧
      (∀ i j, x + u i + v j + w ∈ B ↔ j ∈ Y₁)) := by
  classical
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJn : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let i₀ : I := Classical.choice hIn
  let j₀ : J := Classical.choice hJn
  let p₀ (i : I) (j : J) := x + u i + v j ∈ B
  let p₁ (i : I) (j : J) := x + u i + v j + w ∈ B
  let D (i : I) (j : J) : ℤ := (if p₁ i j then 1 else 0) - (if p₀ i j then 1 else 0)
  let r (i : I) := D i j₀
  let c (j : J) := D i₀ j - D i₀ j₀
  have hw0 : 2 • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw])
  have hwn : w ≠ 0 := by
    intro he
    rw [he, addOrderOf_zero] at hw
    omega
  have hd (i : I) (j : J) : ¬ (p₀ i j ∧ p₁ i j) := by
    rintro ⟨h0,h1⟩
    apply hA2
    have hdiff : ¬ x + u i + v j + w = x + u i + v j := by
      intro he
      exact hwn (add_left_cancel (he.trans (add_zero _).symm))
    have he := isSpectrum_difference_forces_cyclotomic A B h _ h1 _ h0 hdiff
    rw [add_sub_cancel_left, hw] at he
    exact he
  have hD (i : I) (j : J) : D i j = r i + c j := by
    have he := full_mode_mixed_difference_periodic hP hQ Nat.prime_two B hTop
      (u i - u i₀) (v j - v j₀) w
      (by rw [nsmul_sub, hu, hu, sub_self]) (by rw [nsmul_sub, hv, hv, sub_self])
      hw0 (x + u i₀ + v j₀)
    rw [show x + u i₀ + v j₀ + (u i - u i₀) + (v j - v j₀) = x + u i + v j by abel,
      show x + u i₀ + v j₀ + (u i - u i₀) = x + u i + v j₀ by abel,
      show x + u i₀ + v j₀ + (v j - v j₀) = x + u i₀ + v j by abel] at he
    have hcast (i : I) (j : J) : (D i j : ℂ) =
        indicator B (x + u i + v j + w) - indicator B (x + u i + v j) := by
      simp only [D, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, p₀, p₁, indicator_apply]
    rw [← hcast, ← hcast, ← hcast, ← hcast] at he
    norm_cast at he
    dsimp only [r, c]
    omega
  rcases disjoint_two_rectangular_slices p₀ p₁ hd r c (by
    intro i j
    have hh := hD i j
    by_cases h₀ : p₀ i j <;> by_cases h₁ : p₁ i j <;>
      simpa [D, h₀, h₁] using hh) with hline | hline | hboard
  · exact Or.inl hline
  · exact Or.inr hline
  · obtain ⟨X, Y, hX, hXc, hY, hYc, h0, h1⟩ := hboard
    exact (singleton_two_no_checkerboard hP hQ hP3 hQ3 hI hJ A B h x w hw u v hu hv
      X Y hX hXc hY hYc h0 h1).elim

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_top_zero_cell_has_parallel_lines
