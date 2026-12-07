module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

/-! The integral rectangle identities give the positive row/column
decomposition used in the two-prime vanishing-sum proof. -/

public section

open scoped BigOperators

namespace FugledeP2Q2R

theorem nonnegative_rectangle_decompose {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (f : I → J → ℕ)
    (hrect : ∀ i i₀ j j₀, f i j + f i₀ j₀ = f i j₀ + f i₀ j) :
    ∃ a : I → ℕ, ∃ b : J → ℕ, ∀ i j, f i j = a i + b j := by
  classical
  let S := (Finset.univ : Finset (I × J)).image (fun t => f t.1 t.2)
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  have hle (i : I) : f i₀ j₀ ≤ f i j₀ := by
    rw [hmin]
    exact Finset.min'_le S _ (Finset.mem_image_of_mem (fun t : I × J => f t.1 t.2)
      (Finset.mem_univ (i, j₀)))
  refine ⟨fun i => f i j₀ - f i₀ j₀, fun j => f i₀ j, ?_⟩
  intro i j
  have h := hrect i i₀ j j₀
  have hh := hle i
  change f i j = (f i j₀ - f i₀ j₀) + f i₀ j
  omega

theorem binary_rectangle_decompose {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (f : I → J → ℕ)
    (hle : ∀ i j, f i j ≤ 1)
    (hrect : ∀ i i₀ j j₀, f i j + f i₀ j₀ = f i j₀ + f i₀ j) :
    (∃ a : I → ℕ, ∀ i j, f i j = a i) ∨ (∃ b : J → ℕ, ∀ i j, f i j = b j) := by
  classical
  obtain ⟨a, b, h⟩ := nonnegative_rectangle_decompose f hrect
  by_cases ha : ∃ i, 0 < a i
  · obtain ⟨i, hi⟩ := ha
    left
    refine ⟨a, fun k j => ?_⟩
    have hh := h i j
    have hb := hle i j
    have hz : b j = 0 := by omega
    rw [h, hz, add_zero]
  · right
    refine ⟨b, fun i j => ?_⟩
    have hz : a i = 0 := by by_contra! he; exact ha ⟨i, by omega⟩
    rw [h, hz, zero_add]

/-- If the truncated products of the two root families are linearly
independent, vanishing gives the exact integral rectangle identities. -/
theorem rectangle_of_weighted_vanishing {P Q : ℕ} {K : Type*} [Field K] [CharZero K]
    (ζ : Fin (P + 1) → K) (η : Fin (Q + 1) → K)
    (hζ : ∑ i, ζ i = 0) (hη : ∑ j, η j = 0)
    (hInd : LinearIndependent ℚ
      (fun ij : Fin P × Fin Q => ζ ij.1.castSucc * η ij.2.castSucc))
    (f : Fin (P + 1) → Fin (Q + 1) → ℕ)
    (h : ∑ i, ∑ j, (f i j : K) * (ζ i * η j) = 0) :
    ∀ i i₀ j j₀, f i j + f i₀ j₀ = f i j₀ + f i₀ j := by
  classical
  let a (i : Fin (P + 1)) (j : Fin (Q + 1)) : ℚ :=
    (f i j : ℚ) - f i (Fin.last Q) - f (Fin.last P) j + f (Fin.last P) (Fin.last Q)
  have haLast (i : Fin (P + 1)) : a i (Fin.last Q) = 0 := by simp [a]
  have hLastA (j : Fin (Q + 1)) : a (Fin.last P) j = 0 := by simp [a]
  have hz₀ (u : Fin (P + 1) → K) (v : Fin (Q + 1) → K)
      (hu : ∑ i, u i = 0) : ∑ i, ∑ j, u i * v j = 0 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hu, zero_mul]
  have hz₀' (u : Fin (P + 1) → K) (v : Fin (Q + 1) → K)
      (hv : ∑ j, v j = 0) : ∑ i, ∑ j, u i * v j = 0 := by
    simp only [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
  have ha : (∑ i, ∑ j, (a i j : K) * (ζ i * η j)) = 0 := by
    have he (i : Fin (P + 1)) (j : Fin (Q + 1)) :
        (a i j : K) * (ζ i * η j) =
        (f i j : K) * (ζ i * η j)
          - ((f i (Fin.last Q) : K) * ζ i) * η j
          - ζ i * ((f (Fin.last P) j : K) * η j)
          + ((f (Fin.last P) (Fin.last Q) : K) * ζ i) * η j := by
      simp only [a, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast]
      ring
    simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h, hz₀' _ _ hη, hz₀ _ _ hζ, hz₀' _ _ hη]
    simp
  have hsmall : (∑ ij : Fin P × Fin Q,
      a ij.1.castSucc ij.2.castSucc • (ζ ij.1.castSucc * η ij.2.castSucc)) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Rat.smul_def]
    have hreduce : (∑ i, ∑ j, (a i j : K) * (ζ i * η j)) =
        ∑ i : Fin P, ∑ j : Fin Q, (a i.castSucc j.castSucc : K) *
          (ζ i.castSucc * η j.castSucc) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (Q + 1), (a (Fin.last P) j : K) * (ζ (Fin.last P) * η j)) = 0 := by
        simp [hLastA]
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_castSucc]
      simp [haLast]
    exact hreduce ▸ ha
  have hall (i : Fin (P + 1)) (j : Fin (Q + 1)) : a i j = 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact hLastA j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact haLast _
      · exact Fintype.linearIndependent_iff.mp hInd _ hsmall (i, j)
  intro i i₀ j j₀
  have h₁ := hall i j
  have h₂ := hall i₀ j₀
  have h₃ := hall i j₀
  have h₄ := hall i₀ j
  dsimp only [a] at h₁ h₂ h₃ h₄
  exact_mod_cast (show (f i j : ℚ) + f i₀ j₀ = f i j₀ + f i₀ j by linarith)

/-- Omitting the last member of either zero-sum family does not change
the rational span of the products. -/
theorem all_products_mem_truncated_span {P Q : ℕ} {K : Type*} [Field K] [CharZero K]
    (ζ : Fin (P + 1) → K) (η : Fin (Q + 1) → K)
    (hζ : ∑ i, ζ i = 0) (hη : ∑ j, η j = 0) :
    ∀ i j, ζ i * η j ∈ Submodule.span ℚ
      (Set.range (fun ij : Fin P × Fin Q => ζ ij.1.castSucc * η ij.2.castSucc)) := by
  classical
  let S := Submodule.span ℚ
    (Set.range (fun ij : Fin P × Fin Q => ζ ij.1.castSucc * η ij.2.castSucc))
  have hζ' : ζ (Fin.last P) = -(∑ i : Fin P, ζ i.castSucc) := by
    rw [Fin.sum_univ_castSucc] at hζ
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hζ)
  have hη' : η (Fin.last Q) = -(∑ j : Fin Q, η j.castSucc) := by
    rw [Fin.sum_univ_castSucc] at hη
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hη)
  have hInner (i : Fin P) (j : Fin (Q + 1)) : ζ i.castSucc * η j ∈ S := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [hη', mul_neg, Finset.mul_sum]
      exact S.neg_mem (S.sum_mem (fun k _ => Submodule.subset_span ⟨(i,k), rfl⟩))
    · exact Submodule.subset_span ⟨(i,j), rfl⟩
  intro i j
  refine Fin.lastCases ?_ (fun i => hInner i j) i
  change ζ (Fin.last P) * η j ∈ S
  rw [hζ', neg_mul, Finset.sum_mul]
  exact S.neg_mem (S.sum_mem (fun k _ => hInner k j))

end FugledeP2Q2R
