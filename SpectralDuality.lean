module

public import MainStatement
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Symmetry of spectral pairs in a finite cyclic group

The two index sets have the same cardinality. By reversing a normalized
one-sided inverse of the character matrix, orthogonality on the first index
set implies orthogonality on the other. This lemma does not prove tiling.
-/

@[expose] public section

open scoped BigOperators

namespace FugledeP2Q2R

/-- `B` is a spectrum for `A`, with exactly the kernel used by `Spectral`. -/
def IsSpectrum (n : ℕ) (A B : Finset (ZMod n)) : Prop :=
  B.card = A.card ∧
    ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (∑ x ∈ A, character n x (b - b')) = 0

theorem spectral_iff_exists_isSpectrum (n : ℕ) (A : Finset (ZMod n)) :
    Spectral n A ↔ ∃ B, IsSpectrum n A B := Iff.rfl

lemma character_eq_stdAddChar {n : ℕ} [NeZero n] (x b : ZMod n) :
    character n x b = ZMod.stdAddChar (x * b) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, character]

private lemma character_zero_right {n : ℕ} [NeZero n] (x : ZMod n) :
    character n x 0 = 1 := by
  rw [character_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one]

private lemma character_mul_neg {n : ℕ} [NeZero n] (x b b' : ZMod n) :
    character n x b * character n x (-b') = character n x (b - b') := by
  rw [character_eq_stdAddChar, character_eq_stdAddChar, character_eq_stdAddChar,
    ← AddChar.map_add_eq_mul, sub_eq_add_neg, mul_add]

private lemma character_comm (n : ℕ) (x b : ZMod n) :
    character n x b = character n b x := by
  simp only [character, mul_comm x b]

private lemma character_neg_left (n : ℕ) (x b : ZMod n) :
    character n (-x) b = character n x (-b) := by
  simp only [character, neg_mul, mul_neg]

/-- An orthogonal family of characters cannot have more entries than the
set on which they are orthogonal. Used when splitting a spectrum into cosets. -/
theorem card_le_of_orthogonal_characters {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n)) (hA : A.Nonempty)
    (horth : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      (∑ x ∈ A, character n x (b - b')) = 0) :
    B.card ≤ A.card := by
  classical
  let c : ℂ := A.card
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  let U : Matrix ↥B ↥A ℂ := fun b x => character n x b
  let V : Matrix ↥A ↥B ℂ := fun x b => character n x (-↑b) * c⁻¹
  have hUV : U * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ x : ↥A, character n x i * (character n x (-↑j) * c⁻¹)) = _
    simp_rw [← mul_assoc, character_mul_neg]
    rw [← Finset.sum_mul, A.sum_coe_sort (fun x => character n x (↑i - ↑j)), Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [sub_self, character_zero_right, Finset.sum_const, nsmul_one, ite_true]
      exact mul_inv_cancel₀ hc
    · have hval : (i : ZMod n) ≠ (j : ZMod n) := fun hv => hij (Subtype.ext hv)
      rw [horth i i.property j j.property hval, zero_mul, ite_eq_right hij]
  have hr := Matrix.rank_mul_le_left U V
  rw [hUV, Matrix.rank_one] at hr
  have hrank := hr.trans U.rank_le_card_width
  simpa using hrank

/-- The spectrum relation is symmetric for every positive cyclic modulus. -/
theorem isSpectrum_swap {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (h : IsSpectrum n A B) : IsSpectrum n B A := by
  classical
  rcases h with ⟨hcard, horth⟩
  refine ⟨hcard.symm, ?_⟩
  by_cases hA : A.card = 0
  · have hA' := Finset.card_eq_zero.mp hA
    intro x hx
    simp [hA'] at hx
  let c : ℂ := A.card
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hA
  let U : Matrix ↥B ↥A ℂ := fun b x => character n x b
  let V : Matrix ↥A ↥B ℂ := fun x b => character n x (-↑b) * c⁻¹
  have hUV : U * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ x : ↥A, character n x i * (character n x (-↑j) * c⁻¹)) = _
    simp_rw [← mul_assoc, character_mul_neg]
    rw [← Finset.sum_mul, A.sum_coe_sort (fun x => character n x (↑i - ↑j)), Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [sub_self, character_zero_right, Finset.sum_const, nsmul_one, ite_true]
      exact mul_inv_cancel₀ hc
    · have hval : (i : ZMod n) ≠ (j : ZMod n) := fun hv => hij (Subtype.ext hv)
      rw [horth i i.property j j.property hval, zero_mul, ite_eq_right hij]
  have hcards : Fintype.card ↥B = Fintype.card ↥A := by simpa using hcard
  have hVU : V * U = 1 := (Matrix.mul_eq_one_comm_of_card_eq ↥B ↥A ℂ hcards).mp hUV
  intro x hx y hy hxy
  let i : ↥A := ⟨y, hy⟩
  let j : ↥A := ⟨x, hx⟩
  have hij : i ≠ j := fun he => hxy (congrArg Subtype.val he).symm
  have hentry := congrArg (fun M : Matrix ↥A ↥A ℂ => M i j) hVU
  change (V * U) i j = (1 : Matrix ↥A ↥A ℂ) i j at hentry
  rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right hij] at hentry
  change (∑ b : ↥B, (character n y (-↑b) * c⁻¹) * character n x b) = 0 at hentry
  have hterm (b : ↥B) :
      (character n y (-↑b) * c⁻¹) * character n x b = character n b (x - y) * c⁻¹ := by
    rw [character_comm n y (-↑b), character_neg_left, character_comm n x b]
    rw [mul_right_comm, mul_comm (character n b (-y)), character_mul_neg]
  simp_rw [hterm] at hentry
  rw [← Finset.sum_mul, B.sum_coe_sort (fun b => character n b (x - y))] at hentry
  exact (mul_eq_zero.mp hentry).resolve_right (inv_ne_zero hc)

/-- Either orientation can be used without changing the spectral-pair property. -/
theorem isSpectrum_comm {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} :
    IsSpectrum n A B ↔ IsSpectrum n B A :=
  ⟨isSpectrum_swap, isSpectrum_swap⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.character_eq_stdAddChar
#print axioms FugledeP2Q2R.isSpectrum_swap
#print axioms FugledeP2Q2R.isSpectrum_comm
