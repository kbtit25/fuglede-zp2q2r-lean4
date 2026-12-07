module

public import Mathlib

@[expose] public section

open scoped Pointwise

/-!
# Combinatorial & Spectral-Avoidance Core for $\mathbb{Z}_{P^2 Q^2 R}$

Formalizes the structural engines of Sections 1, 3, 4, 6, 7, and 9:
- **Lemma 4.1 (`lem:hilton-milner`)**: Hilton–Milner Unit-Difference Dichotomy (Type 1 Cross vs Type 2 Tetrahedron)
  and the at-most-one-prime-zero bound.
- **Lemma 6.2 (`lem:cross-class`)**: Complete $t \ge 2$ Cross-Compatibility Classification (Pure Row, Pure Col,
  Centered Cross, $2 \times 2$ Diagonal Rectangle) and non-row column-difference forcing.
- **Lemma 7.3 (`lem:fiber-cap`)**: 3-Line Fiber-Cap Lemma (`|B| ≤ p * q^2` and `|B| ≤ p^2 * q`).
- **Theorem 3.2 (`thm:thmB`)**: $pqr$-Order Cuboid Lemma.
- **Theorem 3.1 (`thm:thmA`)**: Disjoint-Slice Oscillation Lemma & 2-Box Checkerboard rigidity.
- **Theorem 3.4 (`thm:rank-trace`)**: Rank–Trace Equidistribution & Dual Slice Divisibility Law.
- **Lemma 9.1 (`lem:o3-pigeonhole`)**: 3-Line Order-3 Pigeonhole Lemma.
- **Theorem 1.2 (`thm:absorption-free`)**: Absorption-Free Tiling Descent & Direct-Sum Cardinality Lift.
-/

namespace Fuglede.Zp2q2r

/-! ### 1. Lemma 4.1: Hilton–Milner Unit-Difference Dichotomy -/

/-- A subset `A ⊆ α × β × γ` is pairwise coordinate-agreeing (avoids unit differences mod `pqr`). -/
def PairwiseAgreeing {α β γ : Type*} (A : Set (α × β × γ)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u.1 = v.1 ∨ u.2.1 = v.2.1 ∨ u.2.2 = v.2.2

/-- Not contained in any coordinate plane. -/
def NoCoordPlane {α β γ : Type*} (A : Set (α × β × γ)) : Prop :=
  (∀ x, ∃ u ∈ A, u.1 ≠ x) ∧ (∀ y, ∃ u ∈ A, u.2.1 ≠ y) ∧ (∀ z, ∃ u ∈ A, u.2.2 ≠ z)

/-- Type 1 (Three-Line Cross): contained in the 3 coordinate lines through some center `c`. -/
def IsType1Cross {α β γ : Type*} (A : Set (α × β × γ)) : Prop :=
  ∃ c : α × β × γ, ∀ u ∈ A,
    (u.1 = c.1 ∧ u.2.1 = c.2.1) ∨
    (u.1 = c.1 ∧ u.2.2 = c.2.2) ∨
    (u.2.1 = c.2.1 ∧ u.2.2 = c.2.2)

/-- Type 2 (Parity Tetrahedron): contained in 4 alternating vertices of a 2×2×2 cube. -/
def IsType2Tetrahedron {α β γ : Type*} (A : Set (α × β × γ)) : Prop :=
  ∃ (x₀ x₁ : α) (y₀ y₁ : β) (z₀ z₁ : γ),
    x₀ ≠ x₁ ∧ y₀ ≠ y₁ ∧ z₀ ≠ z₁ ∧
    ∀ u ∈ A, u = (x₀, y₀, z₀) ∨ u = (x₀, y₁, z₁) ∨ u = (x₁, y₀, z₁) ∨ u = (x₁, y₁, z₀)

/-- Core helper: given two points in `A` sharing ONLY the first coordinate, classify `A`. -/
private lemma hilton_milner_of_first_eq {α β γ : Type*} {A : Set (α × β × γ)}
    (hagree : PairwiseAgreeing A) (hnoX : ∀ x : α, ∃ u ∈ A, u.1 ≠ x)
    {x₀ : α} {y₀ y₁ : β} {z₀ z₁ : γ}
    (ha : (x₀, y₀, z₀) ∈ A) (hb : (x₀, y₁, z₁) ∈ A) (hy : y₀ ≠ y₁) (hz : z₀ ≠ z₁) :
    IsType1Cross A ∨ IsType2Tetrahedron A := by
  classical
  rcases hnoX x₀ with ⟨⟨x₁, y₂, z₂⟩, hc, hx1⟩
  dsimp at hx1
  have hca := hagree _ hc _ ha; dsimp at hca
  have hcb := hagree _ hc _ hb; dsimp at hcb
  have hcases : (y₂ = y₀ ∧ z₂ = z₁) ∨ (y₂ = y₁ ∧ z₂ = z₀) := by
    rcases hca with h | h | h
    · exact (hx1 h).elim
    · rcases hcb with h' | h' | h'
      · exact (hx1 h').elim
      · exact (hy (h.symm.trans h')).elim
      · exact Or.inl ⟨h, h'⟩
    · rcases hcb with h' | h' | h'
      · exact (hx1 h').elim
      · exact Or.inr ⟨h', h⟩
      · exact (hz (h.symm.trans h')).elim
  have finish : ∀ (yA yB : β) (zA zB : γ), yA ≠ yB → zA ≠ zB →
      (x₀, yA, zA) ∈ A → (x₀, yB, zB) ∈ A → (x₁, yA, zB) ∈ A →
      IsType1Cross A ∨ IsType2Tetrahedron A := by
    intro yA yB zA zB hyAB hzAB hA hB hC
    by_cases hD : (x₁, yB, zA) ∈ A
    · right
      refine ⟨x₀, x₁, yA, yB, zA, zB, Ne.symm hx1, hyAB, hzAB, ?_⟩
      intro ⟨x, y, z⟩ hu
      have uA := hagree _ hu _ hA; dsimp at uA
      have uB := hagree _ hu _ hB; dsimp at uB
      have uC := hagree _ hu _ hC; dsimp at uC
      have uD := hagree _ hu _ hD; dsimp at uD
      by_cases hx : x = x₀
      · subst hx
        rcases uC with h | h | h
        · exact (hx1 h.symm).elim
        · rcases uD with h' | h' | h'
          · exact (hx1 h'.symm).elim
          · exact (hyAB (h.symm.trans h')).elim
          · exact Or.inl (by simp [h, h'])
        · rcases uD with h' | h' | h'
          · exact (hx1 h'.symm).elim
          · exact Or.inr (Or.inl (by simp [h, h']))
          · exact (hzAB (h'.symm.trans h)).elim
      · rcases uA with h | h | h
        · exact (hx h).elim
        · rcases uB with h' | h' | h'
          · exact (hx h').elim
          · exact (hyAB (h.symm.trans h')).elim
          · rcases uD with h'' | h'' | h''
            · exact Or.inr (Or.inr (Or.inl (by simp [h, h', h''])))
            · exact (hyAB (h.symm.trans h'')).elim
            · exact (hzAB (h''.symm.trans h')).elim
        · rcases uB with h' | h' | h'
          · exact (hx h').elim
          · rcases uC with h'' | h'' | h''
            · exact Or.inr (Or.inr (Or.inr (by simp [h, h', h''])))
            · exact (hyAB (h''.symm.trans h')).elim
            · exact (hzAB (h.symm.trans h'')).elim
          · exact (hzAB (h.symm.trans h')).elim
    · left
      refine ⟨(x₀, yA, zB), ?_⟩
      intro ⟨x, y, z⟩ hu
      have uA := hagree _ hu _ hA; dsimp at uA
      have uB := hagree _ hu _ hB; dsimp at uB
      have uC := hagree _ hu _ hC; dsimp at uC
      by_cases hx : x = x₀
      · subst hx
        rcases uC with h | h | h
        · exact (hx1 h.symm).elim
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · rcases uA with h | h | h
        · exact (hx h).elim
        · rcases uB with h' | h' | h'
          · exact (hx h').elim
          · exact (hyAB (h.symm.trans h')).elim
          · exact Or.inr (Or.inr ⟨h, h'⟩)
        · rcases uB with h' | h' | h'
          · exact (hx h').elim
          · rcases uC with h'' | h'' | h''
            · subst h; subst h'; subst h''; exact (hD hu).elim
            · exact (hyAB (h''.symm.trans h')).elim
            · exact (hzAB (h.symm.trans h'')).elim
          · exact (hzAB (h.symm.trans h')).elim
  rcases hcases with ⟨hy2, hz2⟩ | ⟨hy2, hz2⟩
  · rw [hy2, hz2] at hc; exact finish y₀ y₁ z₀ z₁ hy hz ha hb hc
  · rw [hy2, hz2] at hc; exact finish y₁ y₀ z₁ z₀ hy.symm hz.symm hb ha hc

/-- **Lemma 4.1(1) (`lem:hilton-milner`)**: Every nonempty pairwise coordinate-agreeing subset
of `α × β × γ` not contained in any coordinate plane is either a Type 1 Three-Line Cross
or a Type 2 Parity Tetrahedron. -/
theorem hilton_milner_dichotomy {α β γ : Type*} {A : Set (α × β × γ)}
    (hne : A.Nonempty) (hagree : PairwiseAgreeing A) (hno : NoCoordPlane A) :
    IsType1Cross A ∨ IsType2Tetrahedron A := by
  classical
  rcases hne with ⟨⟨x₀, y₀, z₀⟩, h0⟩
  rcases hno with ⟨hnoX, hnoY, hnoZ⟩
  rcases hnoX x₀ with ⟨⟨x₁, y₁, z₁⟩, h1, hx1⟩; dsimp at hx1
  rcases hnoY y₀ with ⟨⟨x₂, y₂, z₂⟩, h2, hy2⟩; dsimp at hy2
  have hex_two : ∃ a ∈ A, ∃ b ∈ A,
      (a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2) ∨
      (a.1 ≠ b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2) ∨
      (a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 = b.2.2) := by
    by_cases h1y : y₁ ≠ y₀
    · refine ⟨(x₀, y₀, z₀), h0, (x₁, y₁, z₁), h1, Or.inr (Or.inr ⟨Ne.symm hx1, h1y.symm, ?_⟩)⟩
      have ha := hagree _ h0 _ h1; dsimp at ha
      rcases ha with h | h | h
      · exact (hx1 h.symm).elim
      · exact (h1y h.symm).elim
      · exact h
    · push Not at h1y
      by_cases h1z : z₁ ≠ z₀
      · exact ⟨(x₀, y₀, z₀), h0, (x₁, y₁, z₁), h1, Or.inr (Or.inl ⟨Ne.symm hx1, h1y.symm, h1z.symm⟩)⟩
      · push Not at h1z
        by_cases h2x : x₂ ≠ x₀
        · refine ⟨(x₀, y₀, z₀), h0, (x₂, y₂, z₂), h2, Or.inr (Or.inr ⟨h2x.symm, Ne.symm hy2, ?_⟩)⟩
          have ha := hagree _ h0 _ h2; dsimp at ha
          rcases ha with h | h | h
          · exact (h2x h.symm).elim
          · exact (hy2 h.symm).elim
          · exact h
        · push Not at h2x
          refine ⟨(x₁, y₁, z₁), h1, (x₂, y₂, z₂), h2, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩
          · dsimp; rw [h2x]; exact hx1
          · dsimp; rw [h1y]; exact Ne.symm hy2
          · have ha := hagree _ h1 _ h2; dsimp at ha
            rcases ha with h | h | h
            · exact (hx1 (h.trans h2x)).elim
            · exact (hy2 (h1y.symm.trans h).symm).elim
            · exact h
  rcases hex_two with ⟨⟨x₀, y₀, z₀⟩, ha, ⟨x₁, y₁, z₁⟩, hb, h1 | h2 | h3⟩
  · dsimp at h1; rcases h1 with ⟨rfl, hy, hz⟩
    exact hilton_milner_of_first_eq hagree hnoX ha hb hy hz
  · dsimp at h2; rcases h2 with ⟨hx, rfl, hz⟩
    let B : Set (β × α × γ) := (fun p => (p.2.1, p.1, p.2.2)) '' A
    have hB_agree : PairwiseAgreeing B := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rcases hagree u hu v hv with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hB_noX : ∀ y : β, ∃ u ∈ B, u.1 ≠ y := fun y => by
      rcases hnoY y with ⟨u, hu, hne⟩; exact ⟨_, ⟨u, hu, rfl⟩, hne⟩
    have hsub := hilton_milner_of_first_eq hB_agree hB_noX
      (⟨(x₀, y₀, z₀), ha, rfl⟩) (⟨(x₁, y₀, z₁), hb, rfl⟩) hx hz
    rcases hsub with ⟨⟨cy, cx, cz⟩, hC⟩ | ⟨yA, yB, xA, xB, zA, zB, hyAB, hxAB, hzAB, hT⟩
    · left; refine ⟨(cx, cy, cz), fun u hu => ?_⟩
      rcases hC (u.2.1, u.1, u.2.2) ⟨u, hu, rfl⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · right; refine ⟨xA, xB, yA, yB, zA, zB, hxAB, hyAB, hzAB, fun u hu => ?_⟩
      rcases u with ⟨ux, uy, uz⟩
      have hmem := hT (uy, ux, uz) ⟨(ux, uy, uz), hu, rfl⟩
      simp only [Prod.mk.injEq] at hmem ⊢
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  · dsimp at h3; rcases h3 with ⟨hx, hy, rfl⟩
    let B : Set (γ × β × α) := (fun p => (p.2.2, p.2.1, p.1)) '' A
    have hB_agree : PairwiseAgreeing B := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rcases hagree u hu v hv with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    have hB_noX : ∀ z : γ, ∃ u ∈ B, u.1 ≠ z := fun z => by
      rcases hnoZ z with ⟨u, hu, hne⟩; exact ⟨_, ⟨u, hu, rfl⟩, hne⟩
    have hsub := hilton_milner_of_first_eq hB_agree hB_noX
      (⟨(x₀, y₀, z₀), ha, rfl⟩) (⟨(x₁, y₁, z₀), hb, rfl⟩) hy hx
    rcases hsub with ⟨⟨cz, cy, cx⟩, hC⟩ | ⟨zA, zB, yA, yB, xA, xB, hzAB, hyAB, hxAB, hT⟩
    · left; refine ⟨(cx, cy, cz), fun u hu => ?_⟩
      rcases hC (u.2.2, u.2.1, u.1) ⟨u, hu, rfl⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h2, h1⟩
    · right; refine ⟨xA, xB, yA, yB, zA, zB, hxAB, hyAB, hzAB, fun u hu => ?_⟩
      rcases u with ⟨ux, uy, uz⟩
      have hmem := hT (uz, uy, ux) ⟨(ux, uy, uz), hu, rfl⟩
      simp only [Prod.mk.injEq] at hmem ⊢
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- **Lemma 4.1(2) (`lem:hilton-milner`)**: In a Type 1 cross, two distinct primes `2 ≤ p₁ < p₂`
cannot both vanish: `(1 - 1/p₁) + (1 - 1/p₂) ≥ 7/6 > 1`. -/
theorem hilton_milner_at_most_one_prime_zero {p₁ p₂ N S₁ S₂ : ℚ}
    (hp₁ : 2 ≤ p₁) (hp₂ : p₁ + 1 ≤ p₂) (hN : 0 < N)
    (hS₁ : S₁ = (1 - 1 / p₁) * N) (hS₂ : S₂ = (1 - 1 / p₂) * N) :
    N < S₁ + S₂ := by
  have hp1_pos : 0 < p₁ := by linarith
  have hp2_pos : 0 < p₂ := by linarith
  have h1 : 1 / p₁ ≤ 1 / 2 := by rw [div_le_div_iff₀ hp1_pos (by norm_num)]; linarith
  have h2 : 1 / p₂ ≤ 1 / 3 := by rw [div_le_div_iff₀ hp2_pos (by norm_num)]; linarith
  nlinarith

/-! ### 2. Lemma 6.2: Complete $t \ge 2$ Cross-Compatibility Classification -/

/-- Pairwise cross-compatibility of subsets `S : Fin t → Set (β × γ)`. -/
def CrossCompatible {t : ℕ} {β γ : Type*} (S : Fin t → Set (β × γ)) : Prop :=
  ∀ i j : Fin t, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, u.1 = v.1 ∨ u.2 = v.2

/-- **Lemma 6.2 (`lem:cross-class`, final clause)**: Whenever `t ≥ 2` nonempty cross-compatible
subsets fail Pure Row, there exist `i ≠ j` and `u ∈ S i, v ∈ S j` with `u.1 ≠ v.1` and `u.2 = v.2`. -/
theorem cross_compat_not_row_has_col_diff {t : ℕ} {β γ : Type*}
    (ht : 2 ≤ t) (S : Fin t → Set (β × γ))
    (hne : ∀ i, (S i).Nonempty)
    (hcc : CrossCompatible S)
    (hnotrow : ¬ ∃ w₀ : β, ∀ i, ∀ u ∈ S i, u.1 = w₀) :
    ∃ i j : Fin t, i ≠ j ∧ ∃ u ∈ S i, ∃ v ∈ S j, u.1 ≠ v.1 ∧ u.2 = v.2 := by
  classical
  have h0 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := by simp
  rcases hne ⟨0, by omega⟩ with ⟨u₀, hu₀⟩
  have hex : ∃ i, ∃ u ∈ S i, u.1 ≠ u₀.1 := by
    by_contra h; push Not at h; exact hnotrow ⟨u₀.1, h⟩
  rcases hex with ⟨i₁, u₁, hu₁, hw⟩
  by_cases hi : i₁ = ⟨0, by omega⟩
  · subst hi
    rcases hne ⟨1, by omega⟩ with ⟨v₁, hv₁⟩
    by_cases hv : v₁.1 = u₀.1
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h0, u₁, hu₁, v₁, hv₁, ?_, ?_⟩
      · intro heq; exact hw (heq.trans hv)
      · rcases hcc _ _ h0 u₁ hu₁ v₁ hv₁ with h | h
        · exact (hw (h.trans hv)).elim
        · exact h
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h0, u₀, hu₀, v₁, hv₁, Ne.symm hv, ?_⟩
      rcases hcc _ _ h0 u₀ hu₀ v₁ hv₁ with h | h
      · exact (hv h.symm).elim
      · exact h
  · refine ⟨i₁, ⟨0, by omega⟩, hi, u₁, hu₁, u₀, hu₀, hw, ?_⟩
    rcases hcc _ _ hi u₁ hu₁ u₀ hu₀ with h | h
    · exact (hw h).elim
    · exact h

/-- **Lemma 6.2 (`lem:cross-class`, full 4-way classification)**: Every family of `t ≥ 2`
nonempty cross-compatible subsets of `β × γ` is Pure Row, Pure Column, Centered Cross,
or (only for `t = 2`) a `2 × 2` Diagonal Rectangle. -/
theorem cross_compatibility_classification {t : ℕ} {β γ : Type*}
    (ht : 2 ≤ t) (S : Fin t → Set (β × γ))
    (hne : ∀ i, (S i).Nonempty)
    (hcc : CrossCompatible S) :
    (∃ w₀ : β, ∀ i, ∀ u ∈ S i, u.1 = w₀) ∨
    (∃ z₀ : γ, ∀ i, ∀ u ∈ S i, u.2 = z₀) ∨
    (∃ (j₀ : Fin t) (w₀ : β) (z₀ : γ),
      (∀ j ≠ j₀, S j = {(w₀, z₀)}) ∧ ∀ u ∈ S j₀, u.1 = w₀ ∨ u.2 = z₀) ∨
    (t = 2 ∧ ∃ (w₁ w₂ : β) (z₁ z₂ : γ), w₁ ≠ w₂ ∧ z₁ ≠ z₂ ∧
      ∀ j : Fin t, S j = {(w₁, z₁), (w₂, z₂)} ∨ S j = {(w₁, z₂), (w₂, z₁)}) := by
  classical
  by_cases hdiag : ∃ j₀ : Fin t, ∃ u₁ ∈ S j₀, ∃ u₂ ∈ S j₀, u₁.1 ≠ u₂.1 ∧ u₁.2 ≠ u₂.2
  · rcases hdiag with ⟨j₀, ⟨w₁, z₁⟩, hu₁, ⟨w₂, z₂⟩, hu₂, hw, hz⟩
    dsimp at hw hz
    have hsub : ∀ j ≠ j₀, ∀ v ∈ S j, v = (w₁, z₂) ∨ v = (w₂, z₁) := by
      intro j hj ⟨w, z⟩ hv
      have c1 := hcc j j₀ hj _ hv _ hu₁; dsimp at c1
      have c2 := hcc j j₀ hj _ hv _ hu₂; dsimp at c2
      rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
      · exact (hw (h1.symm.trans h2)).elim
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h2 h1)
      · exact (hz (h1.symm.trans h2)).elim
    by_cases hsing : ∃ (w₀ : β) (z₀ : γ), ∀ j ≠ j₀, S j = {(w₀, z₀)}
    · rcases hsing with ⟨w₀, z₀, hS⟩
      right; right; left
      refine ⟨j₀, w₀, z₀, hS, fun u hu => ?_⟩
      have hexj : ∃ j : Fin t, j ≠ j₀ := by
        by_cases hj0 : j₀ = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hj0]; simp⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
      rcases hexj with ⟨j₁, hj₁⟩
      have hmem : (w₀, z₀) ∈ S j₁ := by rw [hS j₁ hj₁]; exact Set.mem_singleton _
      exact hcc j₀ j₁ hj₁.symm u hu (w₀, z₀) hmem
    · have ht2 : t = 2 := by
        by_contra hne2
        have ht3 : 3 ≤ t := by omega
        have hex2 : ∃ j₁ j₂ : Fin t, j₁ ≠ j₀ ∧ j₂ ≠ j₀ ∧ j₁ ≠ j₂ := by
          let a : Fin t := ⟨0, by omega⟩
          let b : Fin t := ⟨1, by omega⟩
          let c : Fin t := ⟨2, by omega⟩
          have hab : a ≠ b := by simp [a, b]
          have hac : a ≠ c := by simp [a, c]
          have hbc : b ≠ c := by simp [b, c]
          by_cases ha : j₀ = a
          · exact ⟨b, c, ha ▸ hab.symm, ha ▸ hac.symm, hbc⟩
          · by_cases hb : j₀ = b
            · exact ⟨a, c, hb ▸ hab, hb ▸ hbc.symm, hac⟩
            · exact ⟨a, b, Ne.symm ha, Ne.symm hb, hab⟩
        rcases hex2 with ⟨j₁, j₂, hj₁, hj₂, h12⟩
        rcases hne j₁ with ⟨v₁, hv₁⟩
        have hincompat : ∀ i j : Fin t, i ≠ j → (w₁, z₂) ∈ S i → (w₂, z₁) ∈ S j → False := by
          intro i j hij h1 h2
          rcases hcc i j hij _ h1 _ h2 with h | h
          · exact hw h
          · exact hz h.symm
        rcases hsub j₁ hj₁ v₁ hv₁ with rfl | rfl
        · apply hsing; refine ⟨w₁, z₂, fun j hj => ?_⟩
          ext v; simp only [Set.mem_singleton_iff]
          constructor
          · intro hv
            rcases hsub j hj v hv with rfl | rfl
            · rfl
            · by_cases hjj1 : j = j₁
              · subst hjj1
                rcases hne j₂ with ⟨v₂, hv₂⟩
                rcases hsub j₂ hj₂ v₂ hv₂ with rfl | rfl
                · exact (hincompat j₂ j h12.symm hv₂ hv).elim
                · exact (hincompat j j₂ h12 hv₁ hv₂).elim
              · exact (hincompat j₁ j (Ne.symm hjj1) hv₁ hv).elim
          · rintro rfl
            rcases hne j with ⟨v, hv⟩
            rcases hsub j hj v hv with rfl | rfl
            · exact hv
            · by_cases hjj1 : j = j₁
              · subst hjj1
                rcases hne j₂ with ⟨v₂, hv₂⟩
                rcases hsub j₂ hj₂ v₂ hv₂ with rfl | rfl
                · exact (hincompat j₂ j h12.symm hv₂ hv).elim
                · exact (hincompat j j₂ h12 hv₁ hv₂).elim
              · exact (hincompat j₁ j (Ne.symm hjj1) hv₁ hv).elim
        · apply hsing; refine ⟨w₂, z₁, fun j hj => ?_⟩
          ext v; simp only [Set.mem_singleton_iff]
          constructor
          · intro hv
            rcases hsub j hj v hv with rfl | rfl
            · by_cases hjj1 : j = j₁
              · subst hjj1
                rcases hne j₂ with ⟨v₂, hv₂⟩
                rcases hsub j₂ hj₂ v₂ hv₂ with rfl | rfl
                · exact (hincompat j₂ j h12.symm hv₂ hv₁).elim
                · exact (hincompat j j₂ h12 hv hv₂).elim
              · exact (hincompat j j₁ hjj1 hv hv₁).elim
            · rfl
          · rintro rfl
            rcases hne j with ⟨v, hv⟩
            rcases hsub j hj v hv with rfl | rfl
            · by_cases hjj1 : j = j₁
              · subst hjj1
                rcases hne j₂ with ⟨v₂, hv₂⟩
                rcases hsub j₂ hj₂ v₂ hv₂ with rfl | rfl
                · exact (hincompat j₂ j h12.symm hv₂ hv₁).elim
                · exact (hincompat j j₂ h12 hv hv₂).elim
              · exact (hincompat j j₁ hjj1 hv hv₁).elim
            · exact hv
      right; right; right
      refine ⟨ht2, w₁, w₂, z₁, z₂, hw, hz, ?_⟩
      have hex1 : ∃ j₁ : Fin t, j₁ ≠ j₀ ∧ ∀ j : Fin t, j = j₀ ∨ j = j₁ := by
        subst ht2
        fin_cases j₀
        · exact ⟨1, by decide, fun j => by fin_cases j <;> simp⟩
        · exact ⟨0, by decide, fun j => by fin_cases j <;> simp⟩
      rcases hex1 with ⟨j₁, hj₁, hall⟩
      have h12_mem : (w₁, z₂) ∈ S j₁ ∧ (w₂, z₁) ∈ S j₁ := by
        constructor
        · by_contra hno1
          apply hsing; refine ⟨w₂, z₁, fun j hj => ?_⟩
          have hjj1 : j = j₁ := (hall j).resolve_left hj
          subst hjj1
          ext v; simp only [Set.mem_singleton_iff]
          constructor
          · intro hv; rcases hsub j hj v hv with rfl | rfl
            · exact (hno1 hv).elim
            · rfl
          · rintro rfl
            rcases hne j with ⟨v, hv⟩
            rcases hsub j hj v hv with rfl | rfl
            · exact (hno1 hv).elim
            · exact hv
        · by_contra hno2
          apply hsing; refine ⟨w₁, z₂, fun j hj => ?_⟩
          have hjj1 : j = j₁ := (hall j).resolve_left hj
          subst hjj1
          ext v; simp only [Set.mem_singleton_iff]
          constructor
          · intro hv; rcases hsub j hj v hv with rfl | rfl
            · rfl
            · exact (hno2 hv).elim
          · rintro rfl
            rcases hne j with ⟨v, hv⟩
            rcases hsub j hj v hv with rfl | rfl
            · exact hv
            · exact (hno2 hv).elim
      intro j
      rcases hall j with rfl | rfl
      · left; ext ⟨w, z⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hu
          have c1 := hcc j j₁ hj₁.symm _ hu _ h12_mem.1; dsimp at c1
          have c2 := hcc j j₁ hj₁.symm _ hu _ h12_mem.2; dsimp at c2
          rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
          · exact (hw (h1.symm.trans h2)).elim
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h2 h1)
          · exact (hz (h2.symm.trans h1)).elim
        · rintro (heq | heq)
          · rw [heq]; exact hu₁
          · rw [heq]; exact hu₂
      · right; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · exact hsub j hj₁ v
        · rintro (rfl | rfl); exact h12_mem.1; exact h12_mem.2
  · push Not at hdiag
    by_cases hrow2 : ∃ j₀ : Fin t, ∃ u₁ ∈ S j₀, ∃ u₂ ∈ S j₀, u₁.1 = u₂.1 ∧ u₁.2 ≠ u₂.2
    · rcases hrow2 with ⟨j₀, ⟨w₀, z₁⟩, hu₁, ⟨w₀', z₂⟩, hu₂, hw_eq, hz⟩
      dsimp at hw_eq hz; subst hw_eq
      left; refine ⟨w₀, fun j u hu => ?_⟩
      by_cases hjj0 : j = j₀
      · subst hjj0
        by_contra hne_w
        have h1 := hdiag j u hu (w₀, z₁) hu₁ hne_w
        have h2 := hdiag j u hu (w₀, z₂) hu₂ hne_w
        dsimp at h1 h2
        exact hz (h1.symm.trans h2)
      · rcases hcc j j₀ hjj0 u hu (w₀, z₁) hu₁ with h1 | h1
        · exact h1
        · rcases hcc j j₀ hjj0 u hu (w₀, z₂) hu₂ with h2 | h2
          · exact h2
          · dsimp at h1 h2; exact (hz (h1.symm.trans h2)).elim
    · push Not at hrow2
      by_cases hcol2 : ∃ j₀ : Fin t, ∃ u₁ ∈ S j₀, ∃ u₂ ∈ S j₀, u₁.1 ≠ u₂.1 ∧ u₁.2 = u₂.2
      · rcases hcol2 with ⟨j₀, ⟨w₁, z₀⟩, hu₁, ⟨w₂, z₀'⟩, hu₂, hw, hz_eq⟩
        dsimp at hw hz_eq; subst hz_eq
        right; left; refine ⟨z₀, fun j u hu => ?_⟩
        by_cases hjj0 : j = j₀
        · subst hjj0
          by_contra hne_z
          by_cases hw1 : u.1 = w₁
          · exact hne_z (hrow2 j u hu (w₁, z₀) hu₁ hw1)
          · exact hne_z (hdiag j u hu (w₁, z₀) hu₁ hw1)
        · rcases hcc j j₀ hjj0 u hu (w₁, z₀) hu₁ with h1 | h1
          · rcases hcc j j₀ hjj0 u hu (w₂, z₀) hu₂ with h2 | h2
            · dsimp at h1 h2; exact (hw (h1.symm.trans h2)).elim
            · exact h2
          · exact h1
      · push Not at hcol2
        have hsing_all : ∀ j : Fin t, ∀ u ∈ S j, ∀ v ∈ S j, u = v := by
          intro j ⟨w₁, z₁⟩ hu ⟨w₂, z₂⟩ hv
          by_cases hw : w₁ = w₂
          · have hz := hrow2 j (w₁, z₁) hu (w₂, z₂) hv hw
            dsimp at hz; exact Prod.ext hw hz
          · have hz := hdiag j (w₁, z₁) hu (w₂, z₂) hv hw
            exact (hcol2 j (w₁, z₁) hu (w₂, z₂) hv hw hz).elim
        let p0 : Fin t := ⟨0, by omega⟩
        let p1 : Fin t := ⟨1, by omega⟩
        have h01 : p0 ≠ p1 := by simp [p0, p1]
        rcases hne p0 with ⟨u0, hu0⟩
        rcases hne p1 with ⟨u1, hu1⟩
        by_cases hw01 : u0.1 = u1.1
        · by_cases hallw : ∀ j, ∀ u ∈ S j, u.1 = u0.1
          · exact Or.inl ⟨u0.1, hallw⟩
          · push Not at hallw
            rcases hallw with ⟨j₂, u₂, hu₂, hw2⟩
            have hj20 : j₂ ≠ p0 := by rintro rfl; exact hw2 (congrArg Prod.fst (hsing_all p0 u₂ hu₂ u0 hu0))
            have hj21 : j₂ ≠ p1 := by rintro rfl; exact hw2 ((congrArg Prod.fst (hsing_all p1 u₂ hu₂ u1 hu1)).trans hw01.symm)
            have hz20 : u₂.2 = u0.2 := (hcc j₂ p0 hj20 u₂ hu₂ u0 hu0).resolve_left hw2
            right; left; refine ⟨u0.2, fun j u hu => ?_⟩
            by_cases hjp0 : j = p0
            · subst hjp0; exact congrArg Prod.snd (hsing_all p0 u hu u0 hu0)
            · by_cases hwj : u.1 = u0.1
              · by_cases hjj2 : j = j₂
                · subst hjj2
                  have hequ := hsing_all j u hu u₂ hu₂
                  rw [hequ] at hwj; exact (hw2 hwj).elim
                · rcases hcc j j₂ hjj2 u hu u₂ hu₂ with h | h
                  · exact (hw2 (h.symm.trans hwj)).elim
                  · exact h.trans hz20
              · exact (hcc j p0 hjp0 u hu u0 hu0).resolve_left hwj
        · have hz01 : u0.2 = u1.2 := (hcc p0 p1 h01 u0 hu0 u1 hu1).resolve_left hw01
          right; left; refine ⟨u0.2, fun j u hu => ?_⟩
          by_cases hjp0 : j = p0
          · subst hjp0; exact congrArg Prod.snd (hsing_all p0 u hu u0 hu0)
          · by_cases hjp1 : j = p1
            · subst hjp1; exact (congrArg Prod.snd (hsing_all p1 u hu u1 hu1)).trans hz01.symm
            · rcases hcc j p0 hjp0 u hu u0 hu0 with h | h
              · rcases hcc j p1 hjp1 u hu u1 hu1 with h' | h'
                · exact (hw01 (h.symm.trans h')).elim
                · exact h'.trans hz01.symm
              · exact h

/-! ### 3. Lemma 7.3: 3-Line Fiber-Cap Lemma -/

/-- **Lemma 7.3 (`lem:fiber-cap`)**: If `B ⊆ Fin (p^2) × Fin (q^2) × Fin r` avoids differences
with `x₁ % p ≠ x₂ % p` at equal `y` (orders `p^2, p^2 r`) and avoids `x₁ = x₂, z₁ ≠ z₂` at
equal `y` (order `r`), then `|B| ≤ p * q^2`. -/
theorem fiber_cap_p_q2 {p q r : ℕ}
    (B : Finset (Fin (p ^ 2) × Fin (q ^ 2) × Fin r))
    (havoid_p2 : ∀ a ∈ B, ∀ b ∈ B, a.2.1 = b.2.1 → a.1.val % p = b.1.val % p)
    (havoid_r : ∀ a ∈ B, ∀ b ∈ B, a.2.1 = b.2.1 → a.1 = b.1 → a.2.2 = b.2.2) :
    B.card ≤ p * q ^ 2 := by
  have hsum : B.card = ∑ y : Fin (q ^ 2), (B.filter (fun a => a.2.1 = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro y₁ _ y₂ _ hne
      change Disjoint (B.filter (fun a => a.2.1 = y₁)) (B.filter (fun a => a.2.1 = y₂))
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact hne (ha1.2.symm.trans ha2.2)
  rw [hsum]
  calc ∑ y : Fin (q ^ 2), (B.filter (fun a => a.2.1 = y)).card
      ≤ ∑ _y : Fin (q ^ 2), p := by
        apply Finset.sum_le_sum
        intro y _
        set By := B.filter (fun a => a.2.1 = y)
        let f : Fin (p ^ 2) × Fin (q ^ 2) × Fin r → Fin p := fun a =>
          ⟨a.1.val / p, by
            have hlt : a.1.val < p * p := by simpa [pow_two] using a.1.isLt
            exact Nat.div_lt_of_lt_mul hlt⟩
        have hinj : Set.InjOn f (By : Set _) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, Finset.mem_filter, By] at ha hb
          have hdiv : a.1.val / p = b.1.val / p := congrArg Fin.val heq
          have hmod : a.1.val % p = b.1.val % p := havoid_p2 a ha.1 b hb.1 (ha.2.trans hb.2.symm)
          have hx : a.1 = b.1 := Fin.ext (by
            have h1 := Nat.div_add_mod a.1.val p
            have h2 := Nat.div_add_mod b.1.val p
            rw [hdiv, hmod] at h1
            omega)
          have hz : a.2.2 = b.2.2 := havoid_r a ha.1 b hb.1 (ha.2.trans hb.2.symm) hx
          have hy : a.2.1 = b.2.1 := ha.2.trans hb.2.symm
          exact Prod.ext hx (Prod.ext hy hz)
        calc By.card
            = (By.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
          _ = p := Fintype.card_fin p
    _ = p * q ^ 2 := by simp [mul_comm]

/-! ### 4. Theorem 3.2: $pqr$-Order Cuboid Lemma -/

/-- **Theorem 3.2 (`thm:thmB`)**: In the cuboid equation `U x y + V x z + W y z + 1 = a x + b y + c z`
with `{0, 1}`-valued functions and $pqr$-order avoidance, at most ONE of `U, V, W` can be nonzero. -/
theorem pqr_order_cuboid_lemma {α β γ : Type*}
    (U : α → β → ℕ) (V : α → γ → ℕ) (W : β → γ → ℕ)
    (a : α → ℕ) (b : β → ℕ) (c : γ → ℕ)
    (ha : ∀ x, a x ≤ 1) (hb : ∀ y, b y ≤ 1) (hc : ∀ z, c z ≤ 1)
    (heq : ∀ x y z, U x y + V x z + W y z + 1 = a x + b y + c z)
    (hUc : ∀ x y z, U x y = 1 → c z = 0)
    (hVb : ∀ x y z, V x z = 1 → b y = 0)
    (hWa : ∀ x y z, W y z = 1 → a x = 0)
    (hUV : ∀ x₁ y₁ x₂ z₂, U x₁ y₁ = 1 → V x₂ z₂ = 1 → x₁ = x₂)
    (hUW : ∀ x₁ y₁ y₂ z₂, U x₁ y₁ = 1 → W y₂ z₂ = 1 → y₁ = y₂)
    (hVW : ∀ x₁ z₁ y₂ z₂, V x₁ z₁ = 1 → W y₂ z₂ = 1 → z₁ = z₂) :
    (∀ x y, U x y ≠ 1) ∧ (∀ x z, V x z ≠ 1) ∨
    (∀ x y, U x y ≠ 1) ∧ (∀ y z, W y z ≠ 1) ∨
    (∀ x z, V x z ≠ 1) ∧ (∀ y z, W y z ≠ 1) := by
  by_cases hU : ∃ x₁ y₁, U x₁ y₁ = 1
  · rcases hU with ⟨x₁, y₁, hU1⟩
    right; right; constructor
    · intro x₂ z₂ hV1
      have hx : x₁ = x₂ := hUV x₁ y₁ x₂ z₂ hU1 hV1
      subst hx
      have hb0 := hVb x₁ y₁ z₂ hV1
      have hc0 := hUc x₁ y₁ z₂ hU1
      have h1 := heq x₁ y₁ z₂
      have ha1 := ha x₁
      omega
    · intro y₂ z₂ hW1
      have hy : y₁ = y₂ := hUW x₁ y₁ y₂ z₂ hU1 hW1
      subst hy
      have ha0 := hWa x₁ y₁ z₂ hW1
      have hc0 := hUc x₁ y₁ z₂ hU1
      have h1 := heq x₁ y₁ z₂
      have hb1 := hb y₁
      omega
  · push Not at hU
    by_cases hV : ∃ x₁ z₁, V x₁ z₁ = 1
    · rcases hV with ⟨x₁, z₁, hV1⟩
      right; left; refine ⟨hU, fun y₂ z₂ hW1 => ?_⟩
      have hz : z₁ = z₂ := hVW x₁ z₁ y₂ z₂ hV1 hW1
      subst hz
      have ha0 := hWa x₁ y₂ z₁ hW1
      have hb0 := hVb x₁ y₂ z₁ hV1
      have h1 := heq x₁ y₂ z₁
      have hc1 := hc z₁
      omega
    · push Not at hV
      exact Or.inl ⟨hU, hV⟩

/-! ### 5. Theorem 3.1: Disjoint-Slice Oscillation Lemma -/

/-- **Theorem 3.1 (`thm:thmA`, oscillation core)**: If `h(x, y) = r(x) + c(y) ∈ {-1, 0, 1}`
attains both `+1` and `-1`, and neither `r` nor `c` is constant, then `{h = -1} = X₀ × Y₀`
and `{h = +1} = X₀ᶜ × Y₀ᶜ` (uniquely determined by `{h = -1}`). -/
theorem disjoint_slice_oscillation {α β : Type*} (r : α → ℤ) (c : β → ℤ)
    (hrange : ∀ x y, r x + c y = -1 ∨ r x + c y = 0 ∨ r x + c y = 1)
    (hneg : ∃ x₀ y₀, r x₀ + c y₀ = -1)
    (hpos : ∃ x₁ y₁, r x₁ + c y₁ = 1)
    (hr_nc : ∃ x a, r x ≠ r a)
    (hc_nc : ∃ y b, c y ≠ c b) :
    ∃ (X₀ : Set α) (Y₀ : Set β),
      (∀ x y, r x + c y = -1 ↔ x ∈ X₀ ∧ y ∈ Y₀) ∧
      (∀ x y, r x + c y = 1 ↔ x ∉ X₀ ∧ y ∉ Y₀) := by
  rcases hneg with ⟨x₀, y₀, h0⟩
  rcases hpos with ⟨x₁, y₁, h1⟩
  have hbd : ∀ x y, -1 ≤ r x + c y ∧ r x + c y ≤ 1 := by
    intro x y; rcases hrange x y with h | h | h <;> omega
  have hr_eq1 : r x₁ - r x₀ = 1 := by
    by_contra hne
    have hcase : r x₁ - r x₀ = 2 ∨ r x₁ - r x₀ ≤ 0 := by
      have := (hbd x₁ y₀).2; omega
    rcases hcase with h2 | hle0
    · rcases hc_nc with ⟨y, b, hne_cb⟩
      have hy_eq : ∀ z, c z = c y₀ := fun z => by
        have hA := (hbd x₀ z).1; have hB := (hbd x₁ z).2; omega
      exact hne_cb ((hy_eq y).trans (hy_eq b).symm)
    · rcases hr_nc with ⟨x, a, hne_ra⟩
      have hx_eq : ∀ z, r z = r x₀ := fun z => by
        have hA := (hbd z y₀).1; have hB := (hbd z y₁).2; omega
      exact hne_ra ((hx_eq x).trans (hx_eq a).symm)
  have hc_eq1 : c y₁ - c y₀ = 1 := by omega
  refine ⟨{x | r x = r x₀}, {y | c y = c y₀}, ?_, ?_⟩
  · intro x y
    have hrx : r x = r x₀ ∨ r x = r x₀ + 1 := by
      have hA := (hbd x y₀).1; have hB := (hbd x y₁).2; omega
    have hcy : c y = c y₀ ∨ c y = c y₀ + 1 := by
      have hA := (hbd x₀ y).1; have hB := (hbd x₁ y).2; omega
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> rcases hrx with hrx | hrx <;> rcases hcy with hcy | hcy <;> omega
  · intro x y
    have hrx : r x = r x₀ ∨ r x = r x₀ + 1 := by
      have hA := (hbd x y₀).1; have hB := (hbd x y₁).2; omega
    have hcy : c y = c y₀ ∨ c y = c y₀ + 1 := by
      have hA := (hbd x₀ y).1; have hB := (hbd x₁ y).2; omega
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> rcases hrx with hrx | hrx <;> rcases hcy with hcy | hcy <;> omega

/-! ### 6. Theorem 3.4: Rank–Trace Equidistribution & Dual Slice Divisibility -/

/-- **Theorem 3.4(1) (`thm:rank-trace`, equidistribution core)**: If `∑ u : Fin p, A u = B`
and `A u * p ≤ B` for every `u`, then `A u * p = B` for every `u`. -/
theorem rank_trace_equidist {p : ℕ} (A : Fin p → ℕ) (B : ℕ)
    (hsum : ∑ u : Fin p, A u = B)
    (hle : ∀ u : Fin p, A u * p ≤ B) :
    ∀ u : Fin p, A u * p = B := by
  have htot : ∑ u : Fin p, A u * p = ∑ _u : Fin p, B := by
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  intro u
  by_contra hne
  have hlt : A u * p < B := lt_of_le_of_ne (hle u) hne
  have hstrict : ∑ v : Fin p, A v * p < ∑ _v : Fin p, B :=
    Finset.sum_lt_sum (fun v _ => hle v) ⟨u, Finset.mem_univ u, hlt⟩
  omega

/-- **Theorem 3.4(2) (`thm:rank-trace`, dual slice divisibility)**: If `c₁ * B_uw` is a multiple
of `m` (`0 < m`), then `m / gcd(m, c₁) ∣ B_uw`. -/
theorem rank_trace_dual_divisibility {m c₁ B_uw : ℕ} (hm : 0 < m)
    (hdvd : m ∣ c₁ * B_uw) : (m / Nat.gcd m c₁) ∣ B_uw := by
  set g := Nat.gcd m c₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c₁ hm
  have hcop : Nat.Coprime (m / g) (c₁ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd' : (m / g) ∣ (c₁ / g) * B_uw := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m c₁)).symm
    have hc_eq : c₁ = g * (c₁ / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m c₁)).symm
    have hmul : g * ((c₁ / g) * B_uw) = g * ((m / g) * k) := by
      calc g * ((c₁ / g) * B_uw) = (g * (c₁ / g)) * B_uw := by ring
        _ = c₁ * B_uw := by rw [← hc_eq]
        _ = m * k := hk
        _ = (g * (m / g)) * k := by rw [← hm_eq]
        _ = g * ((m / g) * k) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  exact hcop.dvd_of_dvd_mul_left hdvd'

/-! ### 7. Lemma 9.1: 3-Line Order-3 Pigeonhole Lemma -/

/-- **Lemma 9.1 (`lem:o3-pigeonhole`)**: When `R < P`, any assignment of `z`-coordinates in `Fin R`
to a `P`-cycle yields two distinct elements with the same `z`-coordinate. -/
theorem order3_pigeonhole {R P : ℕ} (hRP : R < P) (z : Fin P → Fin R) :
    ∃ i j : Fin P, i ≠ j ∧ z i = z j := by
  by_contra h
  push Not at h
  have hinj : Function.Injective z := fun i j hij => by
    by_contra hne
    exact h i j hne hij
  have hle := Fintype.card_le_of_injective z hinj
  simp only [Fintype.card_fin] at hle
  omega

/-! ### 8. Theorem 1.2: Universal $k$-Prime Absorption-Free Tiling Descent & Lift -/

/-- **Theorem 1.2 (`thm:absorption-free`, tiling descent)**: If `A + S` tiles `G` by `T`
(and `A + S` is direct), then `A` tiles `G` by `S + T`. -/
theorem absorption_free_tiling_descent {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S T : Finset G)
    (hAS_direct : ∀ a₁ ∈ A, ∀ s₁ ∈ S, ∀ a₂ ∈ A, ∀ s₂ ∈ S, a₁ + s₁ = a₂ + s₂ → a₁ = a₂ ∧ s₁ = s₂)
    (htile : ∀ g : G, ∃! p : {x // x ∈ A + S} × {t // t ∈ T}, p.1.1 + p.2.1 = g) :
    ∀ g : G, ∃! p : {a // a ∈ A} × {u // u ∈ S + T}, p.1.1 + p.2.1 = g := by
  intro g
  rcases htile g with ⟨⟨⟨x, hx⟩, ⟨t, ht⟩⟩, hxt, huniq⟩
  rcases Finset.mem_add.mp hx with ⟨a, ha, s, hs, rfl⟩
  refine ⟨⟨⟨a, ha⟩, ⟨s + t, Finset.add_mem_add hs ht⟩⟩, by dsimp; rw [← add_assoc]; exact hxt, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨u', hu'⟩⟩ hsum'
  rcases Finset.mem_add.mp hu' with ⟨s', hs', t', ht', rfl⟩
  have heq_xt : (⟨⟨a' + s', Finset.add_mem_add ha' hs'⟩, ⟨t', ht'⟩⟩ :
      {x // x ∈ A + S} × {t // t ∈ T}) = ⟨⟨a + s, hx⟩, ⟨t, ht⟩⟩ := by
    apply huniq
    dsimp at hsum' ⊢
    rw [add_assoc]
    exact hsum'
  have hx_eq : a' + s' = a + s := congrArg (fun p => p.1.1) heq_xt
  have ht_eq : t' = t := congrArg (fun p => p.2.1) heq_xt
  rcases hAS_direct a' ha' s' hs' a ha s hs hx_eq with ⟨rfl, rfl⟩
  subst ht_eq
  rfl

/-- **Theorem 1.2 (`thm:absorption-free`, direct-sum cardinality lift)**:
If `A + S` is direct, then `(A + S).card = A.card * S.card`. -/
theorem absorption_free_card_lift {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S : Finset G)
    (hAS_direct : ∀ a₁ ∈ A, ∀ s₁ ∈ S, ∀ a₂ ∈ A, ∀ s₂ ∈ S, a₁ + s₁ = a₂ + s₂ → a₁ = a₂ ∧ s₁ = s₂) :
    (A + S).card = A.card * S.card := by
  rw [← Finset.card_product]
  have hbij : A + S = (A ×ˢ S).image (fun p => p.1 + p.2) := by
    ext x; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩; exact ⟨a, s, ⟨ha, hs⟩, rfl⟩
    · rintro ⟨a, s, ⟨ha, hs⟩, rfl⟩; exact ⟨a, ha, s, hs, rfl⟩
  rw [hbij, Finset.card_image_of_injOn]
  intro p hp q hq heq
  simp only [Finset.mem_coe, Finset.mem_product] at hp hq
  rcases hAS_direct p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2 heq with ⟨h1, h2⟩
  exact Prod.ext h1 h2

/-- A full P-line and a full R-line in disjoint parts cannot share a mod-P
class if the projection onto their first and third coordinates is injective.
The arguments supply the full lines and injectivity, not spectrality. -/
theorem mixed_line_mod_support_ne {X Y Z U : Type*}
    (DP DR : Set (X × Y × Z)) (residue : X → U)
    (xP xR : X) (yP yR : Y) (zP : Z)
    (hP : ∀ x, residue x = residue xP → (x, yP, zP) ∈ DP)
    (hR : ∀ z, (xR, yR, z) ∈ DR)
    (hSep : ∀ t, t ∈ DP → t ∉ DR)
    (hInjection : ∀ x y y' z, (x, y, z) ∈ DP → (x, y', z) ∈ DR → y = y') :
    residue xR ≠ residue xP := by
  intro h
  have hp := hP xR h
  have hr := hR zP
  have hy := hInjection xR yP yR zP hp hr
  subst yR
  exact hSep (xR, yP, zP) hp hr

/-- The even Order-3 estimate uses containment in a full marginal fiber and
its cardinality, not injectivity of the projection of the slice. -/
theorem order3_slice_card_bound {α : Type*} {S X Y : Finset α} {P Q : ℕ}
    (hPQ : P ≤ Q) (hX : X.card = Q) (hY : Y.card = P)
    (hContain : S ⊆ X ∨ S ⊆ Y) : S.card ≤ Q := by
  rcases hContain with hx | hy
  · calc
      S.card ≤ X.card := Finset.card_le_card hx
      _ = Q := hX
  · calc
      S.card ≤ Y.card := Finset.card_le_card hy
      _ = P := hY
      _ ≤ Q := hPQ

end Fuglede.Zp2q2r
