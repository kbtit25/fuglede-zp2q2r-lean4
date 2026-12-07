module

public import EvenSquaredBalancedClosure

/-! Actual two-layer decomposition at the squared even prime. -/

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

private theorem qLow_surj {Q : ℕ} (hQ : Nat.Prime Q) :
    Function.Surjective (qLow Q) := by
  let : NeZero Q := ⟨hQ.ne_zero⟩
  intro a
  exact ⟨(a.val : ZMod (Q*Q)), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

private theorem dispatch_two_order : addOrderOf (2 : ZMod 4) = 2 := by
  change addOrderOf ((2 : ℕ) : ZMod 4) = 2
  rw [ZMod.addOrderOf_coe _ (by decide : 4 ≠ 0)]
  decide

private theorem dispatch_parity_pair (x a : ZMod 4) :
    evenParity x = evenParity a → x = a ∨ x = a + 2 := by
  decide +revert

/-- Vanishing at the primitive mode, with the order-two difference
excluded, yields one common family of parallel prime lines in the two
high-2 layers of an actual low cell, or an exact complementary board. -/
theorem even_square_top_zero_cell_dispatch {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    let M := fun x y z => e.symm ((x,y),z) ∈ B
    (∀ (y y' : ZMod (Q*Q)) (z : ZMod R), qLow Q y = v → qLow Q y' = v →
      (M a y z ↔ M a y' z) ∧ (M (a+2) y z ↔ M (a+2) y' z)) ∨
    (∀ (y : ZMod (Q*Q)) (z z' : ZMod R), qLow Q y = v →
      (M a y z ↔ M a y z') ∧ (M (a+2) y z ↔ M (a+2) y z')) ∨
    (∃ (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R)),
      (∃ y ∈ Y, qLow Q y = v) ∧ (∃ y ∉ Y, qLow Q y = v) ∧
      (∀ x y z, evenParity x = evenParity a → qLow Q y = v →
        (M x y z ↔ (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z)))) := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let n := 2 ^ 2 * Q ^ 2 * R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let I := {y : ZMod (Q*Q) // qLow Q y = v}
  obtain ⟨y₀, hy₀⟩ := qLow_surj hQ v
  have : Nonempty I := ⟨⟨y₀,hy₀⟩⟩
  let i₀ : I := ⟨y₀,hy₀⟩
  let f (i : I) (z : ZMod R) : ZMod n := e.symm ((a,i.val),z)
  let w : ZMod n := e.symm ((2,0),0)
  let p₀ (i : I) (z : ZMod R) := f i z ∈ B
  let p₁ (i : I) (z : ZMod R) := f i z + w ∈ B
  let D (i : I) (z : ZMod R) : ℤ := (if p₁ i z then 1 else 0) - (if p₀ i z then 1 else 0)
  let r (i : I) := D i 0
  let c (z : ZMod R) := D i₀ z - D i₀ 0
  have hw : addOrderOf w = 2 := by
    dsimp only [w]
    rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf, Prod.addOrderOf]
    change Nat.lcm (Nat.lcm (addOrderOf (2 : ZMod 4)) (addOrderOf (0 : ZMod (Q*Q))))
      (addOrderOf (0 : ZMod R)) = 2
    simp only [dispatch_two_order,addOrderOf_zero,Nat.lcm_one_right]
  have hwn : w ≠ 0 := by
    intro he
    rw [he, addOrderOf_zero] at hw
    omega
  have hw0 : 2 • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw])
  have hd (i : I) (z : ZMod R) : ¬ (p₀ i z ∧ p₁ i z) := by
    rintro ⟨h0,h1⟩
    apply hA2
    have hdiff : f i z + w ≠ f i z := by
      intro he
      exact hwn (add_left_cancel (he.trans (add_zero _).symm))
    have he := isSpectrum_difference_forces_cyclotomic A B h _ h1 _ h0 hdiff
    rwa [add_sub_cancel_left, hw] at he
  have hD (i : I) (z : ZMod R) : D i z = r i + c z := by
    let s : ZMod n := e.symm ((0,i.val-y₀),0)
    let t : ZMod n := e.symm ((0,0),z)
    have hQkill : Q • (i.val - y₀) = 0 := by
      have h := i.property.trans hy₀.symm
      have h0 : qLow Q (i.val - y₀) = 0 := by rw [map_sub,h,sub_self]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ h0)
    have hs : Q • s = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero, show e s = ((0,i.val-y₀),0) from e.apply_symm_apply _]
      change ((Q • (0 : ZMod 4), Q • (i.val-y₀)), Q • (0 : ZMod R)) = ((0,0),0)
      rw [hQkill, nsmul_zero, nsmul_zero]
    have ht : R • t = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero, show e t = ((0,0),z) from e.apply_symm_apply _]
      change ((R • (0 : ZMod 4), R • (0 : ZMod (Q*Q))), R • z) = ((0,0),0)
      rw [nsmul_zero, nsmul_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    let F (x : ZMod 4) (y : ZMod (Q*Q)) (z : ZMod R) :=
      indicator B (e.symm ((x,y),z))
    have he := full_mode_mixed_difference_periodic Nat.prime_two hQ hR B hTopB
      w s t hw0 hs ht (f i₀ 0)
    simp only [f, i₀, w,s,t, ← map_add, Prod.mk_add_mk, add_zero, zero_add, add_sub_cancel] at he
    change (F (a+2) i.val z - F (a+2) i.val 0) -
        (F (a+2) y₀ z - F (a+2) y₀ 0) =
        (F a i.val z - F a i.val 0) - (F a y₀ z - F a y₀ 0) at he
    have hcast (j : I) (b : ZMod R) : (D j b : ℂ) =
        F (a+2) j.val b - F a j.val b := by
      simp only [D, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, p₀, p₁, f, w,
        ← map_add, Prod.mk_add_mk, add_zero, F, indicator_apply]
    have he' : F (a+2) i.val z - F a i.val z + (F (a+2) y₀ 0 - F a y₀ 0) =
        F (a+2) i.val 0 - F a i.val 0 + (F (a+2) y₀ z - F a y₀ z) := by linear_combination he
    change F (a+2) i.val z - F a i.val z + (F (a+2) i₀.val 0 - F a i₀.val 0) =
        F (a+2) i.val 0 - F a i.val 0 + (F (a+2) i₀.val z - F a i₀.val z) at he'
    rw [← hcast, ← hcast, ← hcast, ← hcast] at he'
    norm_cast at he'
    dsimp only [r, c]
    omega
  have hf₁ (i : I) (z : ZMod R) : f i z + w = e.symm ((a+2,i.val),z) := by
    simp only [f,w,← map_add,Prod.mk_add_mk,add_zero]
  change _ ∨ _ ∨ _
  rcases disjoint_two_rectangular_slices p₀ p₁ hd r c (by
    intro i z
    have hh := hD i z
    by_cases h₀ : p₀ i z <;> by_cases h₁ : p₁ i z <;>
      simpa [D, h₀, h₁] using hh) with hline | hline | hboard
  · obtain ⟨X₀,X₁,h₀,h₁⟩ := hline
    right; left
    intro y z z' hy
    have h0 := (h₀ (⟨y,hy⟩ : I) z).trans (h₀ _ z').symm
    have h1 := (h₁ (⟨y,hy⟩ : I) z).trans (h₁ _ z').symm
    exact ⟨h0, by simpa only [p₁,hf₁] using h1⟩
  · obtain ⟨Y₀,Y₁,h₀,h₁⟩ := hline
    left
    intro y y' z hy hy'
    have h0 := (h₀ (⟨y,hy⟩ : I) z).trans (h₀ ⟨y',hy'⟩ z).symm
    have h1 := (h₁ (⟨y,hy⟩ : I) z).trans (h₁ ⟨y',hy'⟩ z).symm
    exact ⟨h0, by simpa only [p₁,hf₁] using h1⟩
  · obtain ⟨X,Z,hX,hXc,_,_,h₀,h₁⟩ := hboard
    let Y : Set (ZMod (Q*Q)) := {y | ∃ hy : qLow Q y = v, (⟨y,hy⟩ : I) ∈ X}
    let S : Finset (ZMod R) := Finset.univ.filter (fun z => z ∈ Z)
    have hY (i : I) : i.val ∈ Y ↔ i ∈ X := by
      simp only [Y, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_,hi⟩ => hi, fun hi => ⟨i.property,hi⟩⟩
    have hS (z : ZMod R) : z ∈ S ↔ z ∈ Z := by simp [S]
    right; right
    obtain ⟨i,hi⟩ := hX
    obtain ⟨j,hj⟩ := hXc
    refine ⟨Y,S,⟨i.val,(hY _).mpr hi,i.property⟩,
      ⟨j.val,fun hm => hj ((hY _).mp hm),j.property⟩,?_⟩
    intro x y z hx hy
    have ha0 : a ≠ a + 2 := by
      intro he
      have hk : (0 : ZMod 4) = 2 := by apply add_left_cancel (a := a); simpa using he
      exact (by decide : (0 : ZMod 4) ≠ 2) hk
    rcases dispatch_parity_pair x a hx with rfl | rfl
    · simpa [ha0, hY (⟨y,hy⟩ : I), hS, p₀, f] using h₀ (⟨y,hy⟩ : I) z
    · simpa [ha0.symm, hY (⟨y,hy⟩ : I), hS, p₁, hf₁] using h₁ (⟨y,hy⟩ : I) z

/-- The balanced lone-top hypothesis rules out the third local alternative
unless the entire top-zero member lies in a low parity or low-Q plane. -/
theorem even_square_lone_top_balanced_cell_lines {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * Q * R)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q)
    (hnparity : ¬ ∀ x y z,
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B → evenParity x = evenParity a)
    (hnq : ¬ ∀ x y z,
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B → qLow Q y = v) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    let M := fun x y z => e.symm ((x,y),z) ∈ B
    (∀ (y y' : ZMod (Q*Q)) (z : ZMod R), qLow Q y = v → qLow Q y' = v →
      (M a y z ↔ M a y' z) ∧ (M (a+2) y z ↔ M (a+2) y' z)) ∨
    (∀ (y : ZMod (Q*Q)) (z z' : ZMod R), qLow Q y = v →
      (M a y z ↔ M a y z') ∧ (M (a+2) y z ↔ M (a+2) y z')) := by
  rcases even_square_top_zero_cell_dispatch hQ hR hQ2 hR2 hQR A B h hTopB hA2 a v with
    hline | hline | ⟨Y,Z,hY,hYc,hboard⟩
  · exact Or.inl hline
  · exact Or.inr hline
  · rcases lone_top_even_square_checkerboard_balanced hQ hR hQ2 hR2 hQR A B h hsize
      hTopA hTopB hA2 a v Y Z hY hYc hboard with hl | hl
    · exact (hnparity hl).elim
    · exact (hnq hl).elim

end FugledeP2Q2R
#print axioms FugledeP2Q2R.even_square_top_zero_cell_dispatch
#print axioms FugledeP2Q2R.even_square_lone_top_balanced_cell_lines
