module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Card

public section

open scoped BigOperators

namespace FugledeP2Q2R

/-- Nonnegative count-matrix obstruction for the odd-cardinality
nondivisor case: each cell is divisible by one of two coprime primes,
but the column budget is too small for any genuine second type. -/
theorem no_two_prime_divisible_count_matrix {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty I]
    {p q g : ℕ} (hp : 0 < p) (hc : p.Coprime q)
    (hg : g < q) (hng : ¬p ∣ g)
    (F : I → J → ℕ)
    (hcell : ∀ i j, p ∣ F i j ∨ q ∣ F i j)
    (hrow : ∀ i, ∑ j, F i j = g*q)
    (hcol : ∀ j, ∑ i, F i j = g*p) : False := by
  classical
  have hall (j : J) (i : I) : p ∣ F i j := by
    let G := (Finset.univ : Finset I).filter (fun i => p ∣ F i j)
    let H := (Finset.univ : Finset I).filter (fun i => ¬p ∣ F i j)
    have hsum : (∑ i ∈ G, F i j) + (∑ i ∈ H, F i j) = g*p := by
      rw [hcol j |>.symm]
      exact Finset.sum_filter_add_sum_filter_not (f := fun i : I => F i j) (Finset.univ : Finset I) (fun i => p ∣ F i j)
    have hgD : p ∣ ∑ i ∈ G, F i j :=
      Finset.dvd_sum fun a ha => (Finset.mem_filter.mp ha).2
    have hbQ : q ∣ ∑ i ∈ H, F i j :=
      Finset.dvd_sum fun a ha => (hcell a j).resolve_left (Finset.mem_filter.mp ha).2
    have hdivSum : p ∣ (∑ i ∈ G, F i j) + (∑ i ∈ H, F i j) := by
      rw [hsum]
      exact Nat.dvd_mul_left _ _
    have hbP : p ∣ ∑ i ∈ H, F i j := (Nat.dvd_add_iff_right hgD).mpr hdivSum
    have hpq := hc.mul_dvd_of_dvd_of_dvd hbP hbQ
    have hbLt : (∑ i ∈ H, F i j) < p*q := by
      have hle : (∑ i ∈ H, F i j) ≤ g*p := by omega
      exact hle.trans_lt (by rw [mul_comm p q]; exact Nat.mul_lt_mul_of_pos_right hg hp)
    have hz : (∑ i ∈ H, F i j) = 0 := Nat.eq_zero_of_dvd_of_lt hpq hbLt
    by_contra hn
    have hi : i ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    have hi0 : F i j ≤ 0 := hz ▸ Finset.single_le_sum (f := fun a => F a j)
      (fun a _ => Nat.zero_le (F a j)) hi
    exact hn (by simp [Nat.eq_zero_of_le_zero hi0])
  let i : I := Classical.choice inferInstance
  have hd : p ∣ ∑ j, F i j := Finset.dvd_sum (fun j _ => hall j i)
  rw [hrow i] at hd
  exact hng (hc.dvd_of_dvd_mul_right hd)

/-- Scaled form: remove the rank-trace divisor from a nonnegative
count matrix before applying the coprime-prime budget obstruction. -/
theorem no_scaled_two_prime_divisible_count_matrix {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty I]
    {p q g d : ℕ} (hp : 0 < p) (hc : p.Coprime q)
    (hd : 0 < d) (hpd : p.Coprime d) (hqd : q.Coprime d)
    (hg : g < q) (hng : ¬p ∣ g)
    (F : I → J → ℕ)
    (hcell : ∀ i j, p ∣ F i j ∨ q ∣ F i j)
    (hscale : ∀ i j, d ∣ F i j)
    (hrow : ∀ i, ∑ j, F i j = d*(g*q))
    (hcol : ∀ j, ∑ i, F i j = d*(g*p)) : False := by
  let G (i : I) (j : J) := F i j / d
  have hFG (i j) : d * G i j = F i j := Nat.mul_div_cancel' (hscale i j)
  apply no_two_prime_divisible_count_matrix hp hc hg hng G
  · intro i j
    rcases hcell i j with hp1 | hq1
    · exact Or.inl (hpd.dvd_of_dvd_mul_left ((hFG i j).symm ▸ hp1))
    · exact Or.inr (hqd.dvd_of_dvd_mul_left ((hFG i j).symm ▸ hq1))
  · intro i
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [Finset.mul_sum]
    simp only [hFG,hrow]
  · intro j
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [Finset.mul_sum]
    simp only [hFG,hcol]

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_two_prime_divisible_count_matrix

#print axioms FugledeP2Q2R.no_scaled_two_prime_divisible_count_matrix
