module

public import SpectrumDigits
public import PeriodicSlices

/-! At a squared prime carrying at most one pure cyclotomic zero, every
fiber of the other spectral set contains at most p points. -/

public section

open Polynomial
open scoped BigOperators

namespace FugledeP2Q2R

theorem square_card_le_if_no_order_prime {p : ℕ} [NeZero p] [NeZero (p * p)]
    (hp : Nat.Prime p) (S : Finset (ZMod (p * p)))
    (h : ∀ x ∈ S, ∀ y ∈ S, addOrderOf (x - y) ≠ p) : S.card ≤ p := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
  have hinj : Set.InjOn f (↑S : Set _) := by
    intro x hx y hy he
    have hz : f (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hd := addOrderOf_dvd_right_factor_of_cast_eq_zero (x - y) hz
    rcases (Nat.dvd_prime hp).mp hd with h1 | hp'
    · exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h1)
    · exact (h x hx y hy hp').elim
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_univ _).trans (ZMod.card p).le

theorem square_card_le_if_no_order_primeSquare {p : ℕ} [NeZero p] [NeZero (p * p)]
    (hp : Nat.Prime p) (S : Finset (ZMod (p * p)))
    (h : ∀ x ∈ S, ∀ y ∈ S, addOrderOf (x - y) ≠ p ^ 2) : S.card ≤ p := by
  classical
  by_cases hn : S.Nonempty
  · let f := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
    let e := cyclicDigits p p
    obtain ⟨a, ha⟩ := hn
    have hbase (x : ZMod (p * p)) (hx : x ∈ S) : (e x).1 = (e a).1 := by
      rw [cyclicDigits_fst, cyclicDigits_fst]
      change f x = f a
      by_cases he : x = a
      · rw [he]
      · have ho := (primeSquare_order_ne_zero hp (sub_ne_zero.mpr he)).resolve_right (h x hx a ha)
        have hd : addOrderOf (x - a) ∣ p := by rw [ho]
        have hz := primeSquare_cast_eq_zero_of_small_order hd
        change f (x - a) = 0 at hz
        rw [map_sub, sub_eq_zero] at hz
        exact hz
    have hinj : Set.InjOn (fun x => (e x).2) (↑S : Set _) := by
      intro x hx y hy he
      exact e.injective (Prod.ext ((hbase x hx).trans (hbase y hy).symm) he)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin p).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

/-- An actual cyclic spectrum has at most p elements in any embedded
order-p² coset if the tile size is not divisible by p². -/
theorem card_le_prime_in_spectral_square_coset {n p : ℕ} [NeZero n]
    [NeZero p] [NeZero (p * p)] (hp : Nat.Prime p)
    (A L : Finset (ZMod n)) (hs : IsSpectrum n A L) (hsize : ¬p ^ 2 ∣ A.card)
    (embed : ZMod (p * p) →+ ZMod n) (he : Function.Injective embed)
    (t : ZMod n) (S : Finset (ZMod (p * p))) (hS : ∀ x ∈ S, embed x + t ∈ L) :
    S.card ≤ p := by
  classical
  have hforce (x y : ZMod (p * p)) (hx : x ∈ S) (hy : y ∈ S) (d : ℕ)
      (hd : d ≠ 1) (ho : addOrderOf (x - y) = d) : cyclotomic d ℤ ∣ maskPolynomial A := by
    have hne : x ≠ y := by
      intro hh
      rw [hh, sub_self, addOrderOf_zero] at ho
      exact hd ho.symm
    have hne' : embed x + t ≠ embed y + t := fun hh => hne (he (add_right_cancel hh))
    have hh := isSpectrum_difference_forces_cyclotomic A L hs
      (embed x + t) (hS x hx) (embed y + t) (hS y hy) hne'
    rw [add_sub_add_right_eq_sub, ← map_sub, addOrderOf_injective embed he, ho] at hh
    exact hh
  by_cases hlow : cyclotomic p ℤ ∣ maskPolynomial A
  · apply square_card_le_if_no_order_primeSquare hp S
    intro x hx y hy ho
    have hhigh := hforce x y hx hy (p ^ 2) (ne_of_gt (one_lt_pow₀ hp.one_lt (by decide))) ho
    apply hsize
    have hd := card_dvd_of_prime_power_modes hp A {0, 1} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa using hlow
      · simpa using hhigh)
    simpa using hd
  · apply square_card_le_if_no_order_prime hp S
    intro x hx y hy ho
    exact hlow (hforce x y hx hy p hp.ne_one ho)

/-- If a square prime divides the group order but its square does not
divide the spectral cardinality, the size is at most the cofactor times p. -/
theorem spectral_card_le_cofactor_mul_of_primeSquare_not_dvd {p m : ℕ}
    [NeZero p] [NeZero m] [NeZero (p * p)] [NeZero ((p * p) * m)]
    (hp : Nat.Prime p) (A L : Finset (ZMod ((p * p) * m)))
    (hs : IsSpectrum ((p * p) * m) A L) (hsize : ¬p ^ 2 ∣ A.card) :
    A.card ≤ m * p := by
  classical
  let embed : ZMod (p * p) →+ ZMod ((p * p) * m) :=
    { toFun := scaledPoint (p * p) m
      map_zero' := by simp [scaledPoint]
      map_add' := scaledPoint_add }
  have hb (j : Fin m) : (actualSlice L j).card ≤ p := by
    apply card_le_prime_in_spectral_square_coset hp A L hs hsize embed
      scaledPoint_injective (j.val : ZMod ((p * p) * m)) (actualSlice L j)
    intro x hx
    exact (mem_actualSlice_iff L x j).mp hx
  calc
    A.card = ∑ j : Fin m, (actualSlice L j).card := hs.1.symm.trans (sum_card_actualSlice L).symm
    _ ≤ ∑ _ : Fin m, p := Finset.sum_le_sum fun j _ => hb j
    _ = m * p := by simp

end FugledeP2Q2R
