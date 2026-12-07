module

public import CyclotomicMask
public import ComplementCriterion

/-! A tile and its complement cover every nonzero Fourier mode.
This is a consequence of actual unique representations, not a stand-in for
the mixed-order (T2) implication. -/

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

theorem tile_character_product_eq_zero {n : ℕ} [NeZero n]
    (A T : Finset (ZMod n))
    (h : ∀ x : ZMod n, ∃! p : ZMod n × ZMod n,
      p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x)
    (b : ZMod n) (hb : b ≠ 0) :
    (∑ a ∈ A, character n a b) * (∑ t ∈ T, character n t b) = 0 := by
  classical
  let F : ↥A × ↥T → ZMod n := fun p => p.1.val + p.2.val
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      obtain ⟨p, _, hp⟩ := h (F b)
      have eq := (hp (a.1.val, a.2.val) ⟨a.1.property, a.2.property, hab⟩).trans
        (hp (b.1.val, b.2.val) ⟨b.1.property, b.2.property, rfl⟩).symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
    · intro x
      obtain ⟨p, hp, _⟩ := h x
      exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩), hp.2.2⟩
  have hchar (x y : ZMod n) : character n x b * character n y b =
      character n (x + y) b := by
    simp only [character_eq_stdAddChar, add_mul, AddChar.map_add_eq_mul]
  calc
    _ = ∑ p : ↥A × ↥T, character n (F p) b := by
      rw [← A.sum_coe_sort (fun x => character n x b),
        ← T.sum_coe_sort (fun x => character n x b), Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum, hchar, F]
    _ = ∑ x : ZMod n, character n x b :=
      Fintype.sum_equiv (Equiv.ofBijective F hF) _ _ (fun _ => rfl)
    _ = 0 := by
      simp only [character_eq_stdAddChar, mul_comm _ b]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hb)

theorem tile_or_complement_has_mode {n : ℕ} [NeZero n]
    (A T : Finset (ZMod n))
    (h : ∀ x : ZMod n, ∃! p : ZMod n × ZMod n,
      p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x)
    (b : ZMod n) (hb : b ≠ 0) :
    cyclotomic (addOrderOf b) ℤ ∣ maskPolynomial A ∨
      cyclotomic (addOrderOf b) ℤ ∣ maskPolynomial T := by
  rcases mul_eq_zero.mp (tile_character_product_eq_zero A T h b hb) with hz | hz
  · exact Or.inl ((spectral_sum_zero_iff_cyclotomic_order A b).mp hz)
  · exact Or.inr ((spectral_sum_zero_iff_cyclotomic_order T b).mp hz)

theorem addOrderOf_cast_cofactor {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    addOrderOf ((n / d : ℕ) : ZMod n) = d := by
  have hc : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hco : n / d ∣ n := ⟨d, by simpa only [mul_comm] using hc.symm⟩
  have hn : 0 < n / d := Nat.pos_of_dvd_of_pos hco (NeZero.pos n)
  rw [ZMod.addOrderOf_coe _ (NeZero.ne n), Nat.gcd_eq_right hco]
  conv_lhs => congr; rw [← hc]
  exact Nat.mul_div_cancel d hn

theorem tile_or_complement_has_divisor_mode {n d : ℕ} [NeZero n]
    (A T : Finset (ZMod n))
    (h : ∀ x : ZMod n, ∃! p : ZMod n × ZMod n,
      p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x)
    (hd : d ∣ n) (hgt : 1 < d) :
    cyclotomic d ℤ ∣ maskPolynomial A ∨ cyclotomic d ℤ ∣ maskPolynomial T := by
  have hord := addOrderOf_cast_cofactor hd
  have hne : ((n / d : ℕ) : ZMod n) ≠ 0 := by
    intro hz
    rw [hz, addOrderOf_zero] at hord
    omega
  simpa only [hord] using tile_or_complement_has_mode A T h _ hne

end FugledeP2Q2R
