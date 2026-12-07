module

public import UniqueFiberForcesLowMode

/-! An odd prime direction excluded among spectral differences forces
parallel lines in the other two directions if the primitive mode vanishes.
Disjointness kills the common mixed rectangle difference across three
slices, so this uses no cyclotomic field-extension assumption. -/

public section

open scoped BigOperators ZMod
open Polynomial

namespace FugledeP2Q2R

private theorem character_one_of_dvd_and_torsion {n p : ℕ} [NeZero n]
    (x b : ZMod n) (hx : p • x = 0) (hb : p ∣ b.val) :
    character n x b = 1 := by
  obtain ⟨k,hk⟩ := hb
  have he : (↑(p * k) : ZMod n) = b := by rw [← hk, ZMod.natCast_zmod_val]
  have hz : (p : ZMod n) * x = 0 := by simpa only [nsmul_eq_mul] using hx
  rw [character_eq_stdAddChar, ← he, Nat.cast_mul,
    show x * ((p : ZMod n) * k) = ((p : ZMod n) * x) * k by ac_rfl,
    hz, zero_mul, AddChar.map_zero_eq_one]

private theorem rect_difference_zero_of_disjoint_triples {D : Type*} [AddCommGroup D]
    (f : D → ℕ) (s t w : D)
    (hdis : ∀ x, f x + f (x + w) + f (x + w + w) ≤ 1)
    (hperiod : ∀ x, ((f (x + s + t) : ℤ) + f x - (f (x + s) + f (x + t))) =
       (f (x + w + s + t) + f (x + w) - (f (x + w + s) + f (x + w + t)))) :
    ∀ x, f (x + s + t) + f x = f (x + s) + f (x + t) := by
  intro x
  have h₁ := hperiod x
  have h₂ := hperiod (x + w)
  rw [show x + w + s + t = x + s + t + w by abel,
    show x + w + s = x + s + w by abel,
    show x + w + t = x + t + w by abel] at h₁
  rw [show x + w + s + t = x + s + t + w by abel,
    show x + w + s = x + s + w by abel,
    show x + w + t = x + t + w by abel,
    show x + w + w + s + t = x + s + t + w + w by abel,
    show x + w + w + s = x + s + w + w by abel,
    show x + w + w + t = x + t + w + w by abel] at h₂
  have h₃ := hdis (x + s + t)
  have h₄ := hdis x
  have h₅ := hdis (x + s)
  have h₆ := hdis (x + t)
  omega

/-- Let `p,q` be two distinct prime directions and `r` the other one.
If `B` vanishes at the primitive mode and the dual `A` does not
vanish at order `r`, for odd `r` the actual mask of `B` has
vanishing mixed rectangle difference along the `p,q` directions. -/
theorem top_zero_missing_odd_prime_implies_rectangle {P Q R p q r : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hdirs : (p = P ∧ q = Q ∧ r = R) ∨ (p = P ∧ q = R ∧ r = Q) ∨
      (p = Q ∧ q = R ∧ r = P))
    (hr3 : 3 ≤ r)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hmiss : ¬ cyclotomic r ℤ ∣ maskPolynomial A)
    (s t : ZMod (P ^ 2 * Q ^ 2 * R)) (hs : p • s = 0) (ht : q • t = 0) :
    ∀ x, indicator B (x + s + t) + indicator B x =
      indicator B (x + s) + indicator B (x + t) := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  have hr : Nat.Prime r := by
    rcases hdirs with ⟨_,_,he⟩ | ⟨_,_,he⟩ | ⟨_,_,he⟩
    · simpa only [he] using hR
    · simpa only [he] using hQ
    · simpa only [he] using hP
  have hrDvd : r ∣ n := by
    rcases hdirs with ⟨_,_,he⟩ | ⟨_,_,he⟩ | ⟨_,_,he⟩
    · rw [he]; exact Nat.dvd_mul_left _ _
    · rw [he]
      exact dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _)
    · rw [he]
      exact dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _)
  let w : ZMod n := (n / r : ℕ)
  have hw : addOrderOf w = r := addOrderOf_cast_cofactor hrDvd
  have hwKill : r • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw])
  have hw1 : w ≠ 0 := by
    intro hz
    rw [hz, addOrderOf_zero] at hw
    omega
  have hw2 : w + w ≠ 0 := by
    intro hz
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show 2 • w = 0 by
      simpa only [two_nsmul] using hz)
    rw [hw] at hdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hforbid {x y : ZMod n} (hx : x ∈ B) (hy : y ∈ B)
      (hd : r • (x - y) = 0) : x = y := by
    by_contra hne
    have ho : addOrderOf (x - y) = r :=
      ((Nat.dvd_prime hr).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd)).resolve_left
        (fun hh => hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hh)))
    exact hmiss (by simpa only [ho] using
      isSpectrum_difference_forces_cyclotomic A B h x hx y hy hne)
  let f : ZMod n → ℕ := fun x => if x ∈ B then 1 else 0
  have hdis (x : ZMod n) : f x + f (x + w) + f (x + w + w) ≤ 1 := by
    have h01 : ¬ (x ∈ B ∧ x + w ∈ B) := by
      rintro ⟨hx,hy⟩
      apply hw1
      have he := hforbid hy hx (by rw [add_sub_cancel_left, hwKill])
      exact add_left_cancel (he.trans (add_zero x).symm)
    have h02 : ¬ (x ∈ B ∧ x + w + w ∈ B) := by
      rintro ⟨hx,hy⟩
      apply hw2
      have he := hforbid hy hx (by
        rw [add_assoc, add_sub_cancel_left, nsmul_add, hwKill, add_zero])
      exact add_left_cancel ((add_assoc x w w).symm.trans (he.trans (add_zero x).symm))
    have h12 : ¬ (x + w ∈ B ∧ x + w + w ∈ B) := by
      rintro ⟨hx,hy⟩
      apply hw1
      have he := hforbid hy hx (by rw [add_sub_cancel_left, hwKill])
      exact add_left_cancel (he.trans (add_zero (x + w)).symm)
    by_cases h0 : x ∈ B <;> by_cases h1 : x + w ∈ B <;> by_cases h2 : x + w + w ∈ B <;>
      simp_all [f]
  let F := indicator B
  let g : ZMod n → ℂ := ((fun x => F (x + (s + t))) + F) -
    ((fun x => F (x + s)) + (fun x => F (x + t)))
  have hg (b : ZMod n) : 𝓕 g b =
      (character n s b - 1) * (character n t b - 1) * 𝓕 F b := by
    have hc : character n (s + t) b = character n s b * character n t b := by
      simp only [character_eq_stdAddChar, add_mul, AddChar.map_add_eq_mul]
    simp only [g, map_sub, map_add, Pi.sub_apply, Pi.add_apply]
    rw [dft_translate F (s + t) b, dft_translate F s b, dft_translate F t b, hc]
    ring
  have gi (x : ZMod n) : g x =
      (F (x + s + t) + F x) - (F (x + s) + F (x + t)) := by
    simp only [g, Pi.sub_apply, Pi.add_apply, add_assoc]
  have hper : ∀ x, g (x + w) = g x := by
    apply (periodic_iff_fourier_support g w).mpr
    intro b hb
    rw [hg] at hb
    have hp : ¬ p ∣ b.val := fun hd => hb (by
      rw [character_one_of_dvd_and_torsion s b hs hd, sub_self, zero_mul, zero_mul])
    have hq : ¬ q ∣ b.val := fun hd => hb (by
      rw [character_one_of_dvd_and_torsion t b ht hd, sub_self, mul_zero, zero_mul])
    by_cases hrd : r ∣ b.val
    · exact character_one_of_dvd_and_torsion w b hwKill hrd
    exfalso
    have hval {l : ℕ} (hl : l ∣ n) : ZMod.castHom hl (ZMod l) b = 0 ↔ l ∣ b.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
    have ha : ¬ P ∣ b.val := by
      rcases hdirs with ⟨ep,_,_⟩ | ⟨ep,_,_⟩ | ⟨_,_,er⟩
      · simpa only [ep] using hp
      · simpa only [ep] using hp
      · simpa only [er] using hrd
    have hd : ¬ Q ∣ b.val := by
      rcases hdirs with ⟨_,eq,_⟩ | ⟨_,_,er⟩ | ⟨ep,_,_⟩
      · simpa only [eq] using hq
      · simpa only [er] using hrd
      · simpa only [ep] using hp
    have he : ¬ R ∣ b.val := by
      rcases hdirs with ⟨_,_,er⟩ | ⟨_,eq,_⟩ | ⟨_,eq,_⟩
      · simpa only [er] using hrd
      · simpa only [eq] using hq
      · simpa only [eq] using hq
    have ho := full_order_of_nonzero_lowTriple hP hQ hR b
      (fun hx => ha ((hval _).mp hx)) (fun hy => hd ((hval _).mp hy))
      (fun hz => he ((hval _).mp hz))
    have hFB : 𝓕 F b = 0 := by
      unfold F
      rw [dft_indicator]
      apply (spectral_sum_zero_iff_cyclotomic_order B (-b)).mpr
      simpa only [addOrderOf_neg, ho] using hTopB
    exact hb (by rw [hFB, mul_zero])
  have hcast (x : ZMod n) : F x = (f x : ℂ) := by
    simp only [F, f, indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hrect := rect_difference_zero_of_disjoint_triples f s t w hdis (by
    intro x
    have he := hper x
    simp only [gi, hcast] at he
    exact_mod_cast he.symm)
  intro x
  change F (x + s + t) + F x = F (x + s) + F (x + t)
  simp only [hcast]
  exact_mod_cast hrect x


/-- A parameterized actual high-digit cell consists of parallel full lines
when the third high-digit direction is odd and its differences are absent.
One may use either full torsion subgroup as an index set; `u,v` need not be
injective for the binary classification itself. -/
theorem top_zero_missing_odd_prime_cell_parallel_lines {P Q R p q r : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hdirs : (p = P ∧ q = Q ∧ r = R) ∨ (p = P ∧ q = R ∧ r = Q) ∨
      (p = Q ∧ q = R ∧ r = P))
    (hr3 : 3 ≤ r)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hmiss : ¬ cyclotomic r ℤ ∣ maskPolynomial A)
    (x : ZMod (P ^ 2 * Q ^ 2 * R))
    (u : I → ZMod (P ^ 2 * Q ^ 2 * R)) (v : J → ZMod (P ^ 2 * Q ^ 2 * R))
    (hu : ∀ i, p • u i = 0) (hv : ∀ j, q • v j = 0) :
    (∃ S : Set I, ∀ i j, x + u i + v j ∈ B ↔ i ∈ S) ∨
    (∃ T : Set J, ∀ i j, x + u i + v j ∈ B ↔ j ∈ T) := by
  classical
  let f (i : I) (j : J) : ℕ := if x + u i + v j ∈ B then 1 else 0
  have hle (i : I) (j : J) : f i j ≤ 1 := by
    dsimp [f]
    split <;> omega
  have hrect (i i' : I) (j j' : J) : f i j + f i' j' = f i j' + f i' j := by
    have hsu : p • (u i - u i') = 0 := by rw [nsmul_sub, hu, hu, sub_self]
    have hsv : q • (v j - v j') = 0 := by rw [nsmul_sub, hv, hv, sub_self]
    have he := top_zero_missing_odd_prime_implies_rectangle hP hQ hR hdirs hr3
      A B h hTopB hmiss (u i - u i') (v j - v j') hsu hsv (x + u i' + v j')
    rw [show x + u i' + v j' + (u i - u i') + (v j - v j') = x + u i + v j by abel,
      show x + u i' + v j' + (u i - u i') = x + u i + v j' by abel,
      show x + u i' + v j' + (v j - v j') = x + u i' + v j by abel] at he
    exact_mod_cast (show (f i j : ℂ) + f i' j' = f i j' + f i' j by
      simpa only [f, indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using he)
  rcases binary_rectangle_decompose f hle hrect with ⟨a,ha⟩ | ⟨b,hb⟩
  · left
    refine ⟨{i | a i = 1}, ?_⟩
    intro i j
    have he := ha i j
    change (if x + u i + v j ∈ B then 1 else 0) = a i at he
    change _ ↔ a i = 1
    by_cases hmem : x + u i + v j ∈ B
    · simp only [if_pos hmem] at he
      exact iff_of_true hmem he.symm
    · simp only [if_neg hmem] at he
      exact iff_of_false hmem (fun hh => Nat.zero_ne_one (he.trans hh))
  · right
    refine ⟨{j | b j = 1}, ?_⟩
    intro i j
    have he := hb i j
    change (if x + u i + v j ∈ B then 1 else 0) = b j at he
    change _ ↔ b j = 1
    by_cases hmem : x + u i + v j ∈ B
    · simp only [if_pos hmem] at he
      exact iff_of_true hmem he.symm
    · simp only [if_neg hmem] at he
      exact iff_of_false hmem (fun hh => Nat.zero_ne_one (he.trans hh))

/-- If a second pure low mode is absent in the dual, all cells have the
same line direction, making the entire actual finite set periodic. -/
theorem top_zero_missing_two_pure_modes_forces_period {P Q R p q r : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hdirs : (p = P ∧ q = Q ∧ r = R) ∨ (p = P ∧ q = R ∧ r = Q) ∨
      (p = Q ∧ q = R ∧ r = P))
    (hr3 : 3 ≤ r)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hmiss : ¬ cyclotomic r ℤ ∣ maskPolynomial A)
    (hmissq : ¬ cyclotomic q ℤ ∣ maskPolynomial A) :
    ∀ x ∈ B, ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), p • s = 0 → x + s ∈ B := by
  let n := P ^ 2 * Q ^ 2 * R
  have hq : Nat.Prime q := by
    rcases hdirs with ⟨_,he,_⟩ | ⟨_,he,_⟩ | ⟨_,he,_⟩
    · simpa only [he] using hQ
    · simpa only [he] using hR
    · simpa only [he] using hR
  have hqDvd : q ∣ n := by
    rcases hdirs with ⟨_,he,_⟩ | ⟨_,he,_⟩ | ⟨_,he,_⟩
    · rw [he]
      exact dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _)
    · rw [he]; exact Nat.dvd_mul_left _ _
    · rw [he]; exact Nat.dvd_mul_left _ _
  let t : ZMod n := (n / q : ℕ)
  have ho : addOrderOf t = q := addOrderOf_cast_cofactor hqDvd
  have ht : q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ho])
  intro x hx s hs
  have htn : t ≠ 0 := by
    intro hz
    rw [hz, addOrderOf_zero] at ho
    exact hq.ne_one ho.symm
  have hne : x + t ≠ x := fun he =>
    htn (add_left_cancel (he.trans (add_zero x).symm))
  have htm : x + t ∉ B := by
    intro hxt
    apply hmissq
    simpa only [add_sub_cancel_left, ho] using
      isSpectrum_difference_forces_cyclotomic A B h (x + t) hxt x hx hne
  exact member_shift_of_binary_rectangle_forbidden_opposite B x s t hx htm
    (top_zero_missing_odd_prime_implies_rectangle hP hQ hR hdirs hr3 A B h hTopB hmiss
      s t hs ht x)

end FugledeP2Q2R
