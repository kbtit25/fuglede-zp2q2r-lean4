module

public import SpectralCellRectangles
public import PrimeEquidistribution
public import PrimeProjection
public import TilingModes
public import PeriodicSlices

/-! The two-element singleton factor: in the balanced missing-smaller-prime
signature, full order vanishing and the large-prime marginal already force
order-two periodicity. -/

public section

open scoped BigOperators ZMod
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private noncomputable def parityDifference {n : ℕ} (A : Finset (ZMod n))
    (w : ZMod n) : ZMod n → ℂ := fun x => indicator A (x + w) - indicator A x

private theorem dft_difference {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (w b : ZMod n) :
    𝓕 (fun x => f (x + w) - f x) b = (character n w b - 1) * 𝓕 f b := by
  change 𝓕 ((fun x => f (x + w)) - f) b = _
  rw [map_sub, Pi.sub_apply, dft_translate, sub_mul, one_mul]

private theorem character_one_if_dvd {n d : ℕ} [NeZero n] (s b : ZMod n)
    (hs : d • s = 0) (hd : d ∣ b.val) : character n s b = 1 := by
  obtain ⟨k,hk⟩ := hd
  have hb : (↑(d * k) : ZMod n) = b := by rw [← hk, ZMod.natCast_zmod_val]
  have hm : (d : ZMod n) * s = 0 := by simpa only [nsmul_eq_mul] using hs
  rw [character_eq_stdAddChar, ← hb, Nat.cast_mul]
  rw [show s * ((d : ZMod n) * k) = ((d : ZMod n) * s) * k by ac_rfl,
    hm, zero_mul, AddChar.map_zero_eq_one]

/-- A primitive zero makes the mixed Q/R difference invariant in the P
direction. This is a three-direction finite difference on the actual mask. -/
theorem full_mode_mixed_difference_periodic {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (s t w : ZMod (P ^ 2 * Q ^ 2 * R)) (hs : P • s = 0)
    (ht : Q • t = 0) (hw : R • w = 0) :
    ∀ x, (indicator A (x + s + t + w) - indicator A (x + s + t)) -
             (indicator A (x + s + w) - indicator A (x + s)) =
          (indicator A (x + t + w) - indicator A (x + t)) -
             (indicator A (x + w) - indicator A x) := by
  let f := parityDifference A w
  let g := fun x => f (x + t) - f x
  change ∀ x, g (x + s) = g x
  apply (periodic_iff_fourier_support g s).mpr
  intro b hb
  change 𝓕 (fun x => f (x + t) - f x) b ≠ 0 at hb
  rw [dft_difference] at hb
  have ht' := (mul_ne_zero_iff.mp hb).1
  have hf := (mul_ne_zero_iff.mp hb).2
  change 𝓕 (fun x => indicator A (x + w) - indicator A x) b ≠ 0 at hf
  rw [dft_difference] at hf
  have hw' := (mul_ne_zero_iff.mp hf).1
  have hA' := (mul_ne_zero_iff.mp hf).2
  by_cases hp : P ∣ b.val
  · exact character_one_if_dvd s b hs hp
  have hq : ¬ Q ∣ b.val := fun hd => ht' (sub_eq_zero.mpr (character_one_if_dvd t b ht hd))
  have hr : ¬ R ∣ b.val := fun hd => hw' (sub_eq_zero.mpr (character_one_if_dvd w b hw hd))
  have hval {d : ℕ} (hd : d ∣ P ^ 2 * Q ^ 2 * R) :
      ZMod.castHom hd (ZMod d) b = 0 ↔ d ∣ b.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
  have hx : (lowTriple P Q R b).1 ≠ 0 := fun h => hp ((hval _).mp h)
  have hy : (lowTriple P Q R b).2.1 ≠ 0 := fun h => hq ((hval _).mp h)
  have hz : (lowTriple P Q R b).2.2 ≠ 0 := fun h => hr ((hval _).mp h)
  have ho := full_order_of_nonzero_lowTriple hP hQ hR b hx hy hz
  exfalso
  apply hA'
  rw [dft_indicator]
  apply (spectral_sum_zero_iff_cyclotomic_order A (-b)).mpr
  simpa only [addOrderOf_neg, ho] using hTop

private theorem no_prime_difference {n P : ℕ} [NeZero n] (hP : Nat.Prime P)
    (A B : Finset (ZMod n)) (h : IsSpectrum n B A)
    (hPmode : ¬ cyclotomic P ℤ ∣ maskPolynomial B)
    {x y : ZMod n} (hx : x ∈ A) (hy : y ∈ A)
    (hs : P • (x - y) = 0) (hne : x ≠ y) : False := by
  have ho := (Nat.dvd_prime hP).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hs)
  rcases ho with ho | ho
  · exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp ho))
  · exact hPmode (by simpa only [ho] using
      isSpectrum_difference_forces_cyclotomic B A h x hx y hy hne)

private theorem int_zero_one_sum_three {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hab : ¬ (a = 1 ∧ b = 1)) (hac : ¬ (a = 1 ∧ c = 1))
    (hbc : ¬ (b = 1 ∧ c = 1)) : 0 ≤ a + b + c ∧ a + b + c ≤ 1 := by
  omega

/-- Avoiding the order-P differences on the same axis collapses the
three-direction difference to a two-direction difference. The strict
bound P ≥ 3 is essential in the argument. -/
theorem mixed_difference_zero_of_missing_prime {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (hodd : 2 < P)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hPmode : ¬ cyclotomic P ℤ ∣ maskPolynomial B)
    (s t w : ZMod (P ^ 2 * Q ^ 2 * R)) (hs : addOrderOf s = P)
    (ht : Q • t = 0) (hw : R • w = 0) :
    ∀ x, indicator A (x + t + w) - indicator A (x + t) =
      indicator A (x + w) - indicator A x := by
  let n := P ^ 2 * Q ^ 2 * R
  let z (x : ZMod n) : ℤ := if x ∈ A then 1 else 0
  have hcast (x : ZMod n) : (z x : ℂ) = indicator A x := by
    by_cases hx : x ∈ A <;> simp [z, indicator_apply, hx]
  have hsz : P • s = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hs])
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, addOrderOf_zero] at hs
    omega
  have hss : s + s ≠ 0 := by
    intro he
    have hd : addOrderOf s ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa only [two_nsmul])
    rw [hs] at hd
    exact (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) hd)
  have hval (x : ZMod n) : z x = 0 ∨ z x = 1 := by
    by_cases hx : x ∈ A <;> simp [z, hx]
  have hone (x : ZMod n) : z x = 1 ↔ x ∈ A := by
    by_cases hx : x ∈ A <;> simp [z, hx]
  -- At most one of three distinct translates on the same P-orbit can lie in A.
  have hbound (x : ZMod n) : 0 ≤ z x + z (x + s) + z (x + s + s) ∧
      z x + z (x + s) + z (x + s + s) ≤ 1 := by
    apply int_zero_one_sum_three (hval _) (hval _) (hval _)
    · rintro ⟨ha,hb⟩
      apply no_prime_difference hP A B h hPmode ((hone _).mp hb) ((hone _).mp ha)
      · simpa only [add_sub_cancel_left] using hsz
      · intro he
        exact hs0 (add_left_cancel (he.trans (add_zero _).symm))
    · rintro ⟨ha,hb⟩
      apply no_prime_difference hP A B h hPmode ((hone _).mp hb) ((hone _).mp ha)
      · rw [add_assoc, add_sub_cancel_left, nsmul_add, hsz, zero_add]
      · intro he
        rw [add_assoc] at he
        exact hss (add_left_cancel (he.trans (add_zero _).symm))
    · rintro ⟨ha,hb⟩
      apply no_prime_difference hP A B h hPmode ((hone _).mp hb) ((hone _).mp ha)
      · simpa only [add_sub_cancel_left] using hsz
      · intro he
        exact hs0 (add_left_cancel (he.trans (add_zero _).symm))
  let d (x : ZMod n) : ℤ := (z (x + t + w) - z (x + t)) - (z (x + w) - z x)
  have hd (x : ZMod n) : d (x + s) = d x := by
    dsimp only [d]
    have hc :
        ((z (x + s + t + w) : ℂ) - z (x + s + t)) -
            ((z (x + s + w) : ℂ) - z (x + s)) =
          ((z (x + t + w) : ℂ) - z (x + t)) -
            ((z (x + w) : ℂ) - z x) := by
      simp only [hcast]
      exact full_mode_mixed_difference_periodic hP hQ hR A hTop s t w hsz ht hw x
    exact_mod_cast hc
  intro x
  have hadd₁ : x + s + t + w = x + t + w + s := by abel
  have hadd₂ : x + s + s + t + w = x + t + w + s + s := by abel
  have hadd₃ : x + s + t = x + t + s := by abel
  have hadd₄ : x + s + s + t = x + t + s + s := by abel
  have hadd₅ : x + s + w = x + w + s := by abel
  have hadd₆ : x + s + s + w = x + w + s + s := by abel
  have hsep := hd x
  have hsep' := hd (x + s)
  dsimp only [d] at hsep hsep'
  rw [hadd₁, hadd₃, hadd₅] at hsep
  rw [hadd₁, hadd₂, hadd₃, hadd₄, hadd₅, hadd₆] at hsep'
  -- Summing the three equal differences bounds 3d(x) between -2 and 2.
  have hzero : d x = 0 := by
    dsimp only [d]
    have b1 := hbound (x + t + w)
    have b2 := hbound (x + t)
    have b3 := hbound (x + w)
    have b4 := hbound x
    omega
  have hzero' : (d x : ℂ) = 0 := by rw [hzero, Int.cast_zero]
  simp only [d, Int.cast_sub, hcast, sub_eq_zero] at hzero'
  exact hzero'

/-- If both square-prime low modes of B are nonzero, a top zero of A forces
A to be periodic in the singleton direction, regardless of cardinality. -/
theorem singleton_period_of_missing_both_low_primes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (hPodd : 2 < P)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hPmode : ¬ cyclotomic P ℤ ∣ maskPolynomial B)
    (hQmode : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (s t w : ZMod (P ^ 2 * Q ^ 2 * R)) (hs : addOrderOf s = P)
    (ht : addOrderOf t = Q) (hw : R • w = 0) :
    ∀ x, x + w ∈ A ↔ x ∈ A := by
  have ht0 : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have htne : t ≠ 0 := by
    intro hz
    rw [hz, addOrderOf_zero] at ht
    exact hQ.ne_one ht.symm
  have hd := mixed_difference_zero_of_missing_prime hP hQ hR hPodd
    A B h hTop hPmode s t w hs ht0 hw
  have hforbid (x) (hx : x ∈ A) : x + t ∉ A := by
    intro hx'
    apply no_prime_difference hQ A B h hQmode hx' hx
    · simpa only [add_sub_cancel_left] using ht0
    · intro he
      exact htne (add_left_cancel (he.trans (add_zero _).symm))
  intro x
  have hx := hd x
  by_cases hmem : x ∈ A <;> by_cases hmem' : x + w ∈ A
  · simp [hmem, hmem']
  · have hn := hforbid x hmem
    exfalso
    by_cases hz : x + t + w ∈ A <;>
      norm_num [indicator_apply, hmem, hmem', hn, hz] at hx
  · have hn : x + t + w ∉ A := by simpa only [add_right_comm] using hforbid (x + w) hmem'
    exfalso
    by_cases hz : x + t ∈ A <;>
      norm_num [indicator_apply, hmem, hmem', hn, hz] at hx
  · simp [hmem, hmem']

private theorem addOrderOf_cofactor_product {k d : ℕ} [NeZero (k * d)]
    (hd : 0 < d) : addOrderOf (↑k : ZMod (k * d)) = d := by
  have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left d k)
  rwa [Nat.mul_div_cancel _ hd] at he

private theorem dvd_card_of_period_with_pure_frequency {n p j k : ℕ} [NeZero n]
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (t : ZMod n)
    (hperiod : ∀ x, x + t ∈ A ↔ x ∈ A)
    (hk : addOrderOf (k : ZMod n) = p ^ (j + 1))
    (hnt : ¬ addOrderOf t ∣ k) : p ∣ A.card := by
  apply prime_dvd_card_of_pure_cyclotomic_mode (j := j) hp A
  rw [← hk, ← spectral_sum_zero_iff_cyclotomic_order A]
  have hd : 𝓕 (indicator A) (-(k : ZMod n)) = 0 := by
    by_contra hne
    have hchar := (periodic_iff_fourier_support (indicator A) t).mp
      (fun x => by simp only [indicator_apply, hperiod x]) (-(k : ZMod n)) hne
    rw [character_eq_stdAddChar, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at hchar
    have hz := ZMod.injective_stdAddChar hchar
    rw [mul_neg, neg_eq_zero, mul_comm, ← nsmul_eq_mul] at hz
    exact hnt (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  rwa [dft_indicator, neg_neg] at hd

/-- The balanced missing-smaller-prime signature at R=2: if A has zeros at
orders N and Q, while its spectrum B has no zero at order P, A is invariant
under the order-two translation. Neither a zero of B at N nor vanishing
order-two modes are needed for this implication. -/
theorem balanced_two_periodic_of_missing_smaller_prime {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hPodd : 2 < P) (hPQ : P < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ B A)
    (hsize : A.card = 2 * P * Q)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial A)
    (hQmode : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hPmode : ¬ cyclotomic P ℤ ∣ maskPolynomial B) :
    ∀ x : ZMod (P ^ 2 * Q ^ 2 * 2),
      x + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∈ A ↔ x ∈ A := by
  classical
  let n := P ^ 2 * Q ^ 2 * 2
  let s : ZMod n := ↑(P * Q ^ 2 * 2 : ℕ)
  let t : ZMod n := ↑(P ^ 2 * Q * 2 : ℕ)
  let w : ZMod n := ↑(P ^ 2 * Q ^ 2 : ℕ)
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hs : addOrderOf s = P := by
    have he : n = (P * Q ^ 2 * 2) * P := by dsimp [n]; ring
    have hdiv : P ∣ n := ⟨_, he.trans (mul_comm _ _)⟩
    have he' : n / P = P * Q ^ 2 * 2 :=
      (congrArg (fun a => a / P) he).trans (Nat.mul_div_cancel _ hP.pos)
    simpa only [he', s] using addOrderOf_cast_cofactor hdiv 
  have ht : addOrderOf t = Q := by
    have he : n = (P ^ 2 * Q * 2) * Q := by dsimp [n]; ring
    have hdiv : Q ∣ n := ⟨_, he.trans (mul_comm _ _)⟩
    have he' : n / Q = P ^ 2 * Q * 2 :=
      (congrArg (fun a => a / Q) he).trans (Nat.mul_div_cancel _ hQ.pos)
    simpa only [he', t] using addOrderOf_cast_cofactor hdiv
  have hw : addOrderOf w = 2 := by
    exact addOrderOf_cofactor_product (k := P ^ 2 * Q ^ 2) (by decide)
  have ht0 : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have hw0 : 2 • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw])
  have hc := mixed_difference_zero_of_missing_prime hP hQ Nat.prime_two hPodd
    A B h hTop hPmode s t w hs ht0 hw0
  have hqp : Q ∣ n := dvd_trans (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0))
    (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  let f := ZMod.castHom hqp (ZMod Q)
  have hft : f t = 0 := by
    change f (↑(P ^ 2 * Q * 2 : ℕ) : ZMod n) = 0
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
  have hfw : f w = 0 := by
    change f (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod n) = 0
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _)
  have hq2 : 2 < Q := hPodd.trans hPQ
  have hnt : ¬ Q ∣ P ^ 2 * 2 := by
    intro hd
    rcases hQ.dvd_mul.mp hd with hd | hd
    · have he := ((Nat.dvd_prime hP).mp (hQ.dvd_of_dvd_pow hd)).resolve_left hQ.ne_one
      exact hPQ.ne he.symm
    · exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) hd)
  have hn2 : ¬ 2 ∣ P ^ 2 * Q ^ 2 := by
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with hd | hd
    · rcases (Nat.dvd_prime hP).mp (Nat.prime_two.dvd_of_dvd_pow hd) with he | he <;> omega
    · rcases (Nat.dvd_prime hQ).mp (Nat.prime_two.dvd_of_dvd_pow hd) with he | he <;> omega
  have hk : addOrderOf (↑(P ^ 2 * 2 : ℕ) : ZMod n) = Q ^ (1 + 1) := by
    have he : n = (P ^ 2 * 2) * Q ^ 2 := by dsimp [n]; ring
    have hdiv : Q ^ 2 ∣ n := ⟨_, he.trans (mul_comm _ _)⟩
    have he' : n / Q ^ 2 = P ^ 2 * 2 :=
      (congrArg (fun a => a / Q ^ 2) he).trans (Nat.mul_div_cancel _ (pow_pos hQ.pos _))
    simpa only [he'] using addOrderOf_cast_cofactor hdiv
  have hminus (v : ZMod Q) :
      (A.filter (fun a => f a = v ∧ a + w ∉ A)).card = 0 := by
    -- Separate unpaired points (a union of Q-lines) from paired points.
    let C := A.filter (fun a => f a = v ∧ a + w ∉ A)
    let D := A.filter (fun a => f a = v ∧ a + w ∈ A)
    have htC (x : ZMod n) : x + t ∈ C ↔ x ∈ C := by
      simp only [C, Finset.mem_filter, map_add, hft, add_zero]
      have hiff : (x + t ∈ A ∧ x + t + w ∉ A) ↔ (x ∈ A ∧ x + w ∉ A) := by
        have hx := hc x
        by_cases h₁ : x + t ∈ A <;> by_cases h₂ : x + t + w ∈ A <;>
          by_cases h₃ : x ∈ A <;> by_cases h₄ : x + w ∈ A <;>
          simp [indicator_apply, h₁, h₂, h₃, h₄] at hx ⊢ <;> norm_num at hx
      tauto
    have hwD (x : ZMod n) : x + w ∈ D ↔ x ∈ D := by
      have hsimp : x + w + w = x := by rw [add_assoc, ← two_nsmul, hw0, add_zero]
      simp only [D, Finset.mem_filter, map_add, hfw, add_zero, hsimp]
      tauto
    have hC : Q ∣ C.card := dvd_card_of_period_with_pure_frequency hQ C t htC hk (by simpa only [ht] using hnt)
    have hd : addOrderOf w = 2 ^ (0 + 1) := by simpa using hw
    have hD : 2 ∣ D.card := dvd_card_of_period_with_pure_frequency
      Nat.prime_two D w hwD hd (by simpa only [hw] using hn2)
    have hdisj : Disjoint C D := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2
    have hunion : C ∪ D = A.filter (fun a => f a = v) := by
      ext x
      simp only [C, D, Finset.mem_union, Finset.mem_filter]
      tauto
    have hm : Q * residueCount hqp A v = Q * (2 * P) := by
      rw [← card_eq_prime_mul_residueCount hQ A hqp hQmode, hsize]
      ac_rfl
    have hcounts : C.card + D.card = 2 * P := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact Nat.eq_of_mul_eq_mul_left hQ.pos hm
    have hCe : 2 ∣ C.card := by
      obtain ⟨d, hd⟩ := hD
      refine ⟨P - d, ?_⟩
      omega
    have hCQ : 2 * Q ∣ C.card := by
      have hcop : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hh
        rcases (Nat.dvd_prime hQ).mp hh with he | he <;> omega)
      exact hcop.mul_dvd_of_dvd_of_dvd hCe hC
    apply Nat.eq_zero_of_dvd_of_lt hCQ
    omega
  intro x
  have ha (a : ZMod n) (hxa : a ∈ A) : a + w ∈ A := by
    by_contra hf'
    have hm : a ∈ A.filter (fun b => f b = f a ∧ b + w ∉ A) :=
      Finset.mem_filter.mpr ⟨hxa, rfl, hf'⟩
    have hpos := Finset.card_pos.mpr ⟨a, hm⟩
    rw [hminus] at hpos
    omega
  constructor
  · intro hx
    have hsimp : x + w + w = x := by rw [add_assoc, ← two_nsmul, hw0, add_zero]
    simpa only [hsimp] using ha (x + w) hx
  · exact ha x

/-- An order-two-periodic set in an even cyclic group is the full preimage
of its projection to half the modulus. -/
theorem fiberPreimage_of_order_two_period {m : ℕ} [NeZero m] [NeZero (m * 2)]
    (A : Finset (ZMod (m * 2)))
    (h : ∀ x : ZMod (m * 2), x + (m : ZMod (m * 2)) ∈ A ↔ x ∈ A) :
    fiberPreimage (k := 2)
      (A.image (ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m))) = A := by
  classical
  rw [fiberPreimage_eq_filter]
  let f := ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  change (∃ a ∈ A, f a = f x) ↔ x ∈ A
  constructor
  · rintro ⟨a, ha, he⟩
    have hz : f (x - a) = 0 := by rw [map_sub, he, sub_self]
    have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_right_factor_of_cast_eq_zero (x - a) hz)
    have hz' : (↑(2 * (x - a).val : ℕ) : ZMod (m * 2)) = 0 := by
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul, Nat.cast_ofNat] using h2
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz'
    obtain ⟨d, hd'⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      (show 2 * m ∣ 2 * (x - a).val by simpa only [mul_comm 2 m] using hd)
    have hlt := ZMod.val_lt (x - a)
    have hle : d < 2 := by
      rw [hd'] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with rfl | rfl
    · have heq : x - a = 0 := by simpa using congrArg (Nat.cast : ℕ → ZMod (m * 2)) hd'
      exact sub_eq_zero.mp heq ▸ ha
    · have heq : x - a = (m : ZMod (m * 2)) := by
        simpa using congrArg (Nat.cast : ℕ → ZMod (m * 2)) hd'
      have heq' : x = a + (m : ZMod (m * 2)) := by
        rw [add_comm, ← heq, sub_add_cancel]
      rw [heq']
      exact (h a).mpr ha
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Periodicity closes the balanced signature relative to explicit
smaller-group tiling and common-complement statements. -/
theorem tiles_balanced_of_missing_smaller_prime {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2)] [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPodd : 2 < P) (hPQ : P < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ B A)
    (hsize : A.card = 2 * P * Q)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial A)
    (hQmode : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hPmode : ¬ cyclotomic P ℤ ∣ maskPolynomial B)
    (hlower : ∀ C : Finset (ZMod (P ^ 2 * Q ^ 2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hcommon : ∀ C : Finset (ZMod (P ^ 2 * Q ^ 2)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (P ^ 2 * Q ^ 2)),
      ∀ S : Finset (ZMod (P ^ 2 * Q ^ 2)), IsSpectrum _ S C → ∀ x : ZMod (P ^ 2 * Q ^ 2),
      ∃! p : ZMod (P ^ 2 * Q ^ 2) × ZMod (P ^ 2 * Q ^ 2),
        p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles (P ^ 2 * Q ^ 2 * 2) A ∧ Tiles (P ^ 2 * Q ^ 2 * 2) B := by
  classical
  let m := P ^ 2 * Q ^ 2
  let f := ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m)
  let C := A.image f
  have hper := balanced_two_periodic_of_missing_smaller_prime
    hP hQ hPodd hPQ A B h hsize hTop hQmode hPmode
  have hC : fiberPreimage (k := 2) C = A := fiberPreimage_of_order_two_period A hper
  have hA : A.Nonempty := Finset.card_pos.mp (by
    rw [hsize]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hP.pos) hQ.pos)
  have hC' : C.Nonempty := hA.image f
  have hh : IsSpectrum _ (fiberPreimage (k := 2) C) B := by
    rw [hC]
    exact isSpectrum_swap h
  have hCs : Spectral m C := (spectral_iff_exists_isSpectrum _ C).2
    ⟨actualSlice B (0 : Fin 2), isSpectrum_swap (isSpectrum_actual_periodic_slice C B hC' hh 0)⟩
  simpa only [hC] using tiles_periodic_spectral_pair C B hC' hh
    (hlower C hC' hCs) (hcommon C hC' hCs)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.full_mode_mixed_difference_periodic
#print axioms FugledeP2Q2R.mixed_difference_zero_of_missing_prime
#print axioms FugledeP2Q2R.singleton_period_of_missing_both_low_primes
#print axioms FugledeP2Q2R.balanced_two_periodic_of_missing_smaller_prime
#print axioms FugledeP2Q2R.fiberPreimage_of_order_two_period
#print axioms FugledeP2Q2R.tiles_balanced_of_missing_smaller_prime
