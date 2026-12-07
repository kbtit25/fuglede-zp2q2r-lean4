module

public import SpectrumDigits
public import CyclicDigits
public import PrimeEquidistribution
public import SpectralCellRectangles

/-! Balanced size with the singleton prime larger than both squared primes:
the mixed low order QR is forced in the all-low-zero branch. -/

public section
open scoped BigOperators ZMod
open Polynomial

namespace FugledeP2Q2R

private def forceQRCrt {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P ^ 2 * Q ^ 2 * R) ≃+* (ZMod (P * P) × ZMod (Q * Q)) × ZMod R :=
  let h₁ : ((P * P) * (Q * Q)).Coprime R := by
    simpa only [pow_two, pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left
        (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  let h₂ : (P * P).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans
      ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod R))))

private theorem forceQR_difference_order {n P Q R : ℕ}
    (e : ZMod n ≃+* (ZMod (P * P) × ZMod (Q * Q)) × ZMod R)
    (a b : ZMod n) (hx : (e a).1.1 = (e b).1.1) :
    addOrderOf (a - b) =
      Nat.lcm (addOrderOf ((e a).1.2 - (e b).1.2)) (addOrderOf ((e a).2 - (e b).2)) := by
  rw [← AddEquiv.addOrderOf_eq e.toAddEquiv (a - b)]
  change addOrderOf (e (a - b)) = _
  rw [map_sub, Prod.addOrderOf, Prod.addOrderOf]
  change Nat.lcm (Nat.lcm (addOrderOf ((e a).1.1 - (e b).1.1))
    (addOrderOf ((e a).1.2 - (e b).1.2))) (addOrderOf ((e a).2 - (e b).2)) = _
  rw [hx, sub_self, addOrderOf_zero, Nat.lcm_one_left]

private theorem forceQR_prime_order {r : ℕ} (hr : Nat.Prime r) {b : ZMod r}
    (hb : b ≠ 0) : addOrderOf b = r := by
  apply ((Nat.dvd_prime hr).mp ?_).resolve_left
    (fun h => hb (AddMonoid.addOrderOf_eq_one_iff.mp h))
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])

/-- Three absent orders in the spatial set give the pointwise packing bound
on its spectrum: each full P² coordinate has at most R points. -/
theorem spectrum_full_p_square_fiber_card_le_of_missing_QR_orders {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hQ2 : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial A)
    (hQ2R : ¬cyclotomic (Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hQR' : ¬cyclotomic (Q * R) ℤ ∣ maskPolynomial A)
    (hd : P * P ∣ P ^ 2 * Q ^ 2 * R) (x : ZMod (P * P)) :
    (B.filter (fun b => ZMod.castHom hd _ b = x)).card ≤ R := by
  classical
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let e := forceQRCrt hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne
  let q := ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q)
  let C := B.filter (fun b => ZMod.castHom hd _ b = x)
  have hf (b : ZMod (P ^ 2 * Q ^ 2 * R)) : (e b).1.1 = ZMod.castHom hd _ b := by
    rw [← ZMod.natCast_zmod_val b, map_natCast, map_natCast]
    rfl
  have hx {a b} (ha : a ∈ C) (hb : b ∈ C) : (e a).1.1 = (e b).1.1 := by
    rw [hf, hf, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  have hB {a} (ha : a ∈ C) : a ∈ B := (Finset.mem_filter.mp ha).1
  have hcop2 : (Q ^ 2).Coprime R := by
    simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hQ hR hQR.ne
  have hcop : Q.Coprime R := (Nat.coprime_primes hQ hR).mpr hQR.ne
  have hlow {a b} (ha : a ∈ C) (hb : b ∈ C) : q (e a).1.2 = q (e b).1.2 := by
    by_contra hn
    have hn' : q ((e a).1.2 - (e b).1.2) ≠ 0 := by rwa [map_sub, sub_ne_zero]
    have hne : a ≠ b := fun h => hn (by rw [h])
    have ho : addOrderOf ((e a).1.2 - (e b).1.2) = Q ^ 2 :=
      (primeSquare_order_ne_zero hQ (fun h => hn' (by rw [h, map_zero]))).resolve_left
        (fun h => hn' (primeSquare_cast_eq_zero_of_small_order (by rw [h])))
    have hh := isSpectrum_difference_forces_cyclotomic A B hs a (hB ha) b (hB hb) hne
    rw [forceQR_difference_order e a b (hx ha hb), ho] at hh
    by_cases hz : (e a).2 = (e b).2
    · rw [hz, sub_self, addOrderOf_zero, Nat.lcm_one_right] at hh
      exact hQ2 hh
    · rw [forceQR_prime_order hR (sub_ne_zero.mpr hz), hcop2.lcm_eq_mul] at hh
      exact hQ2R hh
  have hstar {a b} (ha : a ∈ C) (hb : b ∈ C) :
      (e a).1.2 = (e b).1.2 ∨ (e a).2 = (e b).2 := by
    by_contra hn
    push Not at hn
    obtain ⟨hq, hz⟩ := hn
    have hne : a ≠ b := fun h => hq (by rw [h])
    have hcast : q ((e a).1.2 - (e b).1.2) = 0 := by rw [map_sub, hlow ha hb, sub_self]
    have ho : addOrderOf ((e a).1.2 - (e b).1.2) = Q :=
      ((Nat.dvd_prime hQ).mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hcast)).resolve_left
        (fun h => hq (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)))
    have hh := isSpectrum_difference_forces_cyclotomic A B hs a (hB ha) b (hB hb) hne
    rw [forceQR_difference_order e a b (hx ha hb), ho,
      forceQR_prime_order hR (sub_ne_zero.mpr hz), hcop.lcm_eq_mul] at hh
    exact hQR' hh
  by_cases hi : Set.InjOn (fun b => (e b).2) (↑C : Set _)
  · have h := Finset.card_le_card_of_injOn (fun b => (e b).2)
      (s := C) (t := (Finset.univ : Finset (ZMod R))) (fun _ _ => Finset.mem_univ _) hi
    change C.card ≤ R
    simpa [ZMod.card] using h
  · change ¬ (∀ ⦃a⦄, a ∈ (↑C : Set _) → ∀ ⦃b⦄, b ∈ (↑C : Set _) → (e a).2 = (e b).2 → a = b) at hi
    push Not at hi
    obtain ⟨a,ha,b,hb,hab,hn⟩ := hi
    have ha' : a ∈ C := ha
    have hb' : b ∈ C := hb
    have hneq : (e a).1.2 ≠ (e b).1.2 := fun h => hn
      (e.injective (Prod.ext (Prod.ext (hx ha' hb') h) hab))
    have hz (c) (hc : c ∈ C) : (e c).2 = (e a).2 := by
      by_contra h
      have h₁ := (hstar hc ha').resolve_right h
      have h₂ := (hstar hc hb').resolve_right (fun hh => h (hh.trans hab.symm))
      exact hneq (h₁.symm.trans h₂)
    let g := fun b => (cyclicDigits Q Q (e b).1.2).2
    have hgi : Set.InjOn g (↑C : Set _) := by
      intro c hc d hd hcd
      have hc' : c ∈ C := hc
      have hd' : d ∈ C := hd
      apply e.injective
      refine Prod.ext (Prod.ext (hx hc' hd') ?_) ((hz c hc').trans (hz d hd').symm)
      apply (cyclicDigits Q Q).injective
      refine Prod.ext ?_ hcd
      simpa only [cyclicDigits_fst] using hlow hc' hd'
    have h := Finset.card_le_card_of_injOn g
      (s := C) (t := (Finset.univ : Finset (Fin Q))) (fun _ _ => Finset.mem_univ _) hgi
    change C.card ≤ R
    exact (by simpa using h : C.card ≤ Q).trans hQR.le

/-- If the pure Q mode vanishes at balanced size, the two mixed orders
QR and Q²R cannot both be missing. -/
theorem balanced_QR_zero_or_Q2R_zero {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hcard : A.card = P * Q * R)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A) :
    (cyclotomic (Q * R) ℤ ∣ maskPolynomial A) ∨
      (cyclotomic (Q ^ 2 * R) ℤ ∣ maskPolynomial A) := by
  classical
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  by_contra h
  push Not at h
  have hQ2 : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial A := by
    intro hQ2
    have hv := card_dvd_of_prime_power_modes hQ A {0, 1} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa using hQ0
      · simpa using hQ2)
    have hv' : Q ^ 2 ∣ A.card := by simpa using hv
    rw [hcard, pow_two, show P * Q * R = Q * (P * R) by ring] at hv'
    have hcop := ((Nat.coprime_primes hQ hP).mpr hPQ.ne.symm).mul_right
      ((Nat.coprime_primes hQ hR).mpr hQR.ne)
    exact (hQ.coprime_iff_not_dvd.mp hcop) ((Nat.mul_dvd_mul_iff_left hQ.pos).mp hv')
  let hd : P * P ∣ P ^ 2 * Q ^ 2 * R := by rw [← pow_two]; exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have hbnd := spectrum_full_p_square_fiber_card_le_of_missing_QR_orders hP hQ hR
    hPQ hQR A B hs hQ2 h.2 h.1 hd
  have hsum : B.card ≤ (P * P) * R := by
    calc
      B.card = ∑ x : ZMod (P * P), (B.filter (fun b => ZMod.castHom hd _ b = x)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _ : ZMod (P * P), R := Finset.sum_le_sum (fun x _ => hbnd x)
      _ = _ := by simp [ZMod.card]
  rw [hs.1, hcard] at hsum
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left hPQ hP.pos) hR.pos)) hsum

end FugledeP2Q2R

#print axioms FugledeP2Q2R.spectrum_full_p_square_fiber_card_le_of_missing_QR_orders
#print axioms FugledeP2Q2R.balanced_QR_zero_or_Q2R_zero
