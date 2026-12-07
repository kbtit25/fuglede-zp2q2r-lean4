module

public import LowerOneSquareThreePrimesComplements
import all LowerPrimeSquareSingleton

/-! An odd-coordinate reduction of the forward implication of Somlai,
*Spectral sets in Z_(p²qr)*, Discrete Analysis 2023:5 (arXiv:1907.04398).
The stronger odd projection available here leaves one size class. -/

public section

namespace FugledeP2Q2R

private theorem use_common_for_tiles {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hc : ∃ T : Finset (ZMod n), ∀ S : Finset (ZMod n), IsSpectrum _ S B →
      ∀ x : ZMod n, ∃! w : ZMod n × ZMod n, w.1 ∈ S ∧ w.2 ∈ T ∧ w.1+w.2=x) :
    Tiles n A := by
  obtain ⟨T,hT⟩ := hc
  exact ⟨T,hT A h⟩

private theorem lower_prime_periodic_descent_inputs {p : ℕ} (hp : Nat.Prime p) :
    PeriodicDescentInputs p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply descent_inputs_of_common
  intro B hB hSB
  obtain ⟨A,h⟩ := (spectral_iff_exists_isSpectrum _ B).mp hSB
  by_cases hcard : B.card = 1
  · exact common_complement_of_card_one_or_full B (Or.inl hcard)
  · have hgt : 1 < A.card := by
      rw [h.1]
      have := Finset.card_pos.mpr hB
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hgt
    have hh := isSpectrum_difference_forces_cyclotomic B A h a ha b hb hab
    have hd : addOrderOf (a-b) ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
    have ho := ((Nat.dvd_prime hp).mp hd).resolve_left
      (fun he => hab (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp he)))
    rw [ho] at hh
    have hdiv := prime_dvd_card_of_pure_cyclotomic_mode (j := 0) hp B (by simpa using hh)
    exact common_complement_of_card_one_or_full B (Or.inr (le_antisymm
      ((Finset.card_le_univ B).trans (ZMod.card p).le)
      (Nat.le_of_dvd (Finset.card_pos.mpr hB) hdiv)))

/-- The square-free two-prime subgroup needed by the odd-square descent. -/
theorem lower_two_distinct_primes_periodic_descent_inputs {q r : ℕ}
    (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q ≠ r) : PeriodicDescentInputs (q*r) := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (q*r) := ⟨mul_ne_zero hq.ne_zero hr.ne_zero⟩
  let hc := (Nat.coprime_primes hq hr).mpr hqr
  apply descent_inputs_of_common
  intro B hB hSB
  by_cases hqmiss : 3 ≤ q ∧ ¬q ∣ B.card
  · exact common_of_odd_singleton_forget rfl hq hqmiss.1 hc B hB hSB hqmiss.2
      (lower_prime_periodic_descent_inputs hr)
  by_cases hrmiss : 3 ≤ r ∧ ¬r ∣ B.card
  · exact common_of_odd_singleton_forget (mul_comm _ _) hr hrmiss.1 hc.symm B hB hSB hrmiss.2
      (lower_prime_periodic_descent_inputs hq)
  obtain ⟨A,h⟩ := (spectral_iff_exists_isSpectrum _ B).mp hSB
  have hqE : q = 2 ∨ q ∣ B.card := by
    contrapose! hqmiss
    have := hq.two_le
    omega
  have hrE : r = 2 ∨ r ∣ B.card := by
    contrapose! hrmiss
    have := hr.two_le
    omega
  have hp := Finset.card_pos.mpr hB
  by_cases hqd : q ∣ B.card
  · by_cases hrd : r ∣ B.card
    · exact common_complement_of_card_one_or_full B (Or.inr (le_antisymm
        ((Finset.card_le_univ B).trans (ZMod.card _).le)
        (Nat.le_of_dvd hp (hc.mul_dvd_of_dvd_of_dvd hqd hrd))))
    · have hm : q*r = q*r^1 := by simp
      have hle := card_le_of_missing_primePower_size hm hr B A h hrd
      exact spectral_to_common_on_saturated_projection hm hr B
        (le_antisymm hle (Nat.le_of_dvd hp hqd)) hrd
  · by_cases hrd : r ∣ B.card
    · have hm : q*r = r*q^1 := by rw [pow_one,mul_comm]
      have hle := card_le_of_missing_primePower_size hm hq B A h hqd
      exact spectral_to_common_on_saturated_projection hm hq B
        (le_antisymm hle (Nat.le_of_dvd hp hrd)) hqd
    · exact (hqr ((hqE.resolve_right hqd).trans (hrE.resolve_right hrd).symm)).elim

private theorem odd_bounded_multiple_eq {m s : ℕ} (hm : 0 < m)
    (hs : s ∣ m) (hcap : m ≤ 2*s) (hs0 : 0 < s) (h2 : ¬2 ∣ m) : m = s := by
  obtain ⟨k,hk⟩ := hs
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => hm.ne' (by simp [hk,h]))
  have hkcap : k ≤ 2 := Nat.le_of_mul_le_mul_left (by rwa [← hk,mul_comm s 2]) hs0
  have hne : k ≠ 2 := by intro he; exact h2 (by rw [hk,he]; exact Nat.dvd_mul_left _ _)
  rw [hk,show k=1 by omega,mul_one]

private theorem prim_square_no_cube {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p ≠ q) (hpr : p ≠ r) :
    ¬p^3 ∣ (p*p)*(q*r) := by
  intro h
  rw [pow_succ, pow_two] at h
  exact hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq).mul_right
    ((Nat.coprime_primes hp hr).mpr hpr)) (Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hp.pos) h)

private theorem somlai_native_reduction {p q r : ℕ} [NeZero ((p*p)*(q*r))]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (A B : Finset (ZMod ((p*p)*(q*r)))) (hA : A.Nonempty)
    (h : IsSpectrum _ A B) :
    Tiles _ A ∨ (q = 2 ∧ A.card = p*r) ∨ (r = 2 ∧ A.card = p*q) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero (q*r) := ⟨mul_ne_zero hq.ne_zero hr.ne_zero⟩
  let : NeZero (p*(q*r)) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne _)⟩
  let : NeZero (p^2*q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  let : NeZero (p^2*r) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hr.ne_zero⟩
  let hpqc := (Nat.coprime_primes hp hq).mpr hpq
  let hprc := (Nat.coprime_primes hp hr).mpr hpr
  let hqrc := (Nat.coprime_primes hq hr).mpr hqr
  let n := (p*p)*(q*r)
  have hB := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have hSB := (spectral_iff_exists_isSpectrum n B).mpr ⟨A,isSpectrum_swap h⟩
  by_cases hpmiss : 3 ≤ p ∧ ¬p ∣ A.card
  · left
    exact (tiles_both_of_odd_primeSquare_projection hp hpmiss.1
      (by rw [← pow_two]; exact (hpqc.mul_right hprc).pow_left 2) A B hA h hpmiss.2
      (lower_two_distinct_primes_periodic_descent_inputs hq hr hqr).spectralTile).1
  by_cases hqmiss : 3 ≤ q ∧ ¬q ∣ A.card
  · exact Or.inl (use_common_for_tiles A B h
      (common_of_odd_singleton_forget (m := p^2*r) (by ring) hq hqmiss.1
        ((hpqc.symm.pow_right 2).mul_right hqrc) B hB hSB
        (h.1.symm ▸ hqmiss.2) (lower_prime_square_singleton_periodic_descent_inputs hp hr hpr)))
  by_cases hrmiss : 3 ≤ r ∧ ¬r ∣ A.card
  · exact Or.inl (use_common_for_tiles A B h
      (common_of_odd_singleton_forget (m := p^2*q) (by ring) hr hrmiss.1
        ((hprc.symm.pow_right 2).mul_right hqrc.symm) B hB hSB
        (h.1.symm ▸ hrmiss.2) (lower_prime_square_singleton_periodic_descent_inputs hp hq hpq)))
  have hpE : p = 2 ∨ p ∣ A.card := by
    contrapose! hpmiss
    have := hp.two_le
    omega
  have hqE : q = 2 ∨ q ∣ A.card := by
    contrapose! hqmiss
    have := hq.two_le
    omega
  have hrE : r = 2 ∨ r ∣ A.card := by
    contrapose! hrmiss
    have := hr.two_le
    omega
  have hpos := Finset.card_pos.mpr hA
  have hcap : A.card ≤ n := (Finset.card_le_univ A).trans (ZMod.card n).le
  by_cases hpd : p ∣ A.card
  · by_cases hqd : q ∣ A.card
    · by_cases hrd : r ∣ A.card
      · left
        have hqrD := hqrc.mul_dvd_of_dvd_of_dvd hqd hrd
        by_cases hp2 : p^2 ∣ A.card
        · have hnD : n ∣ A.card := by
            simpa only [n,pow_two] using ((hpqc.mul_right hprc).pow_left 2).mul_dvd_of_dvd_of_dvd hp2 hqrD
          exact use_common_for_tiles A B h (common_complement_of_card_one_or_full B
            (Or.inr (h.1.trans (le_antisymm hcap (Nat.le_of_dvd hpos hnD)))))
        · have hD := (hpqc.mul_right hprc).mul_dvd_of_dvd_of_dvd hpd hqrD
          have hlim := spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hp A B h hp2
          have hcard : A.card = p*(q*r) :=
            le_antisymm (by simpa only [mul_comm p (q*r)] using hlim) (Nat.le_of_dvd hpos hD)
          exact use_common_for_tiles A B h
            (common_complement_prime_coindex hp B (by rw [h.1,hcard]; ring)
              (prim_square_no_cube hp hq hr hpq hpr))
      · have hr2 := hrE.resolve_right hrd
        by_cases hp2 : p^2 ∣ A.card
        · left
          have hn : n = (p^2*q)*r^1 := by dsimp [n]; ring
          have hle := card_le_of_missing_primePower_size hn hr A B h hrd
          have hd := (hpqc.pow_left 2).mul_dvd_of_dvd_of_dvd hp2 hqd
          exact use_common_for_tiles A B h (spectral_to_common_on_saturated_projection hn hr B
            (h.1.trans (le_antisymm hle (Nat.le_of_dvd hpos hd))) (h.1.symm ▸ hrd))
        · have hlim := spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hp A B h hp2
          exact Or.inr (Or.inr ⟨hr2,odd_bounded_multiple_eq hpos
            (hpqc.mul_dvd_of_dvd_of_dvd hpd hqd) (hlim.trans_eq (by rw [hr2]; ring))
            (Nat.mul_pos hp.pos hq.pos) (hr2 ▸ hrd)⟩)
    · have hq2 := hqE.resolve_right hqd
      have hrd := hrE.resolve_left (fun he => hqr (hq2.trans he.symm))
      by_cases hp2 : p^2 ∣ A.card
      · left
        have hn : n = (p^2*r)*q^1 := by dsimp [n]; ring
        have hle := card_le_of_missing_primePower_size hn hq A B h hqd
        have hd := (hprc.pow_left 2).mul_dvd_of_dvd_of_dvd hp2 hrd
        exact use_common_for_tiles A B h (spectral_to_common_on_saturated_projection hn hq B
          (h.1.trans (le_antisymm hle (Nat.le_of_dvd hpos hd))) (h.1.symm ▸ hqd))
      · have hlim := spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hp A B h hp2
        exact Or.inr (Or.inl ⟨hq2,odd_bounded_multiple_eq hpos
          (hprc.mul_dvd_of_dvd_of_dvd hpd hrd) (hlim.trans_eq (by rw [hq2]; ring))
          (Nat.mul_pos hp.pos hr.pos) (hq2 ▸ hqd)⟩)
  · left
    have hp2 := hpE.resolve_right hpd
    have hqd := hqE.resolve_left (fun he => hpq (hp2.trans he.symm))
    have hrd := hrE.resolve_left (fun he => hpr (hp2.trans he.symm))
    have hn : n = (q*r)*p^2 := by dsimp [n]; ring
    have hle := card_le_of_missing_primePower_size hn hp A B h hpd
    have hd := hqrc.mul_dvd_of_dvd_of_dvd hqd hrd
    exact use_common_for_tiles A B h (spectral_to_common_on_saturated_projection hn hp B
      (h.1.trans (le_antisymm hle (Nat.le_of_dvd hpos hd))) (h.1.symm ▸ hpd))

theorem somlai_one_square_spectral_tiles_or_odd_balanced_two {p q r : ℕ} [NeZero (p^2*q*r)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (A : Finset (ZMod (p^2*q*r))) (hA : A.Nonempty) (h : Spectral _ A) :
    Tiles _ A ∨ (q = 2 ∧ A.card = p*r) ∨ (r = 2 ∧ A.card = p*q) := by
  have hn : p^2*q*r = (p*p)*(q*r) := by ring
  revert A
  rw [hn]
  intro A hA h
  let : NeZero ((p*p)*(q*r)) := ⟨mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) (mul_ne_zero hq.ne_zero hr.ne_zero)⟩
  obtain ⟨B,hB⟩ := (spectral_iff_exists_isSpectrum _ A).mp h
  exact somlai_native_reduction hp hq hr hpq hpr hqr A B hA hB

end FugledeP2Q2R

#print axioms FugledeP2Q2R.lower_two_distinct_primes_periodic_descent_inputs
#print axioms FugledeP2Q2R.somlai_one_square_spectral_tiles_or_odd_balanced_two
