module
public import SingletonTwoBothPrimitiveAndDoubleZeroSplit
public import BalancedBothTopPure
public import BalancedMarginalPeriod
public import SingletonPeriodicModes

public section
open scoped BigOperators ZMod
open Polynomial
namespace FugledeP2Q2R

private theorem smallSingletonLows_cast_zero_of_torsion {n p q : ℕ} [NeZero n]
    (hd : p ∣ n) (hq : q ∣ n) (hc : q ∣ n/p) (s : ZMod n) (hs : p • s = 0) :
    ZMod.castHom hq (ZMod q) s = 0 := by
  obtain ⟨i,rfl⟩ := (singletonTwoAxis_range_iff hd s).mpr hs
  change ZMod.castHom hq (ZMod q) ((i.val : ZMod n) * ((n/p : ℕ) : ZMod n)) = 0
  rw [map_mul,map_natCast,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hc,mul_zero]

private theorem smallSingletonLows_contradiction_of_period_frequency {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (t : ZMod n) (k : ℕ)
    (hclosed : ∀ a ∈ A, a+t ∈ A) (hnd : ¬ addOrderOf t ∣ k) :
    cyclotomic (addOrderOf (k : ZMod n)) ℤ ∣ maskPolynomial A := by
  classical
  let e := (Equiv.addRight t).toEmbedding
  have hsub : A.map e ⊆ A := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨a,ha,rfl⟩
    exact hclosed a ha
  have he : A.map e = A := Finset.eq_of_subset_of_card_le hsub (by simp)
  have hmem (x : ZMod n) : x+t ∈ A ↔ x ∈ A := by
    constructor
    · intro hx
      rw [← he] at hx
      obtain ⟨a,ha,hax⟩ := Finset.mem_map.mp hx
      have hax' : a+t = x+t := hax
      exact (add_right_cancel hax') ▸ ha
    · exact hclosed x
  rw [← spectral_sum_zero_iff_cyclotomic_order A]
  have hd : 𝓕 (indicator A) (-(k : ZMod n)) = 0 := by
    by_contra hne
    have hchar := (periodic_iff_fourier_support (indicator A) t).mp
      (fun x => by simp only [indicator_apply, hmem x]) (-(k : ZMod n)) hne
    rw [character_eq_stdAddChar, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at hchar
    have hz := ZMod.injective_stdAddChar hchar
    rw [mul_neg,neg_eq_zero,mul_comm,← nsmul_eq_mul] at hz
    exact hnd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  rwa [dft_indicator,neg_neg] at hd

private theorem smallSingletonLows_square_absent {n p : ℕ}
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (hpv : ¬ p^2 ∣ A.card)
    (hP : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬ cyclotomic (p^2) ℤ ∣ maskPolynomial A := by
  intro hP2
  have H := card_dvd_of_prime_power_modes hp A ({0,1} : Finset ℕ) (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hP
    · exact hP2)
  exact hpv (by simpa using H)

/-- With room for only PR points in each low-Q row, the unsigned
double-square zero would force every actual line to be a P-line,
contradicting the already missing P² mode. -/
theorem balanced_small_singleton_Q_zero_and_top_force_double_square_nonzero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hRQ : R < Q)
    (A : Finset (ZMod (P^2*Q^2*R))) (hs : A.card = P*Q*R)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hmP2 : ¬ cyclotomic (P^2) ℤ ∣ maskPolynomial A) :
    ¬ cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
  classical
  intro hMix
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hnP : n = (P*Q^2*R)*P := by dsimp [n]; ring
  have hnQ : n = (P^2*Q*R)*Q := by dsimp [n]; ring
  have hdP : P ∣ n := hnP ▸ Nat.dvd_mul_left _ _
  have hdQ : Q ∣ n := hnQ ▸ Nat.dvd_mul_left _ _
  have hNP : Q ∣ n/P := by
    rw [hnP,Nat.mul_div_cancel _ hP.pos]
    exact (dvd_pow_self Q (by decide)).trans
      ((Nat.dvd_mul_left _ P).trans (Nat.dvd_mul_right _ R))
  have hNQ : Q ∣ n/Q := by
    rw [hnQ,Nat.mul_div_cancel _ hQ.pos]
    exact (Nat.dvd_mul_left Q (P^2)).trans (Nat.dvd_mul_right _ R)
  let f := ZMod.castHom hdQ (ZMod Q)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    periodic_parts_of_primitive_and_double_square_zero hP hQ hR A hMix hTopA
  have hEempty : E = ∅ := by
    by_contra he
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
    let v := f a
    let Dv := D.filter (fun x => f x = v)
    let Ev := E.filter (fun x => f x = v)
    have hDvP : P ∣ Dv.card := by
      apply dvd_card_of_torsion_closed_cyclic hnP hP.pos Dv
      intro x hx s hs
      obtain ⟨hxd,hxv⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hD x hxd s hs,?_⟩
      rw [map_add,hxv,show f s = 0 from smallSingletonLows_cast_zero_of_torsion hdP hdQ hNP s hs,add_zero]
    have hEvQ : Q ∣ Ev.card := by
      apply dvd_card_of_torsion_closed_cyclic hnQ hQ.pos Ev
      intro x hx s hs
      obtain ⟨hxe,hxv⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hE x hxe s hs,?_⟩
      rw [map_add,hxv,show f s = 0 from smallSingletonLows_cast_zero_of_torsion hdQ hdQ hNQ s hs,add_zero]
    have hEvPos : 0 < Ev.card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    have had : Disjoint Dv Ev := Finset.disjoint_left.mpr (by
      intro x hxD hxE
      exact Finset.disjoint_left.mp hDE (Finset.mem_filter.mp hxD).1 (Finset.mem_filter.mp hxE).1)
    have hsum : Dv.card + Ev.card = P*R := by
      have hcard := card_eq_prime_mul_residueCount hQ A hdQ hQA v
      change A.card = Q*(A.filter (fun x => f x = v)).card at hcard
      have hunion : Dv ∪ Ev = A.filter (fun x => f x = v) := by
        change D.filter _ ∪ E.filter _ = _
        rw [← Finset.filter_union,hu]
      rw [← hunion,Finset.card_union_of_disjoint had,hs,
        show P*Q*R = Q*(P*R) by ring] at hcard
      exact (Nat.eq_of_mul_eq_mul_left hQ.pos hcard).symm
    have hEvP : P ∣ Ev.card := (Nat.dvd_add_iff_right hDvP).mpr
      (hsum.symm ▸ Nat.dvd_mul_right P R)
    have hEvPQ : P*Q ∣ Ev.card :=
      ((Nat.coprime_primes hP hQ).mpr hPQ).mul_dvd_of_dvd_of_dvd hEvP hEvQ
    have hle := Nat.le_of_dvd hEvPos hEvPQ
    have hbig : P*R < P*Q := Nat.mul_lt_mul_of_pos_left hRQ hP.pos
    omega
  have hDfull : D = A := by simpa [hEempty] using hu
  let t : ZMod n := (n/P : ℕ)
  have ht : addOrderOf t = P := addOrderOf_cast_cofactor hdP
  have ht0 : P • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have hdSq : P^2 ∣ n := ⟨Q^2*R,by dsimp [n]; ring⟩
  have hk : addOrderOf ((n/(P^2) : ℕ) : ZMod n) = P^2 := addOrderOf_cast_cofactor hdSq
  have hnd : ¬ addOrderOf t ∣ n/(P^2) := by
    rw [ht,show n = (Q^2*R)*(P^2) by dsimp [n]; ring,
      Nat.mul_div_cancel _ (pow_pos hP.pos 2)]
    exact hP.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hP hQ).mpr hPQ).pow_right 2).mul_right
        ((Nat.coprime_primes hP hR).mpr hPR))
  have hc : ∀ a ∈ A, a+t ∈ A := fun a ha => hDfull ▸ hD a (hDfull.symm ▸ ha) t ht0
  have hz := smallSingletonLows_contradiction_of_period_frequency A t (n/(P^2)) hc hnd
  rw [hk] at hz
  exact hmP2 hz

private theorem smallSingletonLows_square_not_dvd_left {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) : ¬p^2 ∣ p*q*r := by
  intro hd
  rw [pow_two, mul_assoc] at hd
  exact (hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq).mul_right
    ((Nat.coprime_primes hp hr).mpr hpr))) (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)

/-- A balanced member with both squared-prime low modes zero and its
primitive mode zero, when the singleton prime is smaller than Q,
is genuinely R-periodic and has an explicitly tileable mate. Neither
A's singleton mode nor B's primitive mode is assumed. -/
theorem balanced_small_singleton_low_odd_zeros_and_top_period_and_partner_tile {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hRQ : R < Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    (∀ a ∈ A, ∀ s : ZMod (P^2*Q^2*R), R • s = 0 → a+s ∈ A) ∧ Tiles _ B := by
  let n := P^2*Q^2*R
  have hPN : ¬P^2 ∣ P*Q*R :=
    smallSingletonLows_square_not_dvd_left hP hQ hR hPQ.ne hPR
  have hQN : ¬Q^2 ∣ P*Q*R := by
    rw [mul_comm P Q]
    exact smallSingletonLows_square_not_dvd_left hQ hP hR hPQ.ne.symm hRQ.ne.symm
  have hmP2 := smallSingletonLows_square_absent hP A (hs.symm ▸ hPN) hPA
  have hmQ2 := smallSingletonLows_square_absent hQ A (hs.symm ▸ hQN) hQA
  have hmMix := balanced_small_singleton_Q_zero_and_top_force_double_square_nonzero
    hP hQ hR hPQ.ne hPR hRQ A hs hQA hTopA hmP2
  obtain ⟨T,hT,hPT,hQT,htile⟩ := balanced_low_digit_rectangle_complement
    hP hQ hR hPQ.ne hPR hRQ.ne.symm A B h hs hmP2 hmQ2 hmMix
  have hvPT : ¬P^2 ∣ T.card := fun hd => hPN (dvd_mul_of_dvd_left (hT ▸ hd) R)
  have hvQT : ¬Q^2 ∣ T.card := fun hd => hQN (dvd_mul_of_dvd_left (hT ▸ hd) R)
  have hP2B := (tile_or_complement_has_divisor_mode B T htile
    ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ R))
    (one_lt_pow₀ hP.one_lt (by decide))).resolve_right
    (smallSingletonLows_square_absent hP T hvPT hPT)
  have hQ2B := (tile_or_complement_has_divisor_mode B T htile
    ((Nat.dvd_mul_left (Q^2) (P^2)).trans (Nat.dvd_mul_right _ R))
    (one_lt_pow₀ hQ.one_lt (by decide))).resolve_right
    (smallSingletonLows_square_absent hQ T hvQT hQT)
  have hPB : ¬ cyclotomic P ℤ ∣ maskPolynomial B := fun hp =>
    smallSingletonLows_square_absent hP B ((h.1.trans hs).symm ▸ hPN) hp hP2B
  have hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B := fun hq =>
    smallSingletonLows_square_absent hQ B ((h.1.trans hs).symm ▸ hQN) hq hQ2B
  refine ⟨?_,⟨T,htile⟩⟩
  have pd : P ∣ n := (dvd_pow_self P (by decide)).trans
    ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ R))
  let t : ZMod n := (n/P : ℕ)
  have ht : addOrderOf t = P := addOrderOf_cast_cofactor pd
  have ht0 : P • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have hQ3 : 3 ≤ Q := hP.two_le.trans_lt hPQ
  intro a ha s hss
  have hnot : a+t ∉ A := by
    intro hab
    have hneq : a+t ≠ a := by
      intro he
      have hz : t = 0 := add_left_cancel (he.trans (add_zero a).symm)
      rw [hz,addOrderOf_zero] at ht
      exact hP.ne_one ht.symm
    exact hPB (by simpa only [add_sub_cancel_left,ht] using
      isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) (a+t) hab a ha hneq)
  have he := top_zero_missing_odd_prime_implies_rectangle hP hQ hR
    (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) hQ3 B A (isSpectrum_swap h) hTopA hQB t s ht0 hss a
  rw [add_right_comm a t s,add_comm (indicator A (a+t))] at he
  exact member_shift_of_binary_rectangle_forbidden_opposite A a s t ha hnot he

/-- Since the mate already has the explicit digit-box complement, the
bilateral conclusion needs only spectral-to-tiling for the R-quotient. -/
theorem tiles_both_balanced_small_singleton_low_odd_zeros_and_top {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hRQ : R < Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (lower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  obtain ⟨hp,htB⟩ := balanced_small_singleton_low_odd_zeros_and_top_period_and_partner_tile
    hP hQ hR hPQ hPR hRQ A B h hs hPA hQA hTopA
  let m := P^2*Q^2
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m R) (ZMod m))
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hC : C.Nonempty := hA.image _
  have he : A = fiberPreimage (k := R) C := eq_fiberPreimage_of_torsion_closure A hp
  have h' : IsSpectrum (m*R) (fiberPreimage (k := R) C) B := he ▸ h
  have hSC : Spectral m C :=
    ⟨actualSlice B 0, isSpectrum_swap (isSpectrum_actual_periodic_slice C B hC h' 0)⟩
  exact ⟨he.symm ▸ tiles_fiberPreimage (k := R) C (lower C hC hSC),htB⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_small_singleton_Q_zero_and_top_force_double_square_nonzero
#print axioms FugledeP2Q2R.balanced_small_singleton_low_odd_zeros_and_top_period_and_partner_tile
#print axioms FugledeP2Q2R.tiles_both_balanced_small_singleton_low_odd_zeros_and_top
