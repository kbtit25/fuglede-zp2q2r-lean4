module

public import SingletonTwoBothPrimitiveAndDoubleZeroSplit
public import SingletonTwoBalancedDoubleNonzero
public import BalancedMarginalPeriod
public import LoneTopActualLines

/-! At exact balanced size with singleton two, the signature with both
odd low modes zero forces an explicit partner tiling and a true 2-period. -/

public section
open scoped BigOperators ZMod
open Polynomial
namespace FugledeP2Q2R

private theorem allLows_cast_zero_of_torsion {n p q : ℕ} [NeZero n]
    (hd : p ∣ n) (hq : q ∣ n) (hc : q ∣ n/p) (s : ZMod n) (hs : p • s = 0) :
    ZMod.castHom hq (ZMod q) s = 0 := by
  obtain ⟨i,rfl⟩ := (singletonTwoAxis_range_iff hd s).mpr hs
  change ZMod.castHom hq (ZMod q) ((i.val : ZMod n) * ((n/p : ℕ) : ZMod n)) = 0
  rw [map_mul,map_natCast,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hc,mul_zero]

private theorem allLows_contradiction_of_period_frequency {n : ℕ} [NeZero n]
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

private theorem allLows_square_absent {n p : ℕ}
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

/-- With room for only 2P points in each low-Q row, the unsigned
double-square zero would force every actual line to be a P-line,
contradicting the already missing P² mode. -/
theorem singleton_two_balanced_Q_zero_and_top_force_double_square_nonzero {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : P ≠ 2) (hQ2 : 2 < Q)
    (A : Finset (ZMod (P^2*Q^2*2))) (hs : A.card = P*Q*2)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hmP2 : ¬ cyclotomic (P^2) ℤ ∣ maskPolynomial A) :
    ¬ cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
  classical
  intro hMix
  let n := P^2*Q^2*2
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hnP : n = (P*Q^2*2)*P := by dsimp [n]; ring
  have hnQ : n = (P^2*Q*2)*Q := by dsimp [n]; ring
  have hdP : P ∣ n := hnP ▸ Nat.dvd_mul_left _ _
  have hdQ : Q ∣ n := hnQ ▸ Nat.dvd_mul_left _ _
  have hNP : Q ∣ n/P := by
    rw [hnP,Nat.mul_div_cancel _ hP.pos]
    exact (dvd_pow_self Q (by decide)).trans
      ((Nat.dvd_mul_left _ P).trans (Nat.dvd_mul_right _ 2))
  have hNQ : Q ∣ n/Q := by
    rw [hnQ,Nat.mul_div_cancel _ hQ.pos]
    exact (Nat.dvd_mul_left Q (P^2)).trans (Nat.dvd_mul_right _ 2)
  let f := ZMod.castHom hdQ (ZMod Q)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    singleton_two_periodic_split_of_top_and_double_square_zero hP hQ A hMix hTopA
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
      rw [map_add,hxv,show f s = 0 from allLows_cast_zero_of_torsion hdP hdQ hNP s hs,add_zero]
    have hEvQ : Q ∣ Ev.card := by
      apply dvd_card_of_torsion_closed_cyclic hnQ hQ.pos Ev
      intro x hx s hs
      obtain ⟨hxe,hxv⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hE x hxe s hs,?_⟩
      rw [map_add,hxv,show f s = 0 from allLows_cast_zero_of_torsion hdQ hdQ hNQ s hs,add_zero]
    have hEvPos : 0 < Ev.card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    have had : Disjoint Dv Ev := Finset.disjoint_left.mpr (by
      intro x hxD hxE
      exact Finset.disjoint_left.mp hDE (Finset.mem_filter.mp hxD).1 (Finset.mem_filter.mp hxE).1)
    have hsum : Dv.card + Ev.card = P*2 := by
      have hcard := card_eq_prime_mul_residueCount hQ A hdQ hQA v
      change A.card = Q*(A.filter (fun x => f x = v)).card at hcard
      have hunion : Dv ∪ Ev = A.filter (fun x => f x = v) := by
        change D.filter _ ∪ E.filter _ = _
        rw [← Finset.filter_union,hu]
      rw [← hunion,Finset.card_union_of_disjoint had,hs,
        show P*Q*2 = Q*(P*2) by ring] at hcard
      exact (Nat.eq_of_mul_eq_mul_left hQ.pos hcard).symm
    have hEvP : P ∣ Ev.card := (Nat.dvd_add_iff_right hDvP).mpr
      (hsum.symm ▸ Nat.dvd_mul_right P 2)
    have hEvPQ : P*Q ∣ Ev.card :=
      ((Nat.coprime_primes hP hQ).mpr hPQ).mul_dvd_of_dvd_of_dvd hEvP hEvQ
    have hle := Nat.le_of_dvd hEvPos hEvPQ
    have hbig : P*2 < P*Q := Nat.mul_lt_mul_of_pos_left hQ2 hP.pos
    omega
  have hDfull : D = A := by simpa [hEempty] using hu
  let t : ZMod n := (n/P : ℕ)
  have ht : addOrderOf t = P := addOrderOf_cast_cofactor hdP
  have ht0 : P • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have hdSq : P^2 ∣ n := ⟨Q^2*2,by dsimp [n]; ring⟩
  have hk : addOrderOf ((n/(P^2) : ℕ) : ZMod n) = P^2 := addOrderOf_cast_cofactor hdSq
  have hnd : ¬ addOrderOf t ∣ n/(P^2) := by
    rw [ht,show n = (Q^2*2)*(P^2) by dsimp [n]; ring,
      Nat.mul_div_cancel _ (pow_pos hP.pos 2)]
    exact hP.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hP hQ).mpr hPQ).pow_right 2).mul_right
        ((Nat.coprime_primes hP Nat.prime_two).mpr hP2))
  have hc : ∀ a ∈ A, a+t ∈ A := fun a ha => hDfull ▸ hD a (hDfull.symm ▸ ha) t ht0
  have hz := allLows_contradiction_of_period_frequency A t (n/(P^2)) hc hnd
  rw [hk] at hz
  exact hmP2 hz

/-- The balanced one-sided low zeros at P,Q already suffice. The
order-two zero is a consequence of the real period, not an assumption.
The mate tiles explicitly by the CRT low-digit rectangle. -/
theorem singleton_two_balanced_low_odd_zeros_and_top_period_and_partner_tile {P Q : ℕ}
    [NeZero (P^2*Q^2*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*2)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) :
    (∀ a ∈ A, ∀ s : ZMod (P^2*Q^2*2), 2 • s = 0 → a+s ∈ A) ∧ Tiles _ B := by
  let n := P^2*Q^2*2
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  have hPN : ¬ P^2 ∣ A.card := by
    rw [hs,pow_two,mul_assoc]
    intro hv
    exact hP.coprime_iff_not_dvd.mp (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right
      ((Nat.coprime_primes hP Nat.prime_two).mpr hP2)) (Nat.dvd_of_mul_dvd_mul_left hP.pos hv)
  have hQN : ¬ Q^2 ∣ A.card := by
    rw [hs,pow_two,show P*Q*2 = Q*(P*2) by ring]
    intro hv
    exact hQ.coprime_iff_not_dvd.mp (((Nat.coprime_primes hQ hP).mpr hPQ.symm).mul_right
      ((Nat.coprime_primes hQ Nat.prime_two).mpr hQ2)) (Nat.dvd_of_mul_dvd_mul_left hQ.pos hv)
  have hQ3 : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
  have hmP2 := allLows_square_absent hP A hPN hPA
  have hmQ2 := allLows_square_absent hQ A hQN hQA
  have hmMix := singleton_two_balanced_Q_zero_and_top_force_double_square_nonzero
    hP hQ hPQ hP2 hQ3 A hs hQA hTopA hmP2
  have ⟨hP2B,hQ2B⟩ := singleton_two_balanced_double_nonzero_forces_partner_squares
    hP hQ hPQ hP2 hQ2 A B h hs hmP2 hmQ2 hmMix
  have hPB : ¬ cyclotomic P ℤ ∣ maskPolynomial B := fun hp =>
    allLows_square_absent hP B (h.1.symm ▸ hPN) hp hP2B
  have hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B := fun hq =>
    allLows_square_absent hQ B (h.1.symm ▸ hQN) hq hQ2B
  refine ⟨?_,?_⟩
  · have pd : P ∣ n := (dvd_pow_self P (by decide)).trans
      ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ 2))
    let t : ZMod n := (n/P : ℕ)
    have ht : addOrderOf t = P := addOrderOf_cast_cofactor pd
    have ht0 : P • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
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
    have he := top_zero_missing_odd_prime_implies_rectangle hP hQ Nat.prime_two
      (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) hQ3 B A (isSpectrum_swap h) hTopA hQB t s ht0 hss a
    rw [add_right_comm a t s,add_comm (indicator A (a+t))] at he
    exact member_shift_of_binary_rectangle_forbidden_opposite A a s t ha hnot he
  · exact ⟨singletonTwoLowDigitBox (singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2),
      singleton_two_low_digit_box_tiles_partner hP hQ hPQ hP2 hQ2 A B h hs hmP2 hmQ2 hmMix⟩

/-- Because the mate is already tiled by an explicit box, the bilateral
conclusion requires only spectral-to-tiling on the 2-quotient. No external
common-complement assertion is needed. -/
theorem tiles_both_singleton_two_balanced_low_odd_zeros_and_top {P Q : ℕ}
    [NeZero (P^2*Q^2*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*2)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (lower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  obtain ⟨hp,htB⟩ := singleton_two_balanced_low_odd_zeros_and_top_period_and_partner_tile
    hP hQ hPQ hP2 hQ2 A B h hs hPA hQA hTopA
  let m := P^2*Q^2
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)⟩
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m))
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) (by decide : 0 < 2))
  have hC : C.Nonempty := hA.image _
  have he : A = fiberPreimage (k := 2) C := eq_fiberPreimage_of_torsion_closure A hp
  have h' : IsSpectrum (m*2) (fiberPreimage (k := 2) C) B := he ▸ h
  have hSC : Spectral m C :=
    ⟨actualSlice B 0, isSpectrum_swap (isSpectrum_actual_periodic_slice C B hC h' 0)⟩
  exact ⟨he.symm ▸ tiles_fiberPreimage (k := 2) C (lower C hC hSC),htB⟩

end FugledeP2Q2R
#print axioms FugledeP2Q2R.singleton_two_balanced_Q_zero_and_top_force_double_square_nonzero
#print axioms FugledeP2Q2R.singleton_two_balanced_low_odd_zeros_and_top_period_and_partner_tile
#print axioms FugledeP2Q2R.tiles_both_singleton_two_balanced_low_odd_zeros_and_top
