module

public import BalancedQRPeriod
public import LoneTopActualLines

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R
set_option maxHeartbeats 800000

private theorem both_top_prime_square_not_dvd_balanced_left {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) : ¬p^2 ∣ p*q*r := by
  intro hd
  rw [pow_two, show p*q*r = p*(q*r) by ring] at hd
  exact (hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq).mul_right
    ((Nat.coprime_primes hp hr).mpr hpr))) ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd)

private def bothTopPureCrt {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P^2*Q^2*R) ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R :=
  let h₁ : ((P*P)*(Q*Q)).Coprime R := by
    simpa only [pow_two,pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  let h₂ : (P*P).Coprime (Q*Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod R))))

private theorem both_top_square_absent_of_low {n p : ℕ}
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (hd : ¬p^2 ∣ A.card)
    (h0 : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (p^2) ℤ ∣ maskPolynomial A := by
  intro h2
  apply hd
  have h := card_dvd_of_prime_power_modes hp A {0,1} (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using h0
    · simpa using h2)
  simpa using h

private theorem digit_difference_square_order {p : ℕ} [NeZero p] [NeZero (p*p)]
    (hp : Nat.Prime p) {i j : Fin p} (hij : i ≠ j) :
    addOrderOf ((i.val : ZMod (p*p)) - j.val) = p^2 := by
  let f := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
  have hn : f ((i.val : ZMod (p*p))-j.val) ≠ 0 := by
    rw [map_sub,map_natCast,map_natCast,sub_ne_zero]
    intro h
    exact hij (Fin.ext (by simpa only [ZMod.val_natCast_of_lt i.isLt,
      ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val h))
  exact (primeSquare_order_ne_zero hp (fun hz => hn (by rw [hz,map_zero]))).resolve_left
    (fun hz => hn (primeSquare_cast_eq_zero_of_small_order (by rw [hz])))


private theorem unique_sum_of_injective_add_digits {n : ℕ} [NeZero n]
    {ι : Type*} [Fintype ι] (B : Finset (ZMod n))
    (t : ι ↪ ZMod n)
    (hcard : B.card * Fintype.card ι = n)
    (hi : Function.Injective (fun s : ↥B × ι => s.1.val + t s.2)) :
    ∀ x : ZMod n, ∃! v : ZMod n × ZMod n,
      v.1 ∈ B ∧ v.2 ∈ Finset.univ.map t ∧ v.1+v.2=x := by
  classical
  let f : ↥B × ι → ZMod n := fun s => s.1.val+t s.2
  have hcard' : Fintype.card (↥B × ι) = Fintype.card (ZMod n) := by simpa using hcard
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard'⟩).2
  intro x
  obtain ⟨⟨b,s⟩,hb⟩ := hs x
  refine ⟨(b.val,t s),⟨b.property,Finset.mem_map.mpr ⟨s,Finset.mem_univ _,rfl⟩,hb⟩,?_⟩
  rintro ⟨b',t'⟩ ⟨hb',ht',he⟩
  obtain ⟨s',_,rfl⟩ := Finset.mem_map.mp ht'
  have hh : (⟨b',hb'⟩,s') = (b,s) := hi (he.trans hb.symm)
  exact Prod.ext (congrArg (fun u : ↥B × ι => u.1.val) hh)
    (congrArg (fun u : ↥B × ι => t u.2) hh)

private theorem complement_digits_first_mark {n p q : ℕ} [NeZero n] [NeZero p]
    (hp : Nat.Prime p) (hd : p ∣ n) (t : Fin p × Fin q ↪ ZMod n)
    (ht : ∀ s : Fin p × Fin q, ZMod.castHom hd (ZMod p) (t s) = (s.1.val : ZMod p)) :
    cyclotomic p ℤ ∣ maskPolynomial (Finset.univ.map t) := by
  classical
  apply cyclotomic_mode_of_uniform_residueCount_qr hp.one_lt hd (Finset.univ.map t) q
  intro x
  let i : Fin p := ⟨x.val,x.val_lt⟩
  change ((Finset.univ.map t).filter (fun a => ZMod.castHom hd (ZMod p) a = x)).card = q
  rw [Finset.filter_map, Finset.card_map]
  change (Finset.univ.filter fun s : Fin p × Fin q =>
    ZMod.castHom hd (ZMod p) (t s) = x).card = _
  simp only [ht]
  have hf : (Finset.univ.filter fun s : Fin p × Fin q => (s.1.val : ZMod p) = x) =
      {i} ×ˢ Finset.univ := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      Finset.mem_singleton,and_true]
    constructor
    · intro hh
      exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt s.1.isLt] using congrArg ZMod.val hh)
    · intro hh
      rw [hh]
      exact ZMod.natCast_zmod_val x
  rw [hf]
  simp

private theorem complement_digits_second_mark {n p q : ℕ} [NeZero n] [NeZero q]
    (hq : Nat.Prime q) (hd : q ∣ n) (t : Fin p × Fin q ↪ ZMod n)
    (ht : ∀ s : Fin p × Fin q, ZMod.castHom hd (ZMod q) (t s) = (s.2.val : ZMod q)) :
    cyclotomic q ℤ ∣ maskPolynomial (Finset.univ.map t) := by
  classical
  apply cyclotomic_mode_of_uniform_residueCount_qr hq.one_lt hd (Finset.univ.map t) p
  intro x
  let i : Fin q := ⟨x.val,x.val_lt⟩
  change ((Finset.univ.map t).filter (fun a => ZMod.castHom hd (ZMod q) a = x)).card = p
  rw [Finset.filter_map, Finset.card_map]
  change (Finset.univ.filter fun s : Fin p × Fin q =>
    ZMod.castHom hd (ZMod q) (t s) = x).card = _
  simp only [ht]
  have hf : (Finset.univ.filter fun s : Fin p × Fin q => (s.2.val : ZMod q) = x) =
      Finset.univ ×ˢ {i} := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · intro hh
      exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt s.2.isLt] using congrArg ZMod.val hh)
    · intro hh
      rw [hh]
      exact ZMod.natCast_zmod_val x
  rw [hf]
  simp

private theorem complement_digits_add_injective {P Q R n : ℕ}
    [NeZero n] [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hm : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R)
    (t : Fin P × Fin Q → ZMod n) (hi : Function.Injective t)
    (ht : ∀ s : Fin P × Fin Q, e (t s) = (((s.1.val : ZMod (P*P)),(s.2.val : ZMod (Q*Q))),0)) :
    Function.Injective (fun s : ↥B × (Fin P × Fin Q) => s.1.val+t s.2) := by
  rintro ⟨b,s⟩ ⟨b',s'⟩ hab
  change b.val+t s = b'.val+t s' at hab
  have hdiff : b.val-b'.val = t s'-t s := by
    calc
      _ = (b.val+t s)-(b'.val+t s) := by abel
      _ = _ := by rw [hab]; abel
  by_cases he : s = s'
  · subst s'
    exact Prod.ext (Subtype.ext (add_right_cancel hab)) rfl
  · have hne : b.val ≠ b'.val := by
      intro hh
      exact he (hi (add_left_cancel (by simpa only [hh] using hab)))
    have hspec := isSpectrum_difference_forces_cyclotomic A B h b.val b.property
      b'.val b'.property hne
    rw [hdiff, ← AddEquiv.addOrderOf_eq e.toAddEquiv (t s'-t s)] at hspec
    change cyclotomic (addOrderOf (e (t s'-t s))) ℤ ∣ maskPolynomial A at hspec
    rw [map_sub,ht,ht,Prod.addOrderOf,Prod.addOrderOf] at hspec
    change cyclotomic (Nat.lcm
      (Nat.lcm (addOrderOf ((s'.1.val:ZMod (P*P))-s.1.val))
        (addOrderOf ((s'.2.val:ZMod (Q*Q))-s.2.val)))
      (addOrderOf ((0:ZMod R)-0))) ℤ ∣ maskPolynomial A at hspec
    rw [sub_self,addOrderOf_zero,Nat.lcm_one_right] at hspec
    by_cases ep : s'.1 = s.1
    · have eq : s'.2 ≠ s.2 := fun hh => he (Prod.ext ep hh).symm
      rw [ep,sub_self,addOrderOf_zero,Nat.lcm_one_left,
        digit_difference_square_order hQ eq] at hspec
      exact (hQ2 hspec).elim
    · by_cases eq : s'.2 = s.2
      · rw [eq,sub_self,addOrderOf_zero,Nat.lcm_one_right,
          digit_difference_square_order hP ep] at hspec
        exact (hP2 hspec).elim
      · rw [digit_difference_square_order hP ep,digit_difference_square_order hQ eq,
          (Nat.coprime_pow_primes 2 2 hP hQ hPQ).lcm_eq_mul] at hspec
        exact (hm hspec).elim

/-- Exact substitute for the manuscript's equality calculation: the
low-digit CRT rectangle is an actual complement, and it has both pure
low marks. No assumption on the primitive mode of its paired spectrum. -/
theorem balanced_low_digit_rectangle_complement {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hm : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    ∃ T : Finset (ZMod (P^2*Q^2*R)), T.card = P*Q ∧
      (cyclotomic P ℤ ∣ maskPolynomial T) ∧ (cyclotomic Q ℤ ∣ maskPolynomial T) ∧
      (∀ x : ZMod (P^2*Q^2*R), ∃! s : ZMod (P^2*Q^2*R) × ZMod (P^2*Q^2*R),
        s.1 ∈ B ∧ s.2 ∈ T ∧ s.1+s.2=x) := by
  classical
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := bothTopPureCrt hP hQ hR hPQ hPR hQR
  let t (s : Fin P × Fin Q) : ZMod n := e.symm (((s.1.val : ZMod (P*P)),(s.2.val : ZMod (Q*Q))),0)
  have ht (s : Fin P × Fin Q) : e (t s) = (((s.1.val : ZMod (P*P)),(s.2.val : ZMod (Q*Q))),0) := e.apply_symm_apply _
  let pd : P ∣ n := (dvd_pow_self P (by decide)).trans
    ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ R))
  let qd : Q ∣ n := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_left (Q^2) (P^2)).trans (Nat.dvd_mul_right _ R))
  let p := ZMod.castHom pd (ZMod P)
  let q := ZMod.castHom qd (ZMod Q)
  have hp (a : ZMod n) : ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (e a).1.1 = p a := by
    rw [← ZMod.natCast_zmod_val a,map_natCast]
    change ZMod.castHom _ (ZMod P) (a.val : ZMod (P*P)) = _
    rw [map_natCast,map_natCast]
  have hq (a : ZMod n) : ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (e a).1.2 = q a := by
    rw [← ZMod.natCast_zmod_val a,map_natCast]
    change ZMod.castHom _ (ZMod Q) (a.val : ZMod (Q*Q)) = _
    rw [map_natCast,map_natCast]
  have htp (s : Fin P × Fin Q) : p (t s) = (s.1.val : ZMod P) := by
    rw [← hp,ht,map_natCast]
  have htq (s : Fin P × Fin Q) : q (t s) = (s.2.val : ZMod Q) := by
    rw [← hq,ht,map_natCast]
  have hi : Function.Injective t := by
    intro s u hu
    apply Prod.ext <;> apply Fin.ext
    · simpa only [htp,ZMod.val_natCast_of_lt s.1.isLt,ZMod.val_natCast_of_lt u.1.isLt]
        using congrArg (fun x => (p x).val) hu
    · simpa only [htq,ZMod.val_natCast_of_lt s.2.isLt,ZMod.val_natCast_of_lt u.2.isLt]
        using congrArg (fun x => (q x).val) hu
  let emb : Fin P × Fin Q ↪ ZMod n := ⟨t,hi⟩
  let T : Finset (ZMod n) := Finset.univ.map emb

  have hTcard : T.card = P*Q := by simp [T]
  refine ⟨T,hTcard,complement_digits_first_mark hP pd emb htp,
    complement_digits_second_mark hQ qd emb htq,?_⟩
  apply unique_sum_of_injective_add_digits B emb
  · simp only [h.1.trans hs,Fintype.card_prod,Fintype.card_fin]
    ring
  · exact complement_digits_add_injective hP hQ hPQ A B h hP2 hQ2 hm e t hi ht

/-- Balanced ordered signature with all three pure lows and the primitive
mode of A forces both pure square modes on B and both corresponding pure
low modes to be absent. This uses an exact rectangle complement rather
than the manuscript's numerical Delsarte bound. -/
theorem balanced_pure_lows_and_top_force_partner_squares {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hRA : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    (cyclotomic (P^2) ℤ ∣ maskPolynomial B) ∧
    (cyclotomic (Q^2) ℤ ∣ maskPolynomial B) ∧
    (¬cyclotomic P ℤ ∣ maskPolynomial B) ∧
    (¬cyclotomic Q ℤ ∣ maskPolynomial B) := by
  have hPval : ¬P^2 ∣ P*Q*R :=
    both_top_prime_square_not_dvd_balanced_left hP hQ hR hPQ.ne (hPQ.trans hQR).ne
  have hQval : ¬Q^2 ∣ P*Q*R := by
    rw [mul_comm P Q]
    exact both_top_prime_square_not_dvd_balanced_left hQ hP hR hPQ.ne.symm hQR.ne
  have hm := balanced_pure_low_and_top_forbid_own_square_square
    hP hQ hR hPQ hQR A B h hs hPA hQA hRA hTopA
  obtain ⟨T,hT,hPT,hQT,htile⟩ := balanced_low_digit_rectangle_complement
    hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne A B h hs
    (both_top_square_absent_of_low hP A (hs.symm ▸ hPval) hPA)
    (both_top_square_absent_of_low hQ A (hs.symm ▸ hQval) hQA) hm
  have hvPT : ¬P^2 ∣ T.card := by
    intro hd
    rw [hT] at hd
    exact hPval (dvd_mul_of_dvd_left hd R)
  have hvQT : ¬Q^2 ∣ T.card := by
    intro hd
    rw [hT] at hd
    exact hQval (dvd_mul_of_dvd_left hd R)
  have hP2B := (tile_or_complement_has_divisor_mode B T htile
    ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ R))
    (show 1 < P^2 by nlinarith [hP.two_le])).resolve_right
    (both_top_square_absent_of_low hP T hvPT hPT)
  have hQ2B := (tile_or_complement_has_divisor_mode B T htile
    ((Nat.dvd_mul_left (Q^2) (P^2)).trans (Nat.dvd_mul_right _ R))
    (show 1 < Q^2 by nlinarith [hQ.two_le])).resolve_right
    (both_top_square_absent_of_low hQ T hvQT hQT)
  exact ⟨hP2B,hQ2B,
    fun hp => both_top_square_absent_of_low hP B ((h.1.trans hs).symm ▸ hPval) hp hP2B,
    fun hq => both_top_square_absent_of_low hQ B ((h.1.trans hs).symm ▸ hQval) hq hQ2B⟩

/-- At balanced size and with the singleton prime largest, a member having
all three pure low marks and the primitive mark is globally R-periodic.
In particular this closes the both-primitive-zero orientation. -/
theorem balanced_R_period_of_pure_lows_and_top {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hRA : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    ∀ a ∈ A, ∀ s : ZMod (P^2*Q^2*R), R • s = 0 → a+s ∈ A := by
  obtain ⟨_,_,hPB,hQB⟩ := balanced_pure_lows_and_top_force_partner_squares
    hP hQ hR hPQ hQR A B h hs hPA hQA hRA hTopA
  let n := P^2*Q^2*R
  let pd : P ∣ n := (dvd_pow_self P (by decide)).trans
    ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ R))
  let t : ZMod n := (n/P : ℕ)
  have ht : addOrderOf t = P := addOrderOf_cast_cofactor pd
  have ht0 : P • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have hQ3 : 3 ≤ Q := by have he := hP.two_le; omega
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

/-- The global R period gives bilateral tiling once the two named
lower-group ingredients are supplied. The proof uses no assumption
on the primitive mark of B. -/
theorem tiles_both_balanced_pure_lows_and_top {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hRA : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (lower : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  exact tiles_both_of_torsion_closure_of_eq hR.pos rfl A B hA h
    (balanced_R_period_of_pure_lows_and_top hP hQ hR hPQ hQR A B h hs hPA hQA hRA hTopA)
    lower.spectralTile lower.commonComplement

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_low_digit_rectangle_complement
#print axioms FugledeP2Q2R.balanced_pure_lows_and_top_force_partner_squares
#print axioms FugledeP2Q2R.balanced_R_period_of_pure_lows_and_top
#print axioms FugledeP2Q2R.tiles_both_balanced_pure_lows_and_top
