module

public import OddBalancedCrossedLargeClosure
public import EvenSquaredOddBalancedComplete
import all EvenSquaredOddBalancedClosure
import all EvenSquaredOddBalancedRouter

/-! Crossed balanced signatures with one even squared coordinate. -/

public section
open Polynomial Fuglede.Zp2q2r
open scoped BigOperators ZMod
namespace FugledeP2Q2R

private theorem genuine_crossed_torsion_period_card_dvd {n k d : ℕ} [NeZero n] (he : n = k * d)
    (E : Finset (ZMod n)) (h : ∀ x ∈ E, ∀ s : ZMod n, d • s = 0 → x+s ∈ E) :
    d ∣ E.card := by
  subst n
  let : NeZero k := ⟨fun hk => (NeZero.ne (k * d)) (by simp [hk])⟩
  let : NeZero d := ⟨fun hd => (NeZero.ne (k * d)) (by simp [hd])⟩
  have hh := congrArg Finset.card (eq_fiberPreimage_of_torsion_closure E h)
  rw [card_fiberPreimage] at hh
  rw [hh]
  exact Nat.dvd_mul_left _ _

private theorem genuine_crossed_odd_nontrivial_cofactor_phase {n k d : ℕ} [NeZero n] (he : n = k * d)
    (hd : d ∣ n) (x : ZMod n) (hx : ZMod.castHom hd (ZMod d) x ≠ 0) :
    character n x (k : ZMod n) ≠ 1 := by
  intro hh
  apply hx
  have hk : k ≠ 0 := fun h => (NeZero.ne n) (by simp [he, h])
  rw [character_eq_stdAddChar, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at hh
  have hmul := ZMod.injective_stdAddChar hh
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hmul
  have hdvd' : k * d ∣ k * x.val := by simpa only [← he, mul_comm k x.val] using hmul
  have hdvd := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hk) hdvd'
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hdvd

private theorem genuine_crossed_cofactor_torsion {n k d : ℕ} (he : n = k*d) : d • (k : ZMod n) = 0 := by
  rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm d k, ← he, ZMod.natCast_self]

private theorem torsion_cast_zero {n q p : ℕ} (f : ZMod n →+* ZMod q)
    (hc : p.Coprime q) (x : ZMod n) (hx : p • x = 0) : f x = 0 := by
  have hzero := congrArg f hx
  simp only [nsmul_eq_mul, map_mul, map_natCast, map_zero] at hzero
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime p q).mpr hc
  rw [← hu] at hzero
  have he := congrArg (fun a : ZMod q => (↑(u⁻¹) : ZMod q) * a) hzero
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using he

private theorem singleton_period_forces_prime_mode {n k r : ℕ} [NeZero n]
    (he : n = k*r) (hr : Nat.Prime r) (hc : k.Coprime r)
    (E : Finset (ZMod n)) (hE : ∀ x ∈ E, ∀ t : ZMod n, r • t = 0 → x+t ∈ E) :
    cyclotomic r ℤ ∣ maskPolynomial E := by
  classical
  let t : ZMod n := k
  have htr : r • t = 0 := genuine_crossed_cofactor_torsion he
  have ht : ∀ x, indicator E (x+t) = indicator E x := by
    intro x
    have hh : x+t ∈ E ↔ x ∈ E := by
      refine ⟨fun hx => ?_, fun hx => hE x hx t htr⟩
      have hz : r • (-t) = 0 := by
        simp only [nsmul_eq_mul,mul_neg] at htr ⊢
        rw [htr,neg_zero]
      simpa only [add_neg_cancel_right] using hE _ hx (-t) hz
    simp only [indicator_apply,hh]
  have hrd : r ∣ n := ⟨k, he.trans (mul_comm _ _)⟩
  have hnon : ZMod.castHom hrd (ZMod r) t ≠ 0 := by
    change ZMod.castHom hrd (ZMod r) (k : ZMod n) ≠ 0
    rw [map_natCast]
    intro hh
    exact (hr.coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have hchar : character n t t ≠ 1 := genuine_crossed_odd_nontrivial_cofactor_phase he hrd t hnon
  have hz : 𝓕 (indicator E) t = 0 := by
    by_contra hh
    exact hchar ((periodic_iff_fourier_support (indicator E) t).mp ht t hh)
  rw [dft_indicator] at hz
  have hot : addOrderOf (-t) = r := by
    rw [addOrderOf_neg]
    have hd : n / r = k := by rw [he,Nat.mul_div_cancel _ hr.pos]
    simpa only [hd,t] using addOrderOf_cast_cofactor hrd
  simpa only [hot] using (spectral_sum_zero_iff_cyclotomic_order E (-t)).mp hz

private theorem odd_crossed_nonzero_mode_of_reordered_class
    {n m p q r : ℕ} [NeZero n] [NeZero m] [NeZero p] [NeZero q]
    (he : n = m*q) (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hlt : r < max p q) (hpm : p ∣ m)
    (B : Finset (ZMod n)) (hpn : p ∣ n) (v : ZMod p) (b : ZMod m) (hbo : addOrderOf b = p^2*q)
    (hcard : (B.filter (fun x => ZMod.castHom hpn (ZMod p) x = v)).card = q*r)
    (hperiod : ∀ x ∈ B.filter (fun x => ZMod.castHom hpn (ZMod p) x = v),
      ∀ t : ZMod n, q • t = 0 → x+t ∈ B.filter (fun x => ZMod.castHom hpn (ZMod p) x = v)) :
    ¬ cyclotomic (p^2*q) ℤ ∣ maskPolynomial B := by
  subst n
  exact odd_crossed_nonzero_mode_of_periodic_class hp hq hr hpq hpr hqr hlt hpm B v b hbo hcard hperiod

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_actual_QR_slice_rank {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A)
    (hRpart : (oddCrossedRPart R B).Nonempty)
    (hQpart : (B \ oddCrossedRPart R B).Nonempty) (v : ZMod Q) (z : ZMod R) :
    let n := P ^ 2 * Q ^ 2 * R
    let hQd : Q ∣ n := dvd_trans
      (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _))
      (Nat.dvd_mul_right _ _)
    let hRd : R ∣ n := Nat.dvd_mul_left _ _
    let C := A.filter fun x => ZMod.castHom hQd (ZMod Q) x = v ∧ ZMod.castHom hRd (ZMod R) x = z
    cyclotomic Q ℤ ∣ maskPolynomial A ∧ P ∣ C.card := by
  classical
  dsimp only
  let n := P ^ 2 * Q ^ 2 * R
  let tq := P ^ 2 * Q * R
  let tr := P ^ 2 * Q ^ 2
  have eqQ : n = tq * Q := by dsimp [n,tq]; ring
  have eqR : n = tr * R := rfl
  have hQd : Q ∣ n := ⟨tq, eqQ.trans (mul_comm _ _)⟩
  have hRd : R ∣ n := ⟨tr, eqR.trans (mul_comm _ _)⟩
  let f := ZMod.castHom hQd (ZMod Q)
  let g := ZMod.castHom hRd (ZMod R)
  let C := A.filter fun x => f x = v ∧ g x = z
  let E := oddCrossedRPart R B
  let D := B \ E
  change cyclotomic Q ℤ ∣ maskPolynomial A ∧ P ∣ C.card
  have hpD := hBper
  have hpE := oddCrossedRPart_periodic R B
  have htD := fun x hx => hpD x hx (tq : ZMod n) (genuine_crossed_cofactor_torsion eqQ)
  have htE := fun x hx => hpE x hx (tr : ZMod n) (genuine_crossed_cofactor_torsion eqR)
  have hQC := genuine_crossed_torsion_period_card_dvd eqQ D hpD
  have hRC := genuine_crossed_torsion_period_card_dvd eqR E hpE
  have hEB : E ⊆ B := oddCrossedRPart_subset R B
  have hDB : D ⊆ B := Finset.sdiff_subset
  have hcompl : B \ D = E := Finset.sdiff_sdiff_eq_self hEB
  have htotal := Finset.card_sdiff_add_card_eq_card hEB
  change D.card + E.card = B.card at htotal
  rw [hs.1,hsize] at htotal
  have hC' : R ∣ D.card := by
    have hsum : R ∣ D.card + E.card := htotal ▸ Nat.dvd_mul_left _ _
    exact (Nat.dvd_add_iff_left hRC).mpr hsum
  obtain ⟨j,hj⟩ := ((Nat.coprime_primes hQ hR).2 hQR).mul_dvd_of_dvd_of_dvd hQC hC'
  have hjpos : 0 < j := by
    have hd := Finset.card_pos.mpr hQpart
    change 0 < D.card at hd
    rw [hj] at hd
    exact Nat.pos_of_mul_pos_left hd
  have hjlt : j < P := by
    apply Nat.lt_of_mul_lt_mul_left (a := Q*R)
    rw [← hj, show (Q*R)*P = P*Q*R by ac_rfl, ← htotal]
    exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hRpart)
  have hA : A.Nonempty := Finset.card_pos.mp (by
    rw [hsize]; exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hrank := spectral_part_card_mul_slice_card_dvd A B C D hs hA
    (Finset.filter_subset _ _) hDB (by
    intro x hx y hy hy'
    obtain ⟨_,hxq,hxr⟩ := Finset.mem_filter.mp hx
    by_cases hyq : f y = v
    · have hyr : g y ≠ z := fun hz => hy' (Finset.mem_filter.mpr ⟨hy,hyq,hz⟩)
      have hne : g (y-x) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr (by rwa [hxr])
      refine ⟨(tr : ZMod n), genuine_crossed_odd_nontrivial_cofactor_phase eqR hRd _ hne, Or.inr ?_⟩
      simpa only [hcompl] using htE
    · have hne : f (y-x) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr (by rwa [hxq])
      exact ⟨(tq : ZMod n), genuine_crossed_odd_nontrivial_cofactor_phase eqQ hQd _ hne, Or.inl htD⟩)
  have hCdiv : P ∣ C.card := by
    rw [hsize,hj,show P*Q*R = (Q*R)*P by ac_rfl, mul_assoc (Q*R) j] at hrank
    have hd := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hQ.pos hR.pos) hrank
    exact (hP.dvd_mul.mp hd).resolve_left (fun hjd => (not_le_of_gt hjlt) (Nat.le_of_dvd hjpos hjd))
  refine ⟨?_, hCdiv⟩
  obtain ⟨b,hb⟩ := hQpart
  have hb' := htD b hb
  have hot : addOrderOf (tq : ZMod n) = Q := by
    have he : n / Q = tq := by rw [eqQ, Nat.mul_div_cancel _ hQ.pos]
    simpa only [he] using addOrderOf_cast_cofactor hQd
  have hne : b + (tq : ZMod n) ≠ b := by
    intro h
    have he : (tq : ZMod n) = 0 := add_left_cancel (h.trans (add_zero b).symm)
    rw [he,addOrderOf_zero] at hot
    exact hQ.ne_one hot.symm
  simpa only [add_sub_cancel_left,hot] using
    isSpectrum_difference_forces_cyclotomic A B hs _ (hDB hb') _ (hDB hb) hne

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_lowQ_class_dichotomy {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hRpart : (oddCrossedRPart R B).Nonempty)
    (hQpart : (B \ oddCrossedRPart R B).Nonempty) (v : ZMod Q) :
    let n := P ^ 2 * Q ^ 2 * R
    let hQd : Q ∣ n := dvd_trans
      (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _))
      (Nat.dvd_mul_right _ _)
    let hRd : R ∣ n := Nat.dvd_mul_left _ _
    let E := (oddCrossedRPart R A).filter fun x => ZMod.castHom hQd (ZMod Q) x = v
    let D := (A \ oddCrossedRPart R A).filter fun x => ZMod.castHom hQd (ZMod Q) x = v
    (E.card = P*R ∧ D = ∅ ∧ ∀ z, residueCount hRd E z = P) ∨
      (E = ∅ ∧ D.card = P*R) := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  let kp := P * Q ^ 2 * R
  let kr := P ^ 2 * Q ^ 2
  have ep : n = kp*P := by dsimp [n,kp]; ring
  have er : n = kr*R := rfl
  have hQd : Q ∣ n := dvd_trans
    (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  have hRd : R ∣ n := Nat.dvd_mul_left _ _
  let f := ZMod.castHom hQd (ZMod Q)
  let g := ZMod.castHom hRd (ZMod R)
  let E := (oddCrossedRPart R A).filter fun x => f x = v
  let D := (A \ oddCrossedRPart R A).filter fun x => f x = v
  change (E.card = P*R ∧ D = ∅ ∧ ∀ z, residueCount hRd E z = P) ∨
      (E = ∅ ∧ D.card = P*R)
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  have hcPQ := (Nat.coprime_primes hP hQ).2 hPQ
  have hcPR := (Nat.coprime_primes hP hR).2 hPR
  have hcRQ := (Nat.coprime_primes hR hQ).2 hQR.symm
  have hkr : kr.Coprime R := (hcPR.pow_left 2).mul_left (hcRQ.symm.pow_left 2)
  have hep : ∀ x ∈ E, ∀ s : ZMod n, R • s = 0 → x+s ∈ E := by
    intro x hx s hs
    obtain ⟨hx,hv⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨oddCrossedRPart_periodic R A x hx s hs, ?_⟩
    rw [map_add, torsion_cast_zero f hcRQ s hs, add_zero, hv]
  have hprimeR := singleton_period_forces_prime_mode er hR hkr E hep
  let z : ZMod R := 0
  let E0 := E.filter fun x => g x = z
  let D0 := D.filter fun x => g x = z
  let C0 := A.filter fun x => f x = v ∧ g x = z
  have hpD : ∀ x ∈ D0, ∀ s : ZMod n, P • s = 0 → x+s ∈ D0 := by
    intro x hx s ht
    obtain ⟨hx,hz⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,hv⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hAper x hx s ht
    · rw [map_add,torsion_cast_zero f hcPQ s ht,add_zero,hv]
    · rw [map_add,torsion_cast_zero g hcPR s ht,add_zero,hz]
  have hPD := genuine_crossed_torsion_period_card_dvd ep D0 hpD
  obtain ⟨hF,hPC⟩ := genuine_crossed_actual_QR_slice_rank hP hQ hR hQR A B hs hsize hBper
    hTopB hPA hRpart hQpart v z
  change P ∣ C0.card at hPC
  have hsplit (T : Finset (ZMod n)) (U : Finset (ZMod n)) (hU : U ⊆ T)
      (p : ZMod n → Prop) [DecidablePred p] :
      (T.filter p).card = (U.filter p).card + ((T \ U).filter p).card := by
    have he : (T \ U).filter p = T.filter p \ U.filter p := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      tauto
    rw [he,add_comm,Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hU)]
  have hsum0 : C0.card = E0.card + D0.card := by
    simpa only [C0,E0,D0,E,D,Finset.filter_filter] using
      hsplit A (oddCrossedRPart R A) (oddCrossedRPart_subset R A) (fun x => f x = v ∧ g x = z)
  rw [hsum0] at hPC
  obtain ⟨j,hj⟩ := (Nat.dvd_add_iff_left hPD).mpr hPC
  have hsum : P*R = E.card + D.card := by
    have he := card_eq_prime_mul_residueCount hQ A hQd hF v
    rw [hsize, show P*Q*R = Q*(P*R) by ac_rfl] at he
    have he' := Nat.eq_of_mul_eq_mul_left hQ.pos he
    exact he'.trans (hsplit A (oddCrossedRPart R A) (oddCrossedRPart_subset R A) (fun x => f x = v))
  have hE := card_eq_prime_mul_residueCount hR E hRd hprimeR z
  change E.card = R * E0.card at hE
  have hEbound : E0.card ≤ P := by
    apply Nat.le_of_mul_le_mul_left _ hR.pos
    rw [← hE, mul_comm R P, hsum]
    exact Nat.le_add_right _ _
  have hjle : j ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hP.pos
    rw [← hj, mul_one]
    exact hEbound
  interval_cases j
  · right
    have hzE : E.card = 0 := by rw [hE,hj,mul_zero,mul_zero]
    refine ⟨Finset.card_eq_zero.mp hzE, ?_⟩
    simpa only [hzE,zero_add] using hsum.symm
  · left
    have hE' : E.card = P*R := by rw [hE,hj,mul_one,mul_comm]
    have hzD : D.card = 0 := by omega
    refine ⟨hE',Finset.card_eq_zero.mp hzD,?_⟩
    intro z'
    have he := card_eq_prime_mul_residueCount hR E hRd hprimeR z'
    rw [hE', mul_comm P R] at he
    exact (Nat.eq_of_mul_eq_mul_left hR.pos he).symm

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_actual_periodic_part_layer_count {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRpartA : (oddCrossedRPart R A).Nonempty)
    (hRpartB : (oddCrossedRPart R B).Nonempty)
    (hQpartB : (B \ oddCrossedRPart R B).Nonempty) :
    ∃ c : ℕ, c < Q ∧ ∀ z : ZMod R,
      residueCount (Nat.dvd_mul_left R (P^2*Q^2)) (A \ oddCrossedRPart R A) z = P*c := by
  classical
  let n := P^2*Q^2*R
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let hQd : Q ∣ n := dvd_trans
    (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  let hRd : R ∣ n := Nat.dvd_mul_left _ _
  let f := ZMod.castHom hQd (ZMod Q)
  let g := ZMod.castHom hRd (ZMod R)
  let E := oddCrossedRPart R A
  let D := A \ E
  let E' (v : ZMod Q) := E.filter fun x => f x = v
  let D' (v : ZMod Q) := D.filter fun x => f x = v
  let U : Finset (ZMod Q) := Finset.univ.filter (fun v => (E' v).Nonempty)
  have hU (v : ZMod Q) (z : ZMod R) :
      ((E' v).filter fun x => g x = z).card = if v ∈ U then P else 0 := by
    have hc := genuine_crossed_lowQ_class_dichotomy hP hQ hR hPQ hPR hQR
      A B h hs hAper hBper hTopA hTopB hPA hQB hRpartB hQpartB v
    change (E' v).card = P*R ∧ D' v = ∅ ∧ (∀ z, residueCount hRd (E' v) z = P) ∨
      E' v = ∅ ∧ (D' v).card = P*R at hc
    rcases hc with ⟨hE,_,hC⟩ | ⟨hE,_⟩
    · have hv : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mp (hE.symm ▸ Nat.mul_pos hP.pos hR.pos)⟩
      rw [ite_eq_left hv]
      exact hC z
    · have hv : v ∉ U := fun he =>
        (Finset.not_nonempty_empty) (hE ▸ (Finset.mem_filter.mp he).2)
      rw [ite_eq_right hv,hE,Finset.filter_empty,Finset.card_empty]
  have hUpos : 0 < U.card := by
    obtain ⟨a,ha⟩ := hRpartA
    exact Finset.card_pos.mpr ⟨f a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩⟩⟩
  have hUbound : U.card ≤ Q := (Finset.card_le_univ U).trans (ZMod.card _).le
  refine ⟨Q-U.card, Nat.sub_lt hQ.pos hUpos,?_⟩
  intro z
  let Cz := A.filter fun x => g x = z
  let Ez := E.filter fun x => g x = z
  let Dz := D.filter fun x => g x = z
  have hEsub : E ⊆ A := oddCrossedRPart_subset R A
  have hsplit : Dz = Cz \ Ez := by
    ext x
    simp only [Dz,Cz,Ez,D,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have hmass : Dz.card + Ez.card = Cz.card := by
    rw [hsplit, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hEsub)]
  have hc : Cz.card = P*Q := by
    have hh : A.card = R * Cz.card := card_eq_prime_mul_residueCount hR A hRd hAR z
    rw [hs, show P*Q*R = R*(P*Q) by ring] at hh
    exact (Nat.eq_of_mul_eq_mul_left hR.pos hh).symm
  have he : Ez.card = P * U.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)]
    have hterm (v : ZMod Q) : (Ez.filter fun x => f x = v) = (E' v).filter (fun x => g x = z) := by
      change (E.filter (fun x => g x = z)).filter _ = (E.filter (fun x => f x = v)).filter _
      rw [Finset.filter_filter,Finset.filter_filter]
      congr 1
      funext x
      exact propext and_comm
    simp only [hterm,hU]
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [hc,he] at hmass
  change Dz.card = P*(Q-U.card)
  rw [Nat.mul_sub_left_distrib]
  omega

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_Q2PR_nonzero_of_base_zero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRpartA : (oddCrossedRPart R A).Nonempty)
    (hPpartA : (A \ oddCrossedRPart R A).Nonempty)
    (hRpartB : (oddCrossedRPart R B).Nonempty)
    (hQpartB : (B \ oddCrossedRPart R B).Nonempty)
    (hmode : cyclotomic (Q^2*P) ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (Q^2*P*R) ℤ ∣ maskPolynomial A := by
  classical
  let n := P^2*Q^2*R
  let m := P*Q^2*R
  have hn : n = m*P := by dsimp [n,m]; ring
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero m := ⟨mul_ne_zero (mul_ne_zero hP.ne_zero (pow_ne_zero _ hQ.ne_zero)) hR.ne_zero⟩
  have hQd : Q ∣ n := dvd_trans
    (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  have hRd : R ∣ n := Nat.dvd_mul_left _ _
  let f := ZMod.castHom hQd (ZMod Q)
  let g := ZMod.castHom hRd (ZMod R)
  let E := oddCrossedRPart R A
  let D := A \ E
  obtain ⟨a,ha⟩ := hPpartA
  let v := f a
  let C := A.filter fun x => f x = v
  let C' := D.filter fun x => f x = v
  have hca : a ∈ C' := Finset.mem_filter.mpr ⟨ha,rfl⟩
  have hclass := genuine_crossed_lowQ_class_dichotomy hP hQ hR hPQ hPR hQR
    A B h hs hAper hBper hTopA hTopB hPA hQB hRpartB hQpartB v
  obtain ⟨hE, hD⟩ : (E.filter (fun x => f x = v)) = ∅ ∧ C'.card = P*R :=
    hclass.resolve_left (fun he => by
      have hz : C' = ∅ := he.2.1
      rw [hz] at hca
      exact (Finset.notMem_empty _) hca)
  have hCD : C = C' := by
    ext x
    simp only [C,C',D,Finset.mem_filter,Finset.mem_sdiff]
    refine ⟨fun ⟨hx,hv⟩ => ⟨⟨hx,fun he => ?_⟩,hv⟩,fun ⟨⟨hx,_⟩,hv⟩ => ⟨hx,hv⟩⟩
    exact (Finset.notMem_empty x) (hE ▸ Finset.mem_filter.mpr ⟨he,hv⟩)
  obtain ⟨c,hc,hcz⟩ := genuine_crossed_actual_periodic_part_layer_count hP hQ hR 
    hPQ hPR hQR A B h hs hAper hBper hTopA hTopB hPA hQB hAR hRpartA hRpartB hQpartB
  have hdpart := hAper
  have hmid : Q^2*P ∣ m := ⟨R, by dsimp [m]; ring⟩
  have hQm : Q ∣ m := (dvd_pow_self Q (by decide)).trans ((dvd_mul_right (Q^2) P).trans hmid)
  let b : ZMod m := (m / (Q^2*P) : ℕ)
  have hb : addOrderOf b = Q^2*P := addOrderOf_cast_cofactor hmid
  have hcard : (A.filter fun x => f x = v).card = P*R := by
    change C.card = P*R
    rw [hCD]
    exact hD
  have hxpart {x : ZMod n} (hx : x ∈ A) (hv : f x = v) : x ∈ D := by
    have h'x : x ∈ C := Finset.mem_filter.mpr ⟨hx,hv⟩
    rw [hCD] at h'x
    exact (Finset.mem_filter.mp h'x).1
  refine odd_crossed_base_and_lift_impossible_in_narrow_class hn hQ hP hR hPQ.symm hQR hPR
    hQm hQd hRd A v b hb hcard ?_ ?_ hmode
  · intro z x hx t ht
    obtain ⟨hxA,hxv,hxz⟩ := Finset.mem_filter.mp hx
    have hxD : x ∈ D := hxpart hxA hxv
    have hxDt := hdpart x hxD t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxDt).1, by
      rw [map_add,torsion_cast_zero f ((Nat.coprime_primes hP hQ).mpr hPQ) t ht,add_zero,hxv],
      by rw [map_add,torsion_cast_zero g ((Nat.coprime_primes hP hR).mpr hPR) t ht,add_zero,hxz]⟩
  · intro z
    have hsub : (A.filter fun x => f x = v ∧ g x = z) ⊆ D.filter (fun x => g x = z) := by
      intro x hx
      obtain ⟨hxA,hxv,hxz⟩ := Finset.mem_filter.mp hx
      have hxD : x ∈ D := hxpart hxA hxv
      exact Finset.mem_filter.mpr ⟨hxD,hxz⟩
    apply (Finset.card_le_card hsub).trans_lt
    change residueCount hRd D z < Q*P
    have hcz' : residueCount hRd D z = P*c := hcz z
    rw [hcz']
    rw [mul_comm Q P]
    exact Nat.mul_lt_mul_of_pos_left hc hP.pos

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_Q2R_nonzero_of_base_zero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRpartA : (oddCrossedRPart R A).Nonempty)
    (hPpartA : (A \ oddCrossedRPart R A).Nonempty)
    (hRpartB : (oddCrossedRPart R B).Nonempty)
    (hQpartB : (B \ oddCrossedRPart R B).Nonempty)
    (hmode : cyclotomic (Q^2*P) ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (Q^2*R) ℤ ∣ maskPolynomial A := by
  classical
  intro hlift
  let n := P^2*Q^2*R
  let m := P*Q^2*R
  have hn : n = m*P := by dsimp [n,m]; ring
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero m := ⟨mul_ne_zero (mul_ne_zero hP.ne_zero (pow_ne_zero _ hQ.ne_zero)) hR.ne_zero⟩
  have hQd : Q ∣ n := dvd_trans
    (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  have hRd : R ∣ n := Nat.dvd_mul_left _ _
  let f := ZMod.castHom hQd (ZMod Q)
  let g := ZMod.castHom hRd (ZMod R)
  let E := oddCrossedRPart R A
  let D := A \ E
  obtain ⟨a,ha⟩ := hPpartA
  let v := f a
  let C := A.filter fun x => f x = v
  let C' := D.filter fun x => f x = v
  have hca : a ∈ C' := Finset.mem_filter.mpr ⟨ha,rfl⟩
  have hclass := genuine_crossed_lowQ_class_dichotomy hP hQ hR hPQ hPR hQR
    A B h hs hAper hBper hTopA hTopB hPA hQB hRpartB hQpartB v
  obtain ⟨hE, hD⟩ : (E.filter (fun x => f x = v)) = ∅ ∧ C'.card = P*R :=
    hclass.resolve_left (fun he => by
      have hz : C' = ∅ := he.2.1
      rw [hz] at hca
      exact (Finset.notMem_empty _) hca)
  have hCD : C = C' := by
    ext x
    simp only [C,C',D,Finset.mem_filter,Finset.mem_sdiff]
    refine ⟨fun ⟨hx,hv⟩ => ⟨⟨hx,fun he => ?_⟩,hv⟩,fun ⟨⟨hx,_⟩,hv⟩ => ⟨hx,hv⟩⟩
    exact (Finset.notMem_empty x) (hE ▸ Finset.mem_filter.mpr ⟨he,hv⟩)
  obtain ⟨c,hc,hcz⟩ := genuine_crossed_actual_periodic_part_layer_count hP hQ hR 
    hPQ hPR hQR A B h hs hAper hBper hTopA hTopB hPA hQB hAR hRpartA hRpartB hQpartB
  have hdpart := hAper
  have hmid : Q^2*P ∣ m := ⟨R, by dsimp [m]; ring⟩
  have hQm : Q ∣ m := (dvd_pow_self Q (by decide)).trans ((dvd_mul_right (Q^2) P).trans hmid)
  let b : ZMod m := (m / (Q^2*P) : ℕ)
  have hb : addOrderOf b = Q^2*P := addOrderOf_cast_cofactor hmid
  have hcard : (A.filter fun x => f x = v).card = P*R := by
    change C.card = P*R
    rw [hCD]
    exact hD
  have hxpart {x : ZMod n} (hx : x ∈ A) (hv : f x = v) : x ∈ D := by
    have h'x : x ∈ C := Finset.mem_filter.mpr ⟨hx,hv⟩
    rw [hCD] at h'x
    exact (Finset.mem_filter.mp h'x).1
  let Hd (z : ZMod R) := A.filter fun x => f x = v ∧ g x = z
  have hper (z : ZMod R) : ∀ x ∈ Hd z, ∀ t : ZMod n, P • t = 0 → x+t ∈ Hd z := by
    intro x hx t ht
    obtain ⟨hxA,hxv,hxz⟩ := Finset.mem_filter.mp hx
    have hxD := hxpart hxA hxv
    have hxDt := hdpart x hxD t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxDt).1, by
      rw [map_add,torsion_cast_zero f ((Nat.coprime_primes hP hQ).mpr hPQ) t ht,add_zero,hxv],
      by rw [map_add,torsion_cast_zero g ((Nat.coprime_primes hP hR).mpr hPR) t ht,add_zero,hxz]⟩
  have hbound (z : ZMod R) : (Hd z).card < Q*P := by
    have hsub : Hd z ⊆ D.filter (fun x => g x = z) := by
      intro x hx
      obtain ⟨hxA,hxv,hxz⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxpart hxA hxv,hxz⟩
    apply (Finset.card_le_card hsub).trans_lt
    change residueCount hRd D z < Q*P
    have hcz' : residueCount hRd D z = P*c := hcz z
    rw [hcz',mul_comm Q P]
    exact Nat.mul_lt_mul_of_pos_left hc hP.pos
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let K := P^2*R
  let : NeZero K := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) hR.ne_zero⟩
  have heq : n = (Q*Q)*K := by dsimp [n,K]; ring
  have hQsq : Q*Q ∣ n := ⟨K,heq⟩
  let hh := ZMod.castHom hQsq (ZMod (Q*Q))
  have hdiv (z : ZMod R) (x : ZMod (Q*Q)) : P ∣ residueCount hQsq (Hd z) x := by
    apply dvd_card_of_torsion_closed_cyclic hn hP.pos _
    intro y hy t ht
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hper z y hy t ht,by
      rw [map_add, torsion_cast_zero hh
        (by simpa only [pow_two] using ((Nat.coprime_primes hP hQ).mpr hPQ).pow_right 2) t ht,
        add_zero,hy']⟩
  have hsame : ∀ z z' x, residueCount hQsq (Hd z) x = residueCount hQsq (Hd z') x :=
    odd_crossed_narrow_joint_high_counts_eq_of_square_lift heq hQ hR hQR hP.pos hQd hRd hQsq
      A v hlift Hd (fun _ => rfl) hdiv hbound
  obtain ⟨u,hu⟩ := odd_crossed_uniform_layer_counts_force_one_full_coordinate
    hP.pos hR.pos hQd hQsq hRd A v Hd (fun _ => rfl) hcard hdiv hsame
  have hpm : Q*Q ∣ m := ⟨P*R,by dsimp [m]; ring⟩
  have hperC : ∀ x ∈ C, ∀ t : ZMod n, P • t = 0 → x+t ∈ C := by
    intro x hx t ht
    obtain ⟨hxA,hxv⟩ := Finset.mem_filter.mp hx
    have hdt := hdpart x (hxpart hxA hxv) t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hdt).1,by
      rw [map_add,torsion_cast_zero f ((Nat.coprime_primes hP hQ).mpr hPQ) t ht,add_zero,hxv]⟩
  exact odd_crossed_full_coordinate_class_base_nonzero hn hQ hP hR hPR hpm hQd hQsq
    A v u b hb hcard hu hperC hmode

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_Q2P_nonzero {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hRl : R < max P Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hBR : (oddCrossedRPart R B).Nonempty) (hBQ : (B \ oddCrossedRPart R B).Nonempty) :
    ¬ cyclotomic (Q^2*P) ℤ ∣ maskPolynomial A := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  let m := P * Q ^ 2 * R
  have en : n = m*P := by dsimp [n,m]; ring
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero m := ⟨mul_ne_zero (mul_ne_zero hP.ne_zero (pow_ne_zero _ hQ.ne_zero)) hR.ne_zero⟩
  have hQd : Q ∣ n := dvd_trans
    (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  let f := ZMod.castHom hQd (ZMod Q)
  obtain ⟨x,hx⟩ := hAP
  let v := f x
  let E := (oddCrossedRPart R A).filter fun y => f y = v
  let D := (A \ oddCrossedRPart R A).filter fun y => f y = v
  let C := A.filter fun y => f y = v
  have hxD : x ∈ D := Finset.mem_filter.mpr ⟨hx,rfl⟩
  have hclass := genuine_crossed_lowQ_class_dichotomy hP hQ hR hPQ hPR hQR
    A B hs hsize hAper hBper hTopA hTopB hPA hQB hBR hBQ v
  obtain ⟨hE,hD⟩ : E = ∅ ∧ D.card = P*R :=
    hclass.resolve_left (fun hh => (Finset.notMem_empty x) (hh.2.1 ▸ hxD))
  have hCD : C = D := by
    ext y
    simp only [C,D,Finset.mem_filter,Finset.mem_sdiff]
    refine ⟨fun ⟨hy,hv⟩ => ⟨⟨hy,fun hh => ?_⟩,hv⟩,fun ⟨⟨hy,_⟩,hv⟩ => ⟨hy,hv⟩⟩
    have hh' : y ∈ E := Finset.mem_filter.mpr ⟨hh,hv⟩
    simp only [hE,Finset.notMem_empty] at hh'
  have hcard : C.card = P*R := by rwa [hCD]
  have hperiod : ∀ y ∈ C, ∀ t : ZMod n, P • t = 0 → y+t ∈ C := by
    rw [hCD]
    intro y hy t ht
    obtain ⟨hy,hv⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hAper y hy t ht, ?_⟩
    rw [map_add, torsion_cast_zero f ((Nat.coprime_primes hP hQ).2 hPQ) t ht,add_zero,hv]
  have hmid : Q^2*P ∣ m := ⟨R, by dsimp [m]; ring⟩
  have hQm : Q ∣ m := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_right (Q^2) P).trans hmid)
  let b : ZMod m := (m / (Q^2*P) : ℕ)
  have hb : addOrderOf b = Q^2*P := addOrderOf_cast_cofactor hmid
  exact odd_crossed_nonzero_mode_of_reordered_class en hQ hP hR hPQ.symm hQR hPR
    (by simpa only [max_comm Q P] using hRl) hQm A hQd v b hb hcard hperiod

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_large_two_layers_per_low_Q_class {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q < R)
    (hq : Q ∣ P^2*Q^2*R) (hr : R ∣ P^2*Q^2*R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hQpart : (B \ oddCrossedRPart R B).Nonempty) :
    ∀ a ∈ A, ∃ a' ∈ A,
      ZMod.castHom hq (ZMod Q) a = ZMod.castHom hq (ZMod Q) a' ∧
      ZMod.castHom hr (ZMod R) a ≠ ZMod.castHom hr (ZMod R) a' := by
  classical
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (1 < R) := ⟨hR.one_lt⟩
  let g := ZMod.castHom hq (ZMod Q)
  let k := ZMod.castHom hr (ZMod R)
  let E := oddCrossedRPart R A
  let D := A \ E
  obtain ⟨c,hc,hcount⟩ := genuine_crossed_actual_periodic_part_layer_count hP hQ hR 
    hPQ hPR hQR.ne A B h hs hAper hBper hTopA hTopB hPA hQB hAR hRA hRB hQpart
  intro a ha
  let v := g a
  let Ez := E.filter fun x => g x = v
  let Dz := D.filter fun x => g x = v
  have hcl := genuine_crossed_lowQ_class_dichotomy hP hQ hR hPQ hPR hQR.ne
    A B h hs hAper hBper hTopA hTopB hPA hQB hRB hQpart v
  change (Ez.card = P*R ∧ Dz = ∅ ∧ ∀ j, residueCount hr Ez j = P) ∨
    (Ez = ∅ ∧ Dz.card = P*R) at hcl
  rcases hcl with ⟨_,_,he⟩ | ⟨_,hd⟩
  · have hz : 0 < (Ez.filter fun x => k x = k a + 1).card := by
      change 0 < residueCount hr Ez (k a + 1)
      rw [he]
      exact hP.pos
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hz
    obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb,hg⟩ := Finset.mem_filter.mp hb
    exact ⟨b,oddCrossedRPart_subset R A hb,hg.symm,fun hn =>
      one_ne_zero (add_left_cancel (hk.symm.trans (hn.symm.trans (add_zero (k a)).symm)))⟩
  · by_contra! hfail
    have hsub : Dz ⊆ D.filter (fun x => k x = k a) := by
      intro b hb
      obtain ⟨hb,hgv⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb,(hfail b (Finset.mem_sdiff.mp hb).1 hgv.symm).symm⟩
    have hh := Finset.card_le_card hsub
    change Dz.card ≤ residueCount hr D (k a) at hh
    rw [hd, hcount (k a)] at hh
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left (hc.trans hQR) hP.pos)) hh

set_option maxHeartbeats 1800000 in
theorem genuine_crossed_large_tiles_left_with_modes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hBQ : (B \ oddCrossedRPart R B).Nonempty)
    (hmodes : (¬cyclotomic (P^2*Q) ℤ ∣ maskPolynomial B) ∨
       (Q < R ∧ (¬cyclotomic (P^2*R) ℤ ∣ maskPolynomial B) ∧
        (¬cyclotomic (P^2*Q*R) ℤ ∣ maskPolynomial B))) :
    Tiles _ A := by
  have hp : P ∣ P^2*Q^2*R := ⟨P*Q^2*R,by ring⟩
  have hq : Q ∣ P^2*Q^2*R := ⟨P^2*Q*R,by ring⟩
  have hr : R ∣ P^2*Q^2*R := Nat.dvd_mul_left _ _
  rcases hmodes with hbase | ⟨hQRlt,hRmode,hQRmode⟩
  · have hlow : cyclotomic P ℤ ∣ maskPolynomial B :=
      opposite_pure_mode_of_nonempty_prime_part hP hp B A _ (isSpectrum_swap h)
        Finset.sdiff_subset hAP (hAper)
    have hhigh : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial B := by
      intro hh
      have hdiv := card_dvd_of_prime_power_modes hP B {0,1} (by
        intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simpa using hlow
        · simpa using hh)
      have hdd : P*P ∣ P*(Q*R) := by
        simpa only [(by decide : ({0,1} : Finset ℕ).card = 2),pow_two,h.1,hs,mul_assoc] using hdiv
      exact (hP.coprime_iff_not_dvd.mp (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right
        ((Nat.coprime_primes hP hR).mpr hPR))) (Nat.dvd_of_mul_dvd_mul_left hP.pos hdd)
    obtain ⟨T,hT⟩ := common_complement_of_crossed_nonzero_modes hP hQ hPQ
      ((((Nat.coprime_primes hP hR).mpr hPR).pow_left 2).mul_left
        (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2))
      B (h.1.trans (hs.trans (by ring))) hQB hhigh hbase
    exact ⟨T,hT A h⟩
  · have ht := genuine_crossed_large_two_layers_per_low_Q_class hP hQ hR hPQ hPR hQRlt
      hq hr A B h hs hAper hBper hTopA hTopB hPA hQB hAR hRA hRB hBQ
    exact odd_crossed_tiles_of_confined_low_Q_classes hP hQ hR hPQ hPR hQR hp hq A B h hs hQB
      (odd_crossed_large_layer_confinement hP hQ hR hPQ hPR hQR hp hq hr
        A B h hRmode hQRmode ht)


private theorem transport_part_nonempty_large {n m : ℕ} (e : n = m) (r : ℕ) (A : Finset (ZMod n)) :
    ((oddCrossedRPart r (transportCyclicSet e A)).Nonempty ↔ (oddCrossedRPart r A).Nonempty) ∧
    (((transportCyclicSet e A) \ oddCrossedRPart r (transportCyclicSet e A)).Nonempty ↔
      (A \ oddCrossedRPart r A).Nonempty) := by
  subst m
  simp only [transportCyclicSet_rfl,iff_self,and_self]

private theorem transport_tiles_large {n m : ℕ} (e : n = m) (A : Finset (ZMod n)) :
    Tiles m (transportCyclicSet e A) ↔ Tiles n A := by
  subst m
  rw [transportCyclicSet_rfl]


private theorem transport_period_crossed {n m : ℕ} (e : n = m) (p r : ℕ)
    (A : Finset (ZMod n))
    (h : ∀ x ∈ A \ oddCrossedRPart r A, ∀ t : ZMod n, p • t = 0 →
      x+t ∈ A \ oddCrossedRPart r A) :
    ∀ x ∈ transportCyclicSet e A \ oddCrossedRPart r (transportCyclicSet e A),
      ∀ t : ZMod m, p • t = 0 →
      x+t ∈ transportCyclicSet e A \ oddCrossedRPart r (transportCyclicSet e A) := by
  subst m
  simpa only [transportCyclicSet_rfl] using h

private theorem genuine_crossed_opposite_modes {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hBQ : (B \ oddCrossedRPart R B).Nonempty) :
    (¬cyclotomic (Q^2*P) ℤ ∣ maskPolynomial A) ∨
    (P < R ∧ (¬cyclotomic (Q^2*R) ℤ ∣ maskPolynomial A) ∧
      (¬cyclotomic (Q^2*P*R) ℤ ∣ maskPolynomial A)) := by
  by_cases hsmall : R < max P Q
  · exact Or.inl (genuine_crossed_Q2P_nonzero hP hQ hR hPQ hPR hQR hsmall
      A B h hs hAper hBper hTopA hTopB hPA hQB hAP hRB hBQ)
  · by_cases hz : cyclotomic (Q^2*P) ℤ ∣ maskPolynomial A
    · have hp : P < R := lt_of_le_of_ne ((le_max_left _ _).trans (Nat.le_of_not_gt hsmall)) hPR
      exact Or.inr ⟨hp, genuine_crossed_Q2R_nonzero_of_base_zero hP hQ hR hPQ hPR hQR
        A B h hs hAper hBper hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ hz,
        genuine_crossed_Q2PR_nonzero_of_base_zero hP hQ hR hPQ hPR hQR
        A B h hs hAper hBper hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ hz⟩
    · exact Or.inl hz

theorem tiles_both_genuine_crossed_mixed {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hBQ : (B \ oddCrossedRPart R B).Nonempty) :
    Tiles _ A ∧ Tiles _ B := by
  let e : P^2*Q^2*R = Q^2*P^2*R := by ring
  let : NeZero (Q^2*P^2*R) := ⟨e ▸ NeZero.ne (P^2*Q^2*R)⟩
  let A' := transportCyclicSet e A
  let B' := transportCyclicSet e B
  have h' : IsSpectrum _ B' A' := isSpectrum_swap ((transportCyclicSet_spectrum e A B).mpr h)
  have hs' : B'.card = Q*P*R := by
    rw [transportCyclicSet_card,h.1,hs,mul_comm Q P]
  have hTopA' : cyclotomic (Q^2*P^2*R) ℤ ∣ maskPolynomial A' := by
    rwa [transportCyclicSet_mask,← e]
  have hTopB' : cyclotomic (Q^2*P^2*R) ℤ ∣ maskPolynomial B' := by
    rwa [transportCyclicSet_mask,← e]
  have hPA' : ¬cyclotomic P ℤ ∣ maskPolynomial A' := by rwa [transportCyclicSet_mask]
  have hQB' : ¬cyclotomic Q ℤ ∣ maskPolynomial B' := by rwa [transportCyclicSet_mask]
  have hAR' : cyclotomic R ℤ ∣ maskPolynomial A' := by rwa [transportCyclicSet_mask]
  have hBR' : cyclotomic R ℤ ∣ maskPolynomial B' := by rwa [transportCyclicSet_mask]
  have hRA' := (transport_part_nonempty_large e R A).1.mpr hRA
  have hAP' := (transport_part_nonempty_large e R A).2.mpr hAP
  have hRB' := (transport_part_nonempty_large e R B).1.mpr hRB
  have hBQ' := (transport_part_nonempty_large e R B).2.mpr hBQ
  have hAPer' := transport_period_crossed e P R A hAper
  have hBPer' := transport_period_crossed e Q R B hBper
  have hAm := genuine_crossed_opposite_modes hP hQ hR hPQ hPR hQR
    A B h hs hAper hBper hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ
  have hBm := genuine_crossed_opposite_modes hQ hP hR hPQ.symm hQR hPR
    B' A' h' hs' hBPer' hAPer' hTopB' hTopA' hQB' hPA' hBR' hRB' hBQ' hRA' hAP'
  exact ⟨genuine_crossed_large_tiles_left_with_modes hP hQ hR hPQ hPR hQR A B h hs hAper hBper
      hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ (by simpa only [B',transportCyclicSet_mask] using hBm),
    (transport_tiles_large e B).mp (genuine_crossed_large_tiles_left_with_modes hQ hP hR
      hPQ.symm hQR hPR B' A' h' hs' hBPer' hAPer' hTopB' hTopA' hQB' hPA' hBR'
      hRB' hBQ' hRA' hAP' (by simpa only [A',transportCyclicSet_mask] using hAm))⟩


theorem genuine_crossed_periodic_or_tiles_both {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAmR : cyclotomic R ℤ ∣ maskPolynomial A) (hBmR : cyclotomic R ℤ ∣ maskPolynomial B) :
    (∀ x ∈ A, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), P • t = 0 → x+t ∈ A) ∨
    (∀ x ∈ A, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), R • t = 0 → x+t ∈ A) ∨
    (∀ x ∈ B, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), Q • t = 0 → x+t ∈ B) ∨
    (∀ x ∈ B, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), R • t = 0 → x+t ∈ B) ∨
    (Tiles (P ^ 2 * Q ^ 2 * R) A ∧ Tiles (P ^ 2 * Q ^ 2 * R) B) := by
  classical
  by_cases hAR : (oddCrossedRPart R A).Nonempty
  · by_cases hAP : (A \ oddCrossedRPart R A).Nonempty
    · by_cases hBR : (oddCrossedRPart R B).Nonempty
      · by_cases hBQ : (B \ oddCrossedRPart R B).Nonempty
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (tiles_both_genuine_crossed_mixed hP hQ hR hPQ hPR hQR
              A B hs hsize hAper hBper hTopA hTopB hPA hQB hAmR hBmR hAR hAP hBR hBQ))))
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          intro x hx t ht
          have hxR : x ∈ oddCrossedRPart R B := by
            by_contra hh
            exact hBQ ⟨x,Finset.mem_sdiff.mpr ⟨hx,hh⟩⟩
          exact oddCrossedRPart_subset R B (oddCrossedRPart_periodic R B x hxR t ht)
      · refine Or.inr (Or.inr (Or.inl ?_))
        intro x hx t ht
        have hxQ : x ∈ B \ oddCrossedRPart R B :=
          Finset.mem_sdiff.mpr ⟨hx,fun he => hBR ⟨x,he⟩⟩
        exact (Finset.mem_sdiff.mp
          (hBper x hxQ t ht)).1
    · refine Or.inr (Or.inl ?_)
      intro x hx t ht
      have hxR : x ∈ oddCrossedRPart R A := by
        by_contra hh
        exact hAP ⟨x,Finset.mem_sdiff.mpr ⟨hx,hh⟩⟩
      exact oddCrossedRPart_subset R A (oddCrossedRPart_periodic R A x hxR t ht)
  · refine Or.inl ?_
    intro x hx t ht
    have hxP : x ∈ A \ oddCrossedRPart R A :=
      Finset.mem_sdiff.mpr ⟨hx,fun he => hAR ⟨x,he⟩⟩
    exact (Finset.mem_sdiff.mp
      (hAper x hxP t ht)).1

/-- The large-singleton balanced crossed branch, now without mixedness
assumptions. Only the genuinely periodic alternatives use the stated
smaller-group packages. -/
theorem tiles_both_genuine_crossed_balanced {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAper : ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P^2*Q^2*R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A)
    (hBper : ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P^2*Q^2*R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (lowerP : PeriodicDescentInputs (P*Q^2*R))
    (lowerQ : PeriodicDescentInputs (P^2*Q*R))
    (lowerR : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  have ha : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  rcases genuine_crossed_periodic_or_tiles_both hP hQ hR hPQ hPR hQR
    A B h hs hAper hBper hTopA hTopB hPA hQB hAR hBR with hAP | hAR | hBQ | hBR | hT
  · exact tiles_both_of_torsion_closure_of_eq hP.pos (by ring) A B ha h hAP
      lowerP.spectralTile lowerP.commonComplement
  · exact tiles_both_of_torsion_closure_of_eq hR.pos rfl A B ha h hAR
      lowerR.spectralTile lowerR.commonComplement
  · exact (tiles_both_of_torsion_closure_of_eq hQ.pos (by ring) B A hb (isSpectrum_swap h) hBQ
      lowerQ.spectralTile lowerQ.commonComplement).symm
  · exact (tiles_both_of_torsion_closure_of_eq hR.pos rfl B A hb (isSpectrum_swap h) hBR
      lowerR.spectralTile lowerR.commonComplement).symm
  · exact hT


/-- The square-prime complement of the actual full singleton lines is
periodic whenever there is a disjoint periodic split. The particular
split provided by the checkerboard-free geometry need not be canonical. -/
theorem genuine_crossed_canonical_period_of_split {n p r : ℕ}
    (B D E : Finset (ZMod n))
    (hde : Disjoint D E) (hcov : D ∪ E = B)
    (hd : ∀ x ∈ D, ∀ t : ZMod n, p • t = 0 → x+t ∈ D)
    (he : ∀ x ∈ E, ∀ t : ZMod n, r • t = 0 → x+t ∈ E) :
    ∀ x ∈ B \ oddCrossedRPart r B, ∀ t : ZMod n, p • t = 0 →
      x+t ∈ B \ oddCrossedRPart r B := by
  classical
  have hDB : D ⊆ B := hcov ▸ Finset.subset_union_left
  have hEB : E ⊆ B := hcov ▸ Finset.subset_union_right
  intro x hx t ht
  obtain ⟨hxB,hxR⟩ := Finset.mem_sdiff.mp hx
  have hxD : x ∈ D := by
    rw [← hcov,Finset.mem_union] at hxB
    refine hxB.resolve_right fun hxE => hxR ((mem_oddCrossedRPart r B x).2
      ⟨hEB hxE, fun u hu => hEB (he x hxE u hu)⟩)
  have htD := hd x hxD t ht
  refine Finset.mem_sdiff.mpr ⟨hDB htD,?_⟩
  intro htR
  have hn : ¬ ∀ u : ZMod n, r • u = 0 → x+u ∈ B :=
    fun hu => hxR ((mem_oddCrossedRPart r B x).2 ⟨hDB hxD,hu⟩)
  push Not at hn
  obtain ⟨u,hu,hxu⟩ := hn
  have htu := (mem_oddCrossedRPart r B _).mp htR |>.2 _ hu
  rw [← hcov,Finset.mem_union] at htu
  rcases htu with hdtu | hetu
  · have hnsm : p • (-t) = 0 := by simp only [nsmul_eq_mul,mul_neg] at ht ⊢; rw [ht,neg_zero]
    exact hxu (hDB (by simpa only [add_right_comm x t u,add_neg_cancel_right] using hd _ hdtu (-t) hnsm))
  · have hnsm : r • (-u) = 0 := by simp only [nsmul_eq_mul,mul_neg] at hu ⊢; rw [hu,neg_zero]
    exact (Finset.disjoint_left.mp hde) htD (by simpa only [add_neg_cancel_right] using he _ hetu (-u) hnsm)

/-- Crossed low modes with one even square and no actual checkerboard
on the side opposite the nonzero order-2 mode. Covers both sizes of the
singleton relative to the odd square. The lower packages are only
used in the globally periodic alternatives. -/
theorem tiles_both_even_squared_balanced_crossed_of_no_board {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hTopA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A) (hBQ : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (hnob : ¬ EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B)
    (lowerP : PeriodicDescentInputs (2*Q^2*R))
    (lowerQ : PeriodicDescentInputs (2^2*Q*R))
    (lowerR : PeriodicDescentInputs (2^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  have hQodd : 3 ≤ Q := by have := hQ.two_le; omega
  obtain ⟨D,E,hde,hcov,hd,he⟩ := even_square_no_genuine_board_periodic_split hQ hR hQ2 hR2 hQR
    A B h hTopB hA2 hnob
  have hAper := odd_crossed_P_part_periodic Nat.prime_two hQ hR hQodd A B h hTopA hBQ
  have hBper := genuine_crossed_canonical_period_of_split B D E hde hcov hd he
  exact tiles_both_genuine_crossed_balanced Nat.prime_two hQ hR hQ2.symm hR2.symm hQR
    A B h hs hAper hBper hTopA hTopB hA2 hBQ hAR hBR lowerP lowerQ lowerR

set_option maxHeartbeats 1600000 in
theorem even_squared_balanced_uniform_QR_board_period_or_parity {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hAQR : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hmB : ¬ cyclotomic (2^2*Q^2) ℤ ∣ maskPolynomial B)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    (∃ u : ZMod 2, ∀ a ∈ A, (lowTriple 2 Q R a).1 = u) ∨
    (∀ x ∈ A, ∀ t : ZMod (2^2*Q^2*R), 2 • t = 0 → x+t ∈ A) := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (1 < Q) := ⟨hQ.one_lt⟩
  let n := 2^2*Q^2*R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let C (x : ZMod 4) (y : ZMod (Q*Q)) (z : ZMod R) : ZMod n := e.symm ((x,y),z)
  have hdQ : Q ∣ n := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_left _ (2^2)).trans (Nat.dvd_mul_right _ R))
  have hdR : R ∣ n := Nat.dvd_mul_left _ _
  have hdQR : Q*R ∣ n := ⟨4*Q,by dsimp [n]; ring⟩
  have hqcast (b : ZMod n) : qLow Q (e b).1.2 = ZMod.castHom hdQ (ZMod Q) b := by
    rw [← ZMod.natCast_zmod_val b,router_crt_natCast hQ hR hQ2 hR2 hQR]
    change qLow Q ((b.val : ℕ) : ZMod (Q*Q)) = ZMod.castHom hdQ (ZMod Q) ((b.val : ℕ) : ZMod n)
    rw [map_natCast,map_natCast]
  have hrcast (b : ZMod n) : (e b).2 = ZMod.castHom hdR (ZMod R) b := by
    rw [← ZMod.natCast_zmod_val b,router_crt_natCast hQ hR hQ2 hR2 hQR,map_natCast]
  have hparcast (b : ZMod n) : evenParity (e b).1.1 = (lowTriple 2 Q R b).1 := by
    rw [← ZMod.natCast_zmod_val b,router_crt_natCast hQ hR hQ2 hR2 hQR]
    change evenParity ((b.val : ℕ) : ZMod 4) =
      ZMod.castHom (Nat.dvd_mul_left 2 (2*Q^2*R) |>.trans
        (show (2*Q^2*R)*2 ∣ n from ⟨1,by dsimp [n]; ring⟩)) (ZMod 2) ((b.val : ℕ) : ZMod n)
    rw [map_natCast,map_natCast]
  let F (v : ZMod Q) (z : ZMod R) := A.filter (fun b => qLow Q (e b).1.2 = v ∧ (e b).2 = z)
  have hF (v : ZMod Q) (z : ZMod R) : (F v z).card = 2 := by
    have hh := card_joint_prime_residue_filter_of_three_modes (k := 2)
      hQ hR hQR hdQR hdQ hdR A (hs.trans (by ring)) hAQ hAR hAQR v z
    simpa only [F,hqcast,hrcast] using hh
  have hthere (v : ZMod Q) (z : ZMod R) : ∃ x y, qLow Q y = v ∧ C x y z ∈ A := by
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (hF v z ▸ (by decide : 0 < (2 : ℕ)))
    obtain ⟨hbA,hbq,hbz⟩ := Finset.mem_filter.mp hb
    refine ⟨(e b).1.1,(e b).1.2,hbq,?_⟩
    rw [← hbz]
    change e.symm (e b) ∈ A
    rwa [e.symm_apply_apply]
  have h4Q : (4 : ℕ).Coprime (Q^2) :=
    Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have h4Qmul : Nat.lcm 4 (Q^2) = 2^2*Q^2 := h4Q.lcm_eq_mul
  have hcross {x x' : ZMod 4} {y y' : ZMod (Q*Q)} {z : ZMod R}
      (ha : C x y z ∈ A) (ha' : C x' y' z ∈ A)
      (hp : evenParity x ≠ evenParity x') : qLow Q y = qLow Q y' := by
    by_contra hq
    apply hmB
    refine router_force_crt_difference e B A (isSpectrum_swap h) ha ha'
      (by nlinarith [hQ.two_le]) ?_
    change addOrderOf (((x,y),z) - ((x',y'),z)) = _
    simp only [Prod.addOrderOf,Prod.mk_sub_mk,sub_self,addOrderOf_zero,Nat.lcm_one_right]
    rw [router_parity_diff_order _ _ hp,router_distinct_qLow_order hQ hq,h4Qmul]
  have hsame {x x' : ZMod 4} {y y' : ZMod (Q*Q)} {z : ZMod R}
      (ha : C x y z ∈ A) (ha' : C x' y' z ∈ A) :
      evenParity x = evenParity x' := by
    by_contra hn
    have hh := hcross ha ha' hn
    obtain ⟨v,hv⟩ := exists_ne (qLow Q y)
    obtain ⟨u,w,hw,hm⟩ := hthere v z
    apply hv
    by_cases hp : evenParity u = evenParity x
    · exact hw.symm.trans ((hcross hm ha' (hp.trans_ne hn)).trans hh.symm)
    · exact hw.symm.trans (hcross hm ha hp)


  by_cases hp : ∃ u : ZMod 2, ∀ a ∈ A, (lowTriple 2 Q R a).1 = u
  · exact Or.inl hp
  right
  push Not at hp
  have hpair (x : ZMod 4) (y : ZMod (Q*Q)) (z : ZMod R) (hx : C x y z ∈ A) :
      C (x+2) y z ∈ A := by
    by_contra hx'
    obtain ⟨b,hb,hbp⟩ := hp (evenParity x)
    let zz := (e b).2
    have hb' : C (e b).1.1 (e b).1.2 zz ∈ A := by
      change e.symm (e b) ∈ A
      rwa [e.symm_apply_apply]
    have hnone (u : ZMod 4) (w : ZMod (Q*Q)) (hu : evenParity u = evenParity x) :
        C u w zz ∉ A := by
      intro he
      exact hbp ((hparcast b).symm.trans ((hsame hb' he).trans hu))
    let L := (Finset.univ : Finset (ZMod (Q*Q))).filter (fun u => qLow Q u = qLow Q y)
    let J := (F (qLow Q y) z).image (fun b => (e b).1.2)
    have hJ : J.card ≤ 2 := (Finset.card_image_le).trans (le_of_eq (hF _ _))
    have hL : L.card = Q := router_qfiber_card _
    have hQgt : 2 < Q := by have := hQ.two_le; omega
    obtain ⟨y',hy'L,hy'J⟩ : ∃ u ∈ L, u ∉ J := by
      by_contra! he
      have := Finset.card_le_card (show L ⊆ J from he)
      omega
    have hylow := (Finset.mem_filter.mp hy'L).2
    have hgap (u : ZMod 4) : C u y' z ∉ A := by
      intro he
      exact hy'J (Finset.mem_image.mpr ⟨C u y' z,by
        exact Finset.mem_filter.mpr ⟨he,by simp only [C,e.apply_symm_apply]; exact ⟨hylow,trivial⟩⟩,
        by simp only [C,e.apply_symm_apply]⟩)
    let s := C 2 0 0
    let t := C 0 (y'-y) 0
    let w := C 0 0 (zz-z)
    have hs0 : 2 • s = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero,show e s = ((2,0),0) from e.apply_symm_apply _]
      change ((2 • (2 : ZMod 4),2 • (0 : ZMod (Q*Q))),2 • (0 : ZMod R)) = ((0,0),0)
      rw [show 2 • (2 : ZMod 4) = 0 by decide,nsmul_zero,nsmul_zero]
    have ht0 : Q • t = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero,show e t = ((0,(y'-y)),0) from e.apply_symm_apply _]
      change ((Q • (0 : ZMod 4),Q • (y'-y)),Q • (0 : ZMod R)) = ((0,0),0)
      have hkill : Q • (y'-y) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (addOrderOf_dvd_right_factor_of_cast_eq_zero _ (by change qLow Q (y'-y) = 0; rw [map_sub,hylow,sub_self]))
      rw [hkill,nsmul_zero,nsmul_zero]
    have hw0 : R • w = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero,show e w = ((0,0),(zz-z)) from e.apply_symm_apply _]
      change ((R • (0 : ZMod 4),R • (0 : ZMod (Q*Q))),R • (zz-z)) = ((0,0),0)
      rw [nsmul_zero,nsmul_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    have hcadd x₀ y₀ z₀ x₁ y₁ z₁ : C x₀ y₀ z₀ + C x₁ y₁ z₁ =
        C (x₀+x₁) (y₀+y₁) (z₀+z₁) := by
      dsimp only [C]
      rw [← map_add]
      rfl
    have hxp := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) x
    have he := full_mode_mixed_difference_periodic Nat.prime_two hQ hR A hTA s t w hs0 ht0 hw0 (C x y z)
    simp only [s,t,w,hcadd,add_zero,zero_add,
      show y+(y'-y) = y' by abel,show z+(zz-z) = zz by abel] at he
    norm_num [indicator_apply,hx,hx',hgap x,hgap (x+2),hnone x y rfl,hnone x y' rfl,
      hnone (x+2) y hxp,hnone (x+2) y' hxp] at he
  intro a ha t ht
  have hct := congrArg e ht
  rw [map_nsmul,map_zero] at hct
  have hy : (e t).1.2 = 0 := by
    apply AddMonoid.addOrderOf_eq_one_iff.mp
    have hd : addOrderOf (e t).1.2 ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (congrArg (fun g : EvenSquareCRT Q R => g.1.2) hct)
    have hdd : addOrderOf (e t).1.2 ∣ Q^2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
      rw [nsmul_eq_mul,show ((Q^2 : ℕ) : ZMod (Q*Q)) = 0 by simpa only [pow_two] using ZMod.natCast_self (Q*Q),zero_mul])
    have hcc := Nat.coprime_pow_primes 2 1 hQ Nat.prime_two hQ2
    exact Nat.dvd_one.mp (by rw [← hcc.gcd_eq_one]; exact Nat.dvd_gcd hdd (by simpa using hd))
  have hz : (e t).2 = 0 := by
    apply AddMonoid.addOrderOf_eq_one_iff.mp
    have hd : addOrderOf (e t).2 ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (congrArg (fun g : EvenSquareCRT Q R => g.2) hct)
    have hdd : addOrderOf (e t).2 ∣ R := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
    have hcc := (Nat.coprime_primes hR Nat.prime_two).mpr hR2
    exact Nat.dvd_one.mp (by rw [← hcc.gcd_eq_one]; exact Nat.dvd_gcd hdd hd)
  have hx0 : 2 • (e t).1.1 = 0 := congrArg (fun g : EvenSquareCRT Q R => g.1.1) hct
  rcases (show ∀ x : ZMod 4, 2 • x = 0 → x = 0 ∨ x = 2 by decide) _ hx0 with hx | hx
  · have ht0 : t = 0 := e.injective (by rw [map_zero]; exact Prod.ext (Prod.ext hx hy) hz)
    simpa only [ht0,add_zero] using ha
  · have ha' : C (e a).1.1 (e a).1.2 (e a).2 ∈ A := by
      simpa only [C,e.symm_apply_apply] using ha
    have he : e (a+t) = (((e a).1.1+2,(e a).1.2),(e a).2) := by
      rw [map_add,show e t = ((2,0),0) from Prod.ext (Prod.ext hx hy) hz]
      change (((e a).1.1+2,(e a).1.2+0),(e a).2+0) = _
      simp
    simpa only [C,← he,e.symm_apply_apply] using hpair _ _ _ ha'

/-- The genuine checkerboard with a vanishing opposite QR mode has an
actual bilateral proper-coset or periodic lift. -/
theorem tiles_both_even_squared_crossed_of_board_and_QR_zero {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hTopA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hAQR : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hboard : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B)
    (lowerP : PeriodicDescentInputs (2*Q^2*R)) :
    Tiles _ A ∧ Tiles _ B := by
  have hAQ := (even_squared_board_forces_opposite_odd_pure_zeros hQ hR hQ2 hR2 hQR A B h hboard).1
  have hmix := router_board_unsigned_nonzero hQ hR hQ2 hR2 hQR B hboard
  have ha : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hQ.pos) hR.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  rcases even_squared_balanced_uniform_QR_board_period_or_parity hQ hR hQ2 hR2 hQR
      A B h hs hAQ hAR hAQR hmix hTopA with ⟨u,hu⟩ | hp
  · exact (tiles_both_of_prime_index_coset
      (show 2 ∣ 2^2*Q^2*R from ⟨2*Q^2*R,by ring⟩) (by decide)
      (show 2^2*Q^2*R = (2*Q^2*R)*2 by ring) B A hb (isSpectrum_swap h) u hu
      lowerP.spectralTile).symm
  · exact tiles_both_of_torsion_closure_of_eq (by decide : 0 < (2 : ℕ)) (by ring)
      A B ha h hp lowerP.spectralTile lowerP.commonComplement

private noncomputable def crossedBoardThirdFiber {R : ℕ} [NeZero R]
    (p : ZMod R → Prop) : Finset (ZMod R) :=
  @Finset.filter _ p (fun z => Classical.propDecidable (p z)) Finset.univ

@[simp] private theorem mem_crossedBoardThirdFiber {R : ℕ} [NeZero R]
    (p : ZMod R → Prop) (z : ZMod R) : z ∈ crossedBoardThirdFiber p ↔ p z := by
  unfold crossedBoardThirdFiber
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

private noncomputable def crossedBoardHalfCount {Q R : ℕ} [NeZero R]
    (M : ZMod 4 → ZMod (Q*Q) → ZMod R → Prop)
    (a : ZMod 4) (y : ZMod (Q*Q)) : ℕ :=
  (crossedBoardThirdFiber (M a y)).card + (crossedBoardThirdFiber (M (a+2) y)).card

private theorem crossedBoardHalfCount_minimal {Q R : ℕ}
    [NeZero (2^2*Q^2*R)] [NeZero Q] [NeZero (Q*Q)] [NeZero R]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hmiss : ¬ cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R))
    (hY : ∃ y ∈ Y, qLow Q y = v) (hYc : ∃ y ∉ Y, qLow Q y = v)
    (hZ : Z.Nonempty) (hZc : ∃ z, z ∉ Z)
    (hboard : ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      ((evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))) :
    let M := fun x y z => (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B
    ∃ w, qLow Q w = v ∧ ∀ y, qLow Q y = v →
      crossedBoardHalfCount M a y = if y = w then R-1 else 1 := by
  classical
  dsimp only
  let M := fun x y z => (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B
  have hp := (show ∀ x : ZMod 4, evenParity (x+2) = evenParity x by decide) a
  have ha := (show ∀ x : ZMod 4, x+2 ≠ x by decide) a
  have hc (y : ZMod (Q*Q)) (hy : qLow Q y = v) :
      crossedBoardHalfCount M a y = if y ∈ Y then Z.card else (Zᶜ).card := by
    have hleft (z : ZMod R) : M a y z ↔ y ∈ Y ∧ z ∈ Z := by
      simpa [M,ne_comm.mp ha] using hboard a y z rfl hy
    have hright (z : ZMod R) : M (a+2) y z ↔ y ∉ Y ∧ z ∉ Z := by
      simpa [M,ha] using hboard (a+2) y z hp hy
    unfold crossedBoardHalfCount
    by_cases hh : y ∈ Y
    · rw [ite_eq_left hh,show (crossedBoardThirdFiber (M a y)) = Z by ext z; simp [hleft,hh],
        show (crossedBoardThirdFiber (M (a+2) y)) = ∅ by ext z; simp [hright,hh]]
      simp
    · rw [ite_eq_right hh,show (crossedBoardThirdFiber (M a y)) = ∅ by ext z; simp [hleft,hh],
        show (crossedBoardThirdFiber (M (a+2) y)) = Zᶜ by ext z; simp [hright,hh]]
      simp
  obtain ⟨hm,_⟩ := even_square_board_minimal_of_missing_QR hQ hR hQ2 hR2 hQR
    A B h hmiss a v Y Z hY hYc hZ hZc hboard
  let F := evenSquaredLowQPart v Y
  let F' := evenSquaredLowQPart v Yᶜ
  have hf (y) : y ∈ F ↔ qLow Q y = v ∧ y ∈ Y := by simp [F,evenSquaredLowQPart]
  have hf' (y) : y ∈ F' ↔ qLow Q y = v ∧ y ∉ Y := by simp [F',evenSquaredLowQPart]
  rcases hm with ⟨hF,hz,_,hzc⟩ | ⟨_,hz,hF',hzc⟩
  · obtain ⟨w,hw⟩ := hY
    have hwF : w ∈ F := (hf w).mpr ⟨hw.2,hw.1⟩
    have hFone : F.card ≤ 1 := le_of_eq hF
    refine ⟨w,hw.2,fun y hy => ?_⟩
    have he : y ∈ Y ↔ y = w :=
      ⟨fun hh => Finset.card_le_one.mp hFone y ((hf y).mpr ⟨hy,hh⟩) w hwF, fun h => h ▸ hw.1⟩
    by_cases hyw : y = w
    · exact (hc y hy).trans ((ite_eq_left (he.mpr hyw)).trans (hz.trans (ite_eq_left hyw).symm))
    · have hn : y ∉ Y := fun h => hyw (he.mp h)
      exact (hc y hy).trans ((ite_eq_right hn).trans (hzc.trans (ite_eq_right hyw).symm))
  · obtain ⟨w,hw⟩ := hYc
    have hwF : w ∈ F' := (hf' w).mpr ⟨hw.2,hw.1⟩
    have hFone : F'.card ≤ 1 := le_of_eq hF'
    refine ⟨w,hw.2,fun y hy => ?_⟩
    have he : y ∉ Y ↔ y = w :=
      ⟨fun hh => Finset.card_le_one.mp hFone y ((hf' y).mpr ⟨hy,hh⟩) w hwF, fun h => h ▸ hw.1⟩
    by_cases hyw : y = w
    · exact (hc y hy).trans ((ite_eq_right (he.mpr hyw)).trans (hzc.trans (ite_eq_left hyw).symm))
    · have hyy : y ∈ Y := by by_contra hh; exact hyw (he.mp hh)
      exact (hc y hy).trans ((ite_eq_left hyy).trans (hz.trans (ite_eq_right hyw).symm))

private theorem crossedBoardHalfCount_sum {Q R : ℕ}
    [NeZero (2^2*Q^2*R)] [NeZero R]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (B : Finset (ZMod (2^2*Q^2*R))) (a : ZMod 4) (y : ZMod (Q*Q))
    (hd : Q*Q ∣ 2^2*Q^2*R) :
    let M := fun x y z => (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B
    residueCount hd B y = crossedBoardHalfCount M a y + crossedBoardHalfCount M (a+1) y := by
  classical
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let M := fun x y z => e.symm ((x,y),z) ∈ B
  have hcast (b : ZMod (2^2*Q^2*R)) : (e b).1.2 = ZMod.castHom hd (ZMod (Q*Q)) b := by
    rw [← ZMod.natCast_zmod_val b,router_crt_natCast hQ hR hQ2 hR2 hQR,map_natCast]
  let D := ((Finset.univ : Finset (ZMod 4)).sigma fun x => crossedBoardThirdFiber (M x y))
  have heD : residueCount hd B y = D.card := by
    unfold residueCount
    refine Finset.card_bij (fun b _ => ⟨(e b).1.1,(e b).2⟩) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hb,hby⟩ := Finset.mem_filter.mp hb
      have he := (hcast b).trans hby
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,(mem_crossedBoardThirdFiber _ _).mpr
        (by rw [← he]; simpa [M] using hb)⟩
    · intro b hb c hc hh
      have hby := (hcast b).trans (Finset.mem_filter.mp hb).2
      have hcy := (hcast c).trans (Finset.mem_filter.mp hc).2
      have hx := congrArg Sigma.fst hh
      have hz := congrArg (fun u : Σ _ : ZMod 4, ZMod R => u.2) hh
      exact e.injective (Prod.ext (Prod.ext hx (hby.trans hcy.symm)) hz)
    · rintro ⟨x,z⟩ hz
      refine ⟨e.symm ((x,y),z), Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · exact (mem_crossedBoardThirdFiber (M x y) z).mp (Finset.mem_sigma.mp hz).2
      · rw [← hcast,e.apply_symm_apply]
      · rw [e.apply_symm_apply]
  change residueCount hd B y = crossedBoardHalfCount M a y + crossedBoardHalfCount M (a+1) y
  rw [heD,Finset.card_sigma]
  have he : (Finset.univ : Finset (ZMod 4)) = {a,a+2,a+1,(a+1)+2} :=
    (show ∀ u : ZMod 4, (Finset.univ : Finset (ZMod 4)) = {u,u+2,u+1,(u+1)+2} by decide) a
  rw [he]
  rw [Finset.sum_insert (by exact (show ∀ u : ZMod 4, u ∉ ({u+2,u+1,(u+1)+2} : Finset _) by decide) a),
      Finset.sum_insert (by exact (show ∀ u : ZMod 4, u+2 ∉ ({u+1,(u+1)+2} : Finset _) by decide) a),
      Finset.sum_insert (by exact (show ∀ u : ZMod 4, u+1 ∉ ({(u+1)+2} : Finset _) by decide) a),
      Finset.sum_singleton]
  unfold crossedBoardHalfCount
  omega

private theorem crossedBoardHalfCount_R_lines {Q R : ℕ} [NeZero R]
    (M : ZMod 4 → ZMod (Q*Q) → ZMod R → Prop)
    (a : ZMod 4) (y : ZMod (Q*Q))
    (h : ∀ z z', (M a y z ↔ M a y z') ∧ (M (a+2) y z ↔ M (a+2) y z')) :
    R ∣ crossedBoardHalfCount M a y := by
  classical
  unfold crossedBoardHalfCount
  apply Nat.dvd_add
  all_goals
    first
    | have h' (z) : M a y z ↔ M a y 0 := (h z 0).1
      by_cases h₀ : M a y 0
      · have he : crossedBoardThirdFiber (M a y) = Finset.univ := by ext z; simp [h',h₀]
        rw [he,Finset.card_univ,ZMod.card]
      · have he : crossedBoardThirdFiber (M a y) = ∅ := by ext z; simp [h',h₀]
        rw [he,Finset.card_empty]; exact dvd_zero _
    | have h' (z) : M (a+2) y z ↔ M (a+2) y 0 := (h z 0).2
      by_cases h₀ : M (a+2) y 0
      · have he : crossedBoardThirdFiber (M (a+2) y) = Finset.univ := by ext z; simp [h',h₀]
        rw [he,Finset.card_univ,ZMod.card]
      · have he : crossedBoardThirdFiber (M (a+2) y) = ∅ := by ext z; simp [h',h₀]
        rw [he,Finset.card_empty]; exact dvd_zero _

set_option maxHeartbeats 1600000 in
/-- A genuine minimal checkerboard cannot have a uniform unsigned
high-Q marginal: compare its distinguished digit with a plain digit,
using the exact same low-Q class at the opposite parity. -/
theorem even_squared_crossed_board_QR_nonzero_impossible {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A) (hBQ : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hmiss : ¬cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hboard : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) : False := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  obtain ⟨a,v,Y,Z,hY,hYc,hZ,hZc,hh⟩ := hboard
  let M := fun x y z => (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B
  let S := crossedBoardHalfCount M a
  let T := crossedBoardHalfCount M (a+1)
  have hRgt : 2 < R := by have := hR.two_le; omega
  have hQgt : 2 < Q := by have := hQ.two_le; omega
  have hd : Q*Q ∣ 2^2*Q^2*R := ⟨4*R,by ring⟩
  have hBQ2 := even_square_balanced_square_mode_zero hQ hR hQ2 hR2 hQR A B h hs hBQ
  have hsum (y y' : ZMod (Q*Q)) (hy : qLow Q y = qLow Q y') : S y + T y = S y' + T y' := by
    have he := square_mode_uniform_high_residueCount hQ B hd hBQ2 y y' hy
    rw [crossedBoardHalfCount_sum hQ hR hQ2 hR2 hQR B a y hd,
      crossedBoardHalfCount_sum hQ hR hQ2 hR2 hQR B a y' hd] at he
    exact he
  obtain ⟨w,hw,hS⟩ := crossedBoardHalfCount_minimal hQ hR hQ2 hR2 hQR A B h hmiss
    a v Y Z hY hYc hZ hZc hh
  have hother (w' : ZMod (Q*Q)) : ∃ y, qLow Q y = v ∧ y ≠ w ∧ y ≠ w' := by
    let L := (Finset.univ : Finset (ZMod (Q*Q))).filter (fun u => qLow Q u = v)
    have hL : L.card = Q := router_qfiber_card _
    by_contra! hn
    have he : L ⊆ {w,w'} := by
      intro x hx
      have hx' := hn x (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr (hx' hxw)
    have hh := Finset.card_le_card he
    have hh' : ({w,w'} : Finset (ZMod (Q*Q))).card ≤ 2 := Finset.card_insert_le _ _ |>.trans
      (by simp)
    omega
  have contraR (hT : ∀ y, qLow Q y = v → R ∣ T y) : False := by
    obtain ⟨y,hy,hyw,_⟩ := hother w
    have he := hsum w y (hw.trans hy.symm)
    rw [show S w = R-1 by simpa [S] using hS w hw,
      show S y = 1 by simpa [S,hyw] using hS y hy] at he
    have hmm := congrArg (fun k : ℕ => k % R) he
    rw [Nat.add_mod (R-1) (T w),Nat.add_mod 1 (T y),
      Nat.mod_eq_zero_of_dvd (hT w hw), Nat.mod_eq_zero_of_dvd (hT y hy),
      Nat.mod_eq_of_lt (show R-1 < R by omega),Nat.mod_eq_of_lt (show 1 < R by omega)] at hmm
    simp only [add_zero] at hmm
    rw [Nat.mod_eq_of_lt (show R-1 < R by omega), Nat.mod_eq_of_lt (show 1 < R by omega)] at hmm
    omega
  rcases even_square_top_zero_cell_dispatch hQ hR hQ2 hR2 hQR A B h hTopB hA2 (a+1) v with
    hq | hr | ⟨Y',Z',hY',hYc',hh'⟩
  · obtain ⟨y,hy,hyw,_⟩ := hother w
    have hT : T w = T y := by
      unfold T crossedBoardHalfCount
      have h1 : (crossedBoardThirdFiber (M (a+1) w)) = crossedBoardThirdFiber (M (a+1) y) := by
        ext z
        simpa only [mem_crossedBoardThirdFiber] using (hq w y z hw hy).1
      have h2 : (crossedBoardThirdFiber (M ((a+1)+2) w)) = crossedBoardThirdFiber (M ((a+1)+2) y) := by
        ext z
        simpa only [mem_crossedBoardThirdFiber] using (hq w y z hw hy).2
      rw [h1,h2]
    have he := hsum w y (hw.trans hy.symm)
    rw [hT,show S w = R-1 by simpa [S] using hS w hw,
      show S y = 1 by simpa [S,hyw] using hS y hy] at he
    omega
  · exact contraR (fun y hy => crossedBoardHalfCount_R_lines M (a+1) y (fun z z' => hr y z z' hy))
  · by_cases hg : Z'.Nonempty ∧ ∃ z, z ∉ Z'
    · obtain ⟨w',hw',hT⟩ := crossedBoardHalfCount_minimal hQ hR hQ2 hR2 hQR A B h hmiss
        (a+1) v Y' Z' hY' hYc' hg.1 hg.2 hh'
      obtain ⟨y,hy,hyw,hyw'⟩ := hother w'
      have he := hsum w y (hw.trans hy.symm)
      rw [show S w = R-1 by simpa [S] using hS w hw,
        show S y = 1 by simpa [S,hyw] using hS y hy,
        show T y = 1 by simpa [T,hyw'] using hT y hy,
        show T w = if w = w' then R-1 else 1 from hT w hw] at he
      split at he <;> omega
    · apply contraR
      intro y hy
      apply crossedBoardHalfCount_R_lines M (a+1) y
      have hconst (z z' : ZMod R) : z ∈ Z' ↔ z' ∈ Z' := by
        constructor
        · intro hz
          by_contra hz'
          exact hg ⟨⟨z,hz⟩,z',hz'⟩
        · intro hz'
          by_contra hz
          exact hg ⟨⟨z',hz'⟩,z,hz⟩
      intro z z'
      have hpar := (show ∀ x : ZMod 4, evenParity (x+2) = evenParity x by decide) (a+1)
      exact ⟨(hh' _ _ _ rfl hy).trans (by rw [hconst z z']; exact (hh' _ _ _ rfl hy).symm),
        (hh' _ _ _ hpar hy).trans (by rw [hconst z z']; exact (hh' _ _ _ hpar hy).symm)⟩

/-- The complete crossed orientation with nonzero order 2 on A and
nonzero order Q on B. It includes genuine checkerboards, both strict
singleton orderings, and globally periodic alternatives. -/
theorem tiles_both_even_squared_balanced_crossed {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hTopA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A) (hBQ : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (lowerP : PeriodicDescentInputs (2*Q^2*R))
    (lowerQ : PeriodicDescentInputs (2^2*Q*R))
    (lowerR : PeriodicDescentInputs (2^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  by_cases hb : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B
  · by_cases hqr : cyclotomic (Q*R) ℤ ∣ maskPolynomial A
    · exact tiles_both_even_squared_crossed_of_board_and_QR_zero
        hQ hR hQ2 hR2 hQR A B h hs hTopA hAR hqr hb lowerP
    · exact (even_squared_crossed_board_QR_nonzero_impossible
        hQ hR hQ2 hR2 hQR A B h hs hTopB hA2 hBQ hqr hb).elim
  · exact tiles_both_even_squared_balanced_crossed_of_no_board
      hQ hR hQ2 hR2 hQR A B h hs hTopA hTopB hA2 hBQ hAR hBR hb lowerP lowerQ lowerR

end FugledeP2Q2R

#print axioms FugledeP2Q2R.genuine_crossed_actual_QR_slice_rank
#print axioms FugledeP2Q2R.genuine_crossed_lowQ_class_dichotomy
#print axioms FugledeP2Q2R.genuine_crossed_Q2PR_nonzero_of_base_zero
#print axioms FugledeP2Q2R.genuine_crossed_Q2R_nonzero_of_base_zero
#print axioms FugledeP2Q2R.tiles_both_genuine_crossed_mixed
#print axioms FugledeP2Q2R.tiles_both_genuine_crossed_balanced
#print axioms FugledeP2Q2R.tiles_both_even_squared_balanced_crossed_of_no_board

#print axioms FugledeP2Q2R.tiles_both_even_squared_crossed_of_board_and_QR_zero

#print axioms FugledeP2Q2R.even_squared_crossed_board_QR_nonzero_impossible
#print axioms FugledeP2Q2R.tiles_both_even_squared_balanced_crossed
