module

public import EvenBothSingletonZero
public import LoneTopActualLines

/-! Actual periodic frequency parts and the rank-trace slice condition for
an odd crossed balanced pair. No decomposition of the point set is assumed. -/

public section

open Polynomial
open scoped BigOperators ZMod

namespace FugledeP2Q2R

/-- Union of complete singleton torsion lines in the actual set. -/
noncomputable def oddCrossedRPart {n : ℕ} (r : ℕ) (B : Finset (ZMod n)) :
    Finset (ZMod n) := by
  classical
  exact B.filter fun x => ∀ s : ZMod n, r • s = 0 → x + s ∈ B

theorem mem_oddCrossedRPart {n : ℕ} (r : ℕ) (B : Finset (ZMod n)) (x : ZMod n) :
    x ∈ oddCrossedRPart r B ↔ x ∈ B ∧ ∀ s : ZMod n, r • s = 0 → x + s ∈ B := by
  classical
  rw [oddCrossedRPart, Finset.mem_filter]

theorem oddCrossedRPart_subset {n : ℕ} (r : ℕ) (B : Finset (ZMod n)) :
    oddCrossedRPart r B ⊆ B := fun x hx => ((mem_oddCrossedRPart r B x).mp hx).1

theorem oddCrossedRPart_periodic {n : ℕ} (r : ℕ) (B : Finset (ZMod n)) :
    ∀ x ∈ oddCrossedRPart r B, ∀ s : ZMod n, r • s = 0 → x + s ∈ oddCrossedRPart r B := by
  intro x hx s hs
  have h := ((mem_oddCrossedRPart r B x).mp hx).2
  apply (mem_oddCrossedRPart r B (x+s)).mpr
  exact ⟨h s hs, fun t ht => by rw [add_assoc]; exact h (s+t) (by simp [hs, ht])⟩

/-- The actual complement of the complete singleton part is Q-periodic. -/
theorem odd_crossed_Q_part_periodic {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPodd : 3 ≤ P)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A) :
    ∀ x ∈ B \ oddCrossedRPart R B, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R),
      Q • t = 0 → x+t ∈ B \ oddCrossedRPart R B := by
  classical
  intro x hx t ht
  obtain ⟨hxB, hxR⟩ := Finset.mem_sdiff.mp hx
  have hbad : ¬ ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), R • s = 0 → x+s ∈ B :=
    fun hh => hxR ((mem_oddCrossedRPart R B x).mpr ⟨hxB,hh⟩)
  push Not at hbad
  obtain ⟨s,hs,hsB⟩ := hbad
  have hrect := top_zero_missing_odd_prime_implies_rectangle hP hQ hR
    (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) hPodd A B h hTopB hPA t s ht hs x
  have htB := member_shift_of_binary_rectangle_forbidden_opposite B x t s hxB hsB hrect
  refine Finset.mem_sdiff.mpr ⟨htB, ?_⟩
  intro hh
  have htsB := ((mem_oddCrossedRPart R B (x+t)).mp hh).2 s hs
  norm_num [indicator_apply, hxB, hsB, htB, htsB] at hrect

private theorem torsion_period_card_dvd {n k d : ℕ} [NeZero n] (he : n = k * d)
    (E : Finset (ZMod n)) (h : ∀ x ∈ E, ∀ s : ZMod n, d • s = 0 → x+s ∈ E) :
    d ∣ E.card := by
  subst n
  let : NeZero k := ⟨fun hk => (NeZero.ne (k * d)) (by simp [hk])⟩
  let : NeZero d := ⟨fun hd => (NeZero.ne (k * d)) (by simp [hd])⟩
  have hh := congrArg Finset.card (eq_fiberPreimage_of_torsion_closure E h)
  rw [card_fiberPreimage] at hh
  rw [hh]
  exact Nat.dvd_mul_left _ _

private theorem odd_nontrivial_cofactor_phase {n k d : ℕ} [NeZero n] (he : n = k * d)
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

private theorem cofactor_torsion {n k d : ℕ} (he : n = k*d) : d • (k : ZMod n) = 0 := by
  rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm d k, ← he, ZMod.natCast_self]

/-- The Q-part spectral projection restricted to the actual low-Q/R slice
has integral trace, forcing P to divide its slice cardinality. -/
theorem odd_crossed_actual_QR_slice_rank {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPodd : 3 ≤ P)
    (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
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
  have hpD := odd_crossed_Q_part_periodic hP hQ hR hPodd A B hs hTopB hPA
  have hpE := oddCrossedRPart_periodic R B
  have htD := fun x hx => hpD x hx (tq : ZMod n) (cofactor_torsion eqQ)
  have htE := fun x hx => hpE x hx (tr : ZMod n) (cofactor_torsion eqR)
  have hQC := torsion_period_card_dvd eqQ D hpD
  have hRC := torsion_period_card_dvd eqR E hpE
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
      refine ⟨(tr : ZMod n), odd_nontrivial_cofactor_phase eqR hRd _ hne, Or.inr ?_⟩
      simpa only [hcompl] using htE
    · have hne : f (y-x) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr (by rwa [hxq])
      exact ⟨(tq : ZMod n), odd_nontrivial_cofactor_phase eqQ hQd _ hne, Or.inl htD⟩)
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


/-- Reciprocal actual line decomposition in the same CRT ordering. -/
theorem odd_crossed_P_part_periodic {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQodd : 3 ≤ Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B) :
    ∀ x ∈ A \ oddCrossedRPart R A, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R),
      P • t = 0 → x+t ∈ A \ oddCrossedRPart R A := by
  classical
  intro x hx t ht
  obtain ⟨hxA, hxR⟩ := Finset.mem_sdiff.mp hx
  have hbad : ¬ ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), R • s = 0 → x+s ∈ A :=
    fun hh => hxR ((mem_oddCrossedRPart R A x).mpr ⟨hxA,hh⟩)
  push Not at hbad
  obtain ⟨s,hs,hsA⟩ := hbad
  have hrect := top_zero_missing_odd_prime_implies_rectangle hP hQ hR
    (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) hQodd B A (isSpectrum_swap h) hTopA hQB t s ht hs x
  have htA := member_shift_of_binary_rectangle_forbidden_opposite A x t s hxA hsA hrect
  refine Finset.mem_sdiff.mpr ⟨htA, ?_⟩
  intro hh
  have htsA := ((mem_oddCrossedRPart R A (x+t)).mp hh).2 s hs
  norm_num [indicator_apply, hxA, hsA, htA, htsA] at hrect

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
  have htr : r • t = 0 := cofactor_torsion he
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
  have hchar : character n t t ≠ 1 := odd_nontrivial_cofactor_phase he hrd t hnon
  have hz : 𝓕 (indicator E) t = 0 := by
    by_contra hh
    exact hchar ((periodic_iff_fourier_support (indicator E) t).mp ht t hh)
  rw [dft_indicator] at hz
  have hot : addOrderOf (-t) = r := by
    rw [addOrderOf_neg]
    have hd : n / r = k := by rw [he,Nat.mul_div_cancel _ hr.pos]
    simpa only [hd,t] using addOrderOf_cast_cofactor hrd
  simpa only [hot] using (spectral_sum_zero_iff_cyclotomic_order E (-t)).mp hz

/-- Each full low-Q class in A has precisely one of the two line
types: either it consists of P complete R-lines (seen as P points at
every singleton residue), or all of its points are in its P-line part. -/
theorem odd_crossed_lowQ_class_dichotomy {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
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
    · exact odd_crossed_P_part_periodic hP hQ hR hQodd A B hs hTopA hQB x hx s ht
    · rw [map_add,torsion_cast_zero f hcPQ s ht,add_zero,hv]
    · rw [map_add,torsion_cast_zero g hcPR s ht,add_zero,hz]
  have hPD := torsion_period_card_dvd ep D0 hpD
  obtain ⟨hF,hPC⟩ := odd_crossed_actual_QR_slice_rank hP hQ hR hPodd hQR A B hs hsize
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

#print axioms odd_crossed_Q_part_periodic
#print axioms odd_crossed_actual_QR_slice_rank
#print axioms odd_crossed_lowQ_class_dichotomy

end FugledeP2Q2R
