module

public import OddBalancedCrossed
public import TwoPrimeVanishing
public import FugledeAudit.PhaseUnitary
public import EvenCrossedTile
public import SwappedPrimeCoordinates

/-! Bilateral explicit digit complements for the genuinely mixed odd crossed
balanced branch, below the larger squared prime. -/

public section

open Polynomial
open scoped BigOperators ZMod

namespace FugledeP2Q2R

private theorem torsion_cast_zero {n q p : ℕ} (f : ZMod n →+* ZMod q)
    (hc : p.Coprime q) (x : ZMod n) (hx : p • x = 0) : f x = 0 := by
  have hzero := congrArg f hx
  simp only [nsmul_eq_mul, map_mul, map_natCast, map_zero] at hzero
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime p q).mpr hc
  rw [← hu] at hzero
  have he := congrArg (fun a : ZMod q => (↑(u⁻¹) : ZMod q) * a) hzero
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using he

/-- The two-prime mass obstruction applied to a labelled finite family of
roots (repetitions are permitted). An odd prime R smaller than Q and
distinct from P and Q cannot be the length of a zero sum. -/
theorem odd_crossed_small_root_sum_nonzero {P Q R : ℕ} {ι : Type*} [Fintype ι]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hRQ : R < Q)
    (w : ι → ℂ) (hw : ∀ i, w i ^ (P*Q) = 1)
    (hcard : Fintype.card ι = R) : ∑ i, w i ≠ 0 := by
  classical
  intro hz
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let ζ := ZMod.stdAddChar (1 : ZMod P)
  let η := ZMod.stdAddChar (1 : ZMod Q)
  have hζ : IsPrimitiveRoot ζ P := FugledeAudit.standard_character_primitive_root
  have hη : IsPrimitiveRoot η Q := FugledeAudit.standard_character_primitive_root
  have hcop : (orderOf ζ).Coprime (orderOf η) := by
    rw [← hζ.eq_orderOf, ← hη.eq_orderOf]
    exact (Nat.coprime_primes hP hQ).2 hPQ
  have hroot : IsPrimitiveRoot (ζ*η) (P*Q) := by
    rw [IsPrimitiveRoot.iff_orderOf,
      (Commute.all ζ η).orderOf_mul_eq_mul_orderOf_of_coprime hcop,
      ← hζ.eq_orderOf, ← hη.eq_orderOf]
  have hexp (i : ι) : ∃ t : ℕ, (ζ*η)^t = w i := by
    obtain ⟨t,_,ht⟩ := hroot.eq_pow_of_pow_eq_one (hw i)
    exact ⟨t,ht⟩
  choose j hj using hexp
  let X := Fin (P-1+1)
  let Y := Fin (Q-1+1)
  let label (i : ι) : X × Y :=
    (⟨j i % P, by simpa only [Nat.sub_add_cancel hP.one_le] using Nat.mod_lt (j i) hP.pos⟩,
     ⟨j i % Q, by simpa only [Nat.sub_add_cancel hQ.one_le] using Nat.mod_lt (j i) hQ.pos⟩)
  let F (x : X) (y : Y) : ℕ :=
    (Finset.univ.filter fun i : ι => label i = (x,y)).card
  let z (t : X × Y) := ζ ^ t.1.val * η ^ t.2.val
  have hlabel (i : ι) : w i = z (label i) := by
    rw [← hj i, mul_pow]
    simp only [z,label]
    simp only [hζ.eq_orderOf, hη.eq_orderOf, pow_mod_orderOf]
  have hgroup : ∑ i : ι, w i = ∑ t : X × Y, (F t.1 t.2 : ℂ) * z t := by
    simp_rw [hlabel]
    rw [← Finset.sum_fiberwise Finset.univ label (fun i => z (label i))]
    apply Finset.sum_congr rfl
    intro t _
    calc
      _ = ∑ _ ∈ Finset.univ.filter (fun i : ι => label i = t), z t := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp [F,nsmul_eq_mul]
  have hzero : ∑ x : X, ∑ y : Y, (F x y : ℂ) * (ζ^x.val * η^y.val) = 0 := by
    rw [← Fintype.sum_prod_type']
    exact hgroup.symm.trans hz
  have hcount : ∑ x : X, ∑ y : Y, F x y = R := by
    rw [← Fintype.sum_prod_type', ← hcard]
    exact (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ι))
      (f := label) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  obtain ⟨a,b,hab⟩ := two_prime_vanishing_mass hP hQ hPQ hζ hη F hzero
  rw [hcount] at hab
  have hb : b = 0 := by
    by_contra hb
    have hle : Q ≤ Q*b := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb)
    omega
  have hdiv : P ∣ R := ⟨a, by simpa [hb] using hab⟩
  exact hPR (((Nat.dvd_prime hR).mp hdiv).resolve_left hP.ne_one)


/-- A pure q-line class of the correct mass cannot be invisible at order
p²q. After taking one representative from each q-line, divide out a
common phase; the remaining R terms are roots of order dividing pq. -/
theorem odd_crossed_nonzero_mode_of_periodic_class
    {m p q r : ℕ} [NeZero m] [NeZero p] [NeZero q] [NeZero (m*q)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hlt : r < max p q) (hpm : p ∣ m)
    (B : Finset (ZMod (m*q))) (v : ZMod p) (b : ZMod m) (hbo : addOrderOf b = p^2*q)
    (hcard : (B.filter (fun x => ZMod.castHom (hpm.trans (Nat.dvd_mul_right m q))
      (ZMod p) x = v)).card = q*r)
    (hperiod : ∀ x ∈ B.filter (fun x => ZMod.castHom (hpm.trans (Nat.dvd_mul_right m q))
      (ZMod p) x = v), ∀ t : ZMod (m*q), q • t = 0 →
        x+t ∈ B.filter (fun x => ZMod.castHom (hpm.trans (Nat.dvd_mul_right m q))
          (ZMod p) x = v)) :
    ¬ cyclotomic (p^2*q) ℤ ∣ maskPolynomial B := by
  classical
  intro hzero
  let f := ZMod.castHom (Nat.dvd_mul_right m q) (ZMod m)
  let g := ZMod.castHom hpm (ZMod p)
  let C := B.filter (fun x => ZMod.castHom (hpm.trans (Nat.dvd_mul_right m q)) (ZMod p) x = v)
  let E := C.image f
  have hre : C = fiberPreimage (k := q) E := eq_fiberPreimage_of_torsion_closure C hperiod
  have hcardE : E.card = r := by
    change C.card = q*r at hcard
    rw [hre,card_fiberPreimage, mul_comm E.card q] at hcard
    exact Nat.eq_of_mul_eq_mul_left hq.pos hcard
  have hor : addOrderOf (scaledPoint m q b) = p^2*q := (scaledPoint_addOrder _).trans hbo
  have hsum : ∑ a ∈ C, character (m*q) a (scaledPoint m q b) = 0 :=
    masked_mode_zero_on_prime_residue hp (hpm.trans (Nat.dvd_mul_right m q)) B _ (by
      rw [hor]; exact Nat.dvd_mul_right _ _) (by rwa [hor]) v
  rw [hre, sum_character_fiberPreimage] at hsum
  have hzeroE := (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hcommon (a : E) : g a.val = v := by
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp a.property
    have hval := (Finset.mem_filter.mp hx).2
    rw [← he]
    change (g.comp f) x = v
    rw [ZMod.castHom_comp]
    exact hval
  have hEpos : E.Nonempty := Finset.card_pos.mp (by rw [hcardE]; exact hr.pos)
  obtain ⟨x,hx⟩ := hEpos
  let x0 : E := ⟨x,hx⟩
  let w (a : E) := character m (a.val - x0.val) b
  have hb : (p^2*q) • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hbo])
  have hw (a : E) : w a ^ (p*q) = 1 := by
    have hgc : g (a.val-x0.val) = 0 := by rw [map_sub,hcommon a,hcommon x0,sub_self]
    have hpd : p ∣ (a.val-x0.val).val := by
      rw [← ZMod.natCast_zmod_val (a.val-x0.val), map_natCast,ZMod.natCast_eq_zero_iff] at hgc
      exact hgc
    obtain ⟨u,hu⟩ := hpd
    have hb' : (p : ZMod m)^2 * (q : ZMod m) * b = 0 := by
      simpa only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow] using hb
    have he : (p*q) • ((a.val-x0.val)*b) = 0 := by
      rw [← ZMod.natCast_zmod_val (a.val-x0.val),hu,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul]
      have hh : ((p : ZMod m)*q) * (((p : ZMod m)*u)*b) =
          ((p : ZMod m)^2 * (q : ZMod m) * b) * u := by ring
      rw [hh,hb',zero_mul]
    dsimp only [w]
    rw [character_eq_stdAddChar,← AddChar.map_nsmul_eq_pow,he,AddChar.map_zero_eq_one]
  have hnonzero : ∑ a : E, w a ≠ 0 := by
    have hcf : Fintype.card E = r := by simpa only [Fintype.card_coe] using hcardE
    rcases le_total p q with h | h
    · rw [max_eq_right h] at hlt
      exact odd_crossed_small_root_sum_nonzero hp hq hr hpq hpr hlt w hw hcf
    · rw [max_eq_left h] at hlt
      exact odd_crossed_small_root_sum_nonzero hq hp hr hpq.symm hqr hlt w
        (fun a => by simpa only [mul_comm q p] using hw a) hcf
  apply hnonzero
  have hphase (a : E) : w a * character m x0.val b = character m a.val b := by
    simp only [w,character_eq_stdAddChar,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hun : character m x0.val b ≠ 0 := by
    have he : character m x0.val b * character m x0.val (-b) = 1 := by
      simp only [character_eq_stdAddChar, ← AddChar.map_add_eq_mul, ← mul_add, add_neg_cancel,
        mul_zero, AddChar.map_zero_eq_one]
    intro hh
    rw [hh,zero_mul] at he
    exact zero_ne_one he
  apply mul_right_cancel₀ hun
  rw [zero_mul,Finset.sum_mul]
  simp_rw [hphase]
  exact (Finset.sum_coe_sort E _).trans hzeroE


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

/-- Actual mixed nonzero Fourier order on the P-line side of an odd
crossed pair, when the singleton prime is below the larger squared prime. -/
theorem odd_crossed_Q2P_nonzero {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hRl : R < max P Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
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
  have hclass := odd_crossed_lowQ_class_dichotomy hP hQ hR hPodd hQodd hPQ hPR hQR
    A B hs hsize hTopA hTopB hPA hQB hBR hBQ v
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
    refine Finset.mem_filter.mpr ⟨odd_crossed_P_part_periodic hP hQ hR hQodd A B hs
      hTopA hQB y hy t ht, ?_⟩
    rw [map_add, torsion_cast_zero f ((Nat.coprime_primes hP hQ).2 hPQ) t ht,add_zero,hv]
  have hmid : Q^2*P ∣ m := ⟨R, by dsimp [m]; ring⟩
  have hQm : Q ∣ m := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_right (Q^2) P).trans hmid)
  let b : ZMod m := (m / (Q^2*P) : ℕ)
  have hb : addOrderOf b = Q^2*P := addOrderOf_cast_cofactor hmid
  exact odd_crossed_nonzero_mode_of_reordered_class en hQ hP hR hPQ.symm hQR hPR
    (by simpa only [max_comm Q P] using hRl) hQm A hQd v b hb hcard hperiod


private theorem odd_crossed_high_mode_nonzero {n p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≠ q) (hpr : p ≠ r)
    (A : Finset (ZMod n)) (hcard : A.card = p*q*r)
    (hlo : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬ cyclotomic (p^2) ℤ ∣ maskPolynomial A := by
  intro hhi
  have hdd := card_dvd_of_prime_power_modes hp A {0, 1} (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hlo
    · simpa using hhi)
  have hd : p*p ∣ p*(q*r) := by simpa only [(by decide : ({0,1} : Finset ℕ).card = 2),pow_two,hcard,mul_assoc] using hdd
  rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hd) with h | h
  · exact hpq (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)
  · exact hpr (((Nat.dvd_prime hr).mp h).resolve_left hp.ne_one)

private theorem transportPart_nonempty {n m : ℕ} (e : n = m) (r : ℕ) (A : Finset (ZMod n)) :
    ((oddCrossedRPart r (transportCyclicSet e A)).Nonempty ↔ (oddCrossedRPart r A).Nonempty) ∧
    (((transportCyclicSet e A) \ oddCrossedRPart r (transportCyclicSet e A)).Nonempty ↔
      (A \ oddCrossedRPart r A).Nonempty) := by
  subst m
  simp only [transportCyclicSet_rfl,iff_self,and_self]

private theorem transportTiles {n m : ℕ} (e : n = m) (A : Finset (ZMod n)) :
    Tiles m (transportCyclicSet e A) ↔ Tiles n A := by
  subst m
  rw [transportCyclicSet_rfl]

/-- The actual mixed crossed branch has bilateral explicit CRT
complements, when R is below the larger squared prime. -/
theorem tiles_both_odd_crossed_mixed {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hRl : R < max P Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : (oddCrossedRPart R A).Nonempty) (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hBR : (oddCrossedRPart R B).Nonempty) (hBQ : (B \ oddCrossedRPart R B).Nonempty) :
    Tiles (P ^ 2 * Q ^ 2 * R) A ∧ Tiles (P ^ 2 * Q ^ 2 * R) B := by
  classical
  have he : P^2*Q^2*R = Q^2*P^2*R := by ring
  let : NeZero (Q^2*P^2*R) := ⟨he ▸ NeZero.ne (P^2*Q^2*R)⟩
  let A' := transportCyclicSet he A
  let B' := transportCyclicSet he B
  have hs' : IsSpectrum _ B' A' := isSpectrum_swap ((transportCyclicSet_spectrum he A B).mpr hs)
  have hBA : B.card = P*Q*R := hs.1.trans hsize
  have hsize' : B'.card = Q*P*R := by rw [transportCyclicSet_card, hBA, mul_comm Q P]
  have hTopA' : cyclotomic (Q ^ 2 * P ^ 2 * R) ℤ ∣ maskPolynomial A' := by
    rwa [transportCyclicSet_mask, ← he]
  have hTopB' : cyclotomic (Q ^ 2 * P ^ 2 * R) ℤ ∣ maskPolynomial B' := by
    rwa [transportCyclicSet_mask, ← he]
  have hPA' : ¬ cyclotomic P ℤ ∣ maskPolynomial A' := by rwa [transportCyclicSet_mask]
  have hQB' : ¬ cyclotomic Q ℤ ∣ maskPolynomial B' := by rwa [transportCyclicSet_mask]
  have hAR' := (transportPart_nonempty he R A).1.mpr hAR
  have hAP' := (transportPart_nonempty he R A).2.mpr hAP
  have hBQ' := (transportPart_nonempty he R B).2.mpr hBQ
  have hAmix := odd_crossed_Q2P_nonzero hP hQ hR hPodd hQodd hPQ hPR hQR hRl
    A B hs hsize hTopA hTopB hPA hQB hAP hBR hBQ
  have hBmix := odd_crossed_Q2P_nonzero hQ hP hR hQodd hPodd hPQ.symm hQR hPR
    (by simpa only [max_comm Q P] using hRl)
    B' A' hs' hsize' hTopB' hTopA' hQB' hPA' hBQ' hAR' hAP'
  have hAlo := (odd_crossed_actual_QR_slice_rank hP hQ hR hPodd hQR A B hs hsize
    hTopB hPA hBR hBQ 0 0).1
  have hBlo := (odd_crossed_actual_QR_slice_rank hQ hP hR hQodd hPR B' A' hs' hsize'
    hTopA' hQB' hAR' hAP' 0 0).1
  have hc : (P^2*Q^2).Coprime R :=
    (((Nat.coprime_primes hP hR).2 hPR).pow_left 2).mul_left
      (((Nat.coprime_primes hQ hR).2 hQR).pow_left 2)
  have hc' : (Q^2*P^2).Coprime R := by simpa only [mul_comm (Q^2)] using hc
  have hA'card : A'.card = Q*P*R := hs'.1.trans hsize'
  obtain ⟨T,hT⟩ := common_complement_of_crossed_nonzero_modes hP hQ hPQ hc B
    (by rw [hBA]; ac_rfl) hQB (odd_crossed_high_mode_nonzero hP hQ hR hPQ hPR B hBA
      (by simpa only [B',transportCyclicSet_mask] using hBlo))
    (by simpa only [B',transportCyclicSet_mask] using hBmix)
  obtain ⟨U,hU⟩ := common_complement_of_crossed_nonzero_modes hQ hP hPQ.symm hc' A'
    (by rw [hA'card]; ac_rfl) hPA' (odd_crossed_high_mode_nonzero hQ hP hR hPQ.symm hQR A'
      hA'card (by simpa only [A',transportCyclicSet_mask] using hAlo))
    (by simpa only [A',transportCyclicSet_mask] using hAmix)
  exact ⟨⟨T,hT A hs⟩, (transportTiles he B).mp ⟨U,hU B' hs'⟩⟩


/-- The odd crossed signatures are reduced to the existing periodic
branches or have both explicit tilings. No mixedness is assumed here. -/
theorem odd_crossed_periodic_or_tiles_both {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hRl : R < max P Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B) :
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
            (tiles_both_odd_crossed_mixed hP hQ hR hPodd hQodd hPQ hPR hQR hRl
              A B hs hsize hTopA hTopB hPA hQB hAR hAP hBR hBQ))))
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
          (odd_crossed_Q_part_periodic hP hQ hR hPodd A B hs hTopB hPA x hxQ t ht)).1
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
      (odd_crossed_P_part_periodic hP hQ hR hQodd A B hs hTopA hQB x hxP t ht)).1

#print axioms odd_crossed_small_root_sum_nonzero
#print axioms odd_crossed_Q2P_nonzero
#print axioms tiles_both_odd_crossed_mixed
#print axioms odd_crossed_periodic_or_tiles_both

end FugledeP2Q2R
