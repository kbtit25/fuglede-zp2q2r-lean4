module

public import BothFullModes
public import PrimeEquidistribution

/-! Locking of a low-prime class by a full line when certain
opposite mixed modes are missing. -/

public section

open scoped BigOperators ZMod
open Polynomial

namespace FugledeP2Q2R

private def lowCRT {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P ^ 2 * Q ^ 2 * R) ≃+* (ZMod (P * P) × ZMod (Q * Q)) × ZMod R := by
  have h₁ : ((P * P) * (Q * Q)).Coprime R := by
    simpa only [pow_two, pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left
        (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  have h₂ : (P * P).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  exact (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans
      ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod R))))

private theorem lowCRT_low {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
    let e := lowCRT hP hQ hR hPQ hPR hQR
    (ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (e x).1.1,
      ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (e x).1.2, (e x).2) =
      lowTriple P Q R x := by
  dsimp only
  let e := (lowCRT hP hQ hR hPQ hPR hQR).toRingHom
  let f := (RingHom.fst (ZMod (P * P) × ZMod (Q * Q)) (ZMod R)).comp e
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P)).comp
        ((RingHom.fst (ZMod (P * P)) (ZMod (Q * Q))).comp f)) _) x
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q)).comp
        ((RingHom.snd (ZMod (P * P)) (ZMod (Q * Q))).comp f)) _) x
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((RingHom.snd (ZMod (P * P) × ZMod (Q * Q)) (ZMod R)).comp e) _) x

private theorem prime_order_of_ne_zero {p : ℕ} (hp : Nat.Prime p) {x : ZMod p}
    (hx : x ≠ 0) : addOrderOf x = p := by
  have hdv : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  exact ((Nat.dvd_prime hp).mp hdv).resolve_left fun h => hx (AddMonoid.addOrderOf_eq_one_iff.mp h)

private theorem primeSquare_order_of_low_zero {p : ℕ} [NeZero (p * p)]
    (hp : Nat.Prime p) {x : ZMod (p * p)} (hx : x ≠ 0)
    (hcast : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) x = 0) :
    addOrderOf x = p :=
  ((Nat.dvd_prime hp).mp (addOrderOf_dvd_right_factor_of_cast_eq_zero x hcast)).resolve_left
    fun h => hx (AddMonoid.addOrderOf_eq_one_iff.mp h)

private theorem primeSquare_order_of_low_ne_zero {p : ℕ} [NeZero p] [NeZero (p * p)]
    (hp : Nat.Prime p) {x : ZMod (p * p)}
    (hcast : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) x ≠ 0) :
    addOrderOf x = p ^ 2 := by
  have hx : x ≠ 0 := by intro h; exact hcast (by rw [h, map_zero])
  exact (primeSquare_order_ne_zero hp hx).resolve_left
    (fun ho => hcast (primeSquare_cast_eq_zero_of_small_order (by rw [ho])))

private theorem lowCRT_diff_order {n P Q R : ℕ}
    (e : ZMod n ≃+* (ZMod (P * P) × ZMod (Q * Q)) × ZMod R)
    (a b : ZMod n) :
    addOrderOf (a - b) =
      Nat.lcm (Nat.lcm (addOrderOf ((e a).1.1 - (e b).1.1)) (addOrderOf ((e a).1.2 - (e b).1.2)))
        (addOrderOf ((e a).2 - (e b).2)) := by
  rw [← AddEquiv.addOrderOf_eq e.toAddEquiv (a - b)]
  change addOrderOf (e (a - b)) = _
  rw [map_sub, Prod.addOrderOf, Prod.addOrderOf]
  rfl

private theorem prime_axis_replacement_mem {n P Q R : ℕ} [NeZero (P * P)]
    (e : ZMod n ≃+* (ZMod (P * P) × ZMod (Q * Q)) × ZMod R)
    (A : Finset (ZMod n)) (a : ZMod n)
    (hline : ∀ s : ZMod n, P • s = 0 → a + s ∈ A)
    (u : ZMod (P * P))
    (hu : ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) u =
      ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (e a).1.1) :
    e.symm ((u,(e a).1.2),(e a).2) ∈ A := by
  let c := e.symm ((u,(e a).1.2),(e a).2)
  have hcast : ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (u - (e a).1.1) = 0 := by
    rw [map_sub, hu, sub_self]
  have hzero : P • (u - (e a).1.1) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hcast)
  have hec : e c = ((u,(e a).1.2),(e a).2) := e.apply_symm_apply _
  have hos : P • (c - a) = 0 := by
    apply e.injective
    rw [map_nsmul, map_sub, hec, map_zero]
    rw [nsmul_eq_mul] at hzero ⊢
    simp [Prod.ext_iff, hzero]
  have hm := hline (c - a) hos
  simpa only [add_sub_cancel] using hm

/-- In one low P class, a full P-line prevents other singleton layers
if all three opposite mixed-row modes are nonzero. This imposes no
condition on the singleton mode of either member. -/
theorem singleton_locked_by_P_line_of_missing_mixed_row {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (h₀ : ¬cyclotomic (P * R) ℤ ∣ maskPolynomial B)
    (h₁ : ¬cyclotomic (P * Q * R) ℤ ∣ maskPolynomial B)
    (h₂ : ¬cyclotomic (P * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (a b : ZMod (P ^ 2 * Q ^ 2 * R)) (hb : b ∈ A)
    (hline : ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), P • s = 0 → a + s ∈ A)
    (hba : (lowTriple P Q R b).1 = (lowTriple P Q R a).1) :
    (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2 := by
  classical
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let e := lowCRT hP hQ hR hPQ hPR hQR
  let f := ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P)
  have hl (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
      (f (e x).1.1, ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (e x).1.2, (e x).2) =
        lowTriple P Q R x := lowCRT_low hP hQ hR hPQ hPR hQR x
  rw [← hl b, ← hl a] at hba ⊢
  change f (e b).1.1 = f (e a).1.1 at hba
  change (e b).2 = (e a).2
  by_contra hz
  let u : ZMod (P * P) := (e b).1.1 + (P : ZMod (P * P))
  have hlow : f u = f (e a).1.1 := by
    rw [show f u = f (e b).1.1 + f (P : ZMod (P * P)) by rw [map_add],
      map_natCast, ZMod.natCast_self, add_zero, hba]
  let c := e.symm ((u,(e a).1.2),(e a).2)
  have hc : c ∈ A := prime_axis_replacement_mem e A a hline u hlow
  have hec : e c = ((u,(e a).1.2),(e a).2) := e.apply_symm_apply _
  have hzn : c ≠ b := by
    intro he
    have hca : (e c).2 = (e a).2 := by rw [hec]
    exact hz ((congrArg (fun x => (e x).2) he).symm.trans hca)
  have hpne : (P : ZMod (P * P)) ≠ 0 := by
    intro he
    have hlt : P < P * P := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hP.one_lt hP.pos
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at h
    exact hP.ne_zero h
  have hpord : addOrderOf ((e c).1.1 - (e b).1.1) = P := by
    rw [hec]
    change addOrderOf (u - (e b).1.1) = P
    rw [show u - (e b).1.1 = (P : ZMod (P * P)) from add_sub_cancel_left _ _]
    exact primeSquare_order_of_low_zero hP hpne (by rw [map_natCast, ZMod.natCast_self])
  have hrord : addOrderOf ((e c).2 - (e b).2) = R := by
    rw [hec]
    exact prime_order_of_ne_zero hR (sub_ne_zero.mpr (Ne.symm hz))
  have hforc := isSpectrum_difference_forces_cyclotomic B A h c hc b hb hzn
  rw [lowCRT_diff_order e, hpord, hrord] at hforc
  by_cases hq : (e c).1.2 - (e b).1.2 = 0
  · have hpr : P.Coprime R := by simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hP hR hPR
    rw [hq, addOrderOf_zero, Nat.lcm_one_right, hpr.lcm_eq_mul] at hforc
    exact h₀ hforc
  · rcases primeSquare_order_ne_zero hQ hq with hq₁ | hq₂
    · have hpq : P.Coprime Q := by simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hP hQ hPQ
      have hpr : P.Coprime R := by simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hP hR hPR
      have hqr : Q.Coprime R := by simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hQ hR hQR
      rw [hq₁, hpq.lcm_eq_mul, (hpr.mul_left hqr).lcm_eq_mul] at hforc
      exact h₁ hforc
    · have hpq : P.Coprime (Q ^ 2) := by simpa only [pow_one] using Nat.coprime_pow_primes 1 2 hP hQ hPQ
      have hpr : P.Coprime R := by simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hP hR hPR
      have hqr : (Q ^ 2).Coprime R := by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hQ hR hQR
      rw [hq₂, hpq.lcm_eq_mul, (hpr.mul_left hqr).lcm_eq_mul] at hforc
      exact h₂ hforc

private theorem dvd_card_of_closed_shift_at_pure_order {n p k : ℕ} [NeZero n]
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (t : ZMod n)
    (hclosed : ∀ a ∈ A, a + t ∈ A)
    (hord : addOrderOf (k : ZMod n) = p ^ 2)
    (hnt : ¬addOrderOf t ∣ k) : p ∣ A.card := by
  classical
  let e := (Equiv.addRight t).toEmbedding
  have hsub : A.map e ⊆ A := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact hclosed a ha
  have he : A.map e = A := Finset.eq_of_subset_of_card_le hsub (by simp)
  have hmem (a : ZMod n) : a + t ∈ A ↔ a ∈ A := by
    refine ⟨?_, hclosed a⟩
    intro hx
    rw [← he] at hx
    obtain ⟨b,hb,hb'⟩ := Finset.mem_map.mp hx
    exact (add_right_cancel (show b + t = a + t from hb')) ▸ hb
  have hvan : 𝓕 (indicator A) (-(k : ZMod n)) = 0 := by
    by_contra hne
    have hc := (periodic_iff_fourier_support (indicator A) t).mp
      (fun a => by simp only [indicator_apply, hmem a]) (-(k : ZMod n)) hne
    rw [character_eq_stdAddChar, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at hc
    have hh := ZMod.injective_stdAddChar hc
    rw [mul_neg, neg_eq_zero, mul_comm, ← nsmul_eq_mul] at hh
    exact hnt (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hh)
  rw [dft_indicator, neg_neg] at hvan
  have hm := (spectral_sum_zero_iff_cyclotomic_order A (k : ZMod n)).mp hvan
  rw [hord] at hm
  exact prime_dvd_card_of_pure_cyclotomic_mode (j := 1) hp A (by simpa using hm)

/-- The dual mixed row is hit by a zero whenever a full P-line occurs in
the actual set and the low-P class has size not divisible by P. The latter
is deduced from the low P zero and the cardinality valuation, rather
than taken as an input. This does not require a low singleton zero. -/
theorem mixed_row_zero_of_P_line {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hmix : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (htop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hAlow : cyclotomic P ℤ ∣ maskPolynomial A)
    (hBhigh : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial B)
    (hPval : ¬P ^ 2 ∣ A.card)
    (a : ZMod (P ^ 2 * Q ^ 2 * R))
    (hline : ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), P • s = 0 → a + s ∈ A) :
    (cyclotomic (P * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q ^ 2 * R) ℤ ∣ maskPolynomial B) := by
  classical
  by_contra! hmiss
  let n := P ^ 2 * Q ^ 2 * R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := lowCRT hP hQ hR hPQ hPR hQR
  let f := ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P)
  let g := ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q)
  have hp : P ∣ n := dvd_trans (dvd_pow_self P (by decide))
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
  have hpp : P ^ 2 ∣ n := (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _)
  let t : ZMod n := (P * Q ^ 2 * R : ℕ)
  have hto : addOrderOf t = P := by
    have hn : n = (P * Q ^ 2 * R) * P := by dsimp [n]; ring
    have he : n / P = P * Q ^ 2 * R :=
      (congrArg (fun v => v / P) hn).trans (Nat.mul_div_cancel _ hP.pos)
    simpa only [he,t] using addOrderOf_cast_cofactor hp
  have ht : P • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hto])
  have hl (x : ZMod n) : (f (e x).1.1, g (e x).1.2, (e x).2) = lowTriple P Q R x :=
    lowCRT_low hP hQ hR hPQ hPR hQR x
  let C := A.filter (fun b => (lowTriple P Q R b).1 = (lowTriple P Q R a).1)
  have hclosed : ∀ b ∈ C, b + t ∈ C := by
    intro b hb
    obtain ⟨hbA, hbP⟩ := Finset.mem_filter.mp hb
    have hbZ := singleton_locked_by_P_line_of_missing_mixed_row hP hQ hR hPQ hPR hQR
      A B h hmiss.1 hmiss.2.1 hmiss.2.2 a b hbA hline hbP
    have hbLo := hbP
    rw [← hl b, ← hl a] at hbP hbZ
    change f (e b).1.1 = f (e a).1.1 at hbP
    change (e b).2 = (e a).2 at hbZ
    let c := e.symm (((e b).1.1, (e a).1.2), (e a).2)
    have hc : c ∈ A := prime_axis_replacement_mem e A a hline _ hbP
    have hec : e c = (((e b).1.1, (e a).1.2), (e a).2) := e.apply_symm_apply _
    have hq : g (e b).1.2 = g (e a).1.2 := by
      by_contra hne
      have hbq : addOrderOf ((e b).1.2 - (e c).1.2) = Q ^ 2 := by
        rw [hec]
        exact primeSquare_order_of_low_ne_zero hQ (by
          intro hz
          rw [map_sub, sub_eq_zero] at hz
          exact hne hz)
      have hbc : b ≠ c := by
        intro he
        apply hne
        rw [show e b = e c by rw [he], hec]
      have hf := isSpectrum_difference_forces_cyclotomic B A h b hbA c hc hbc
      rw [lowCRT_diff_order e, hbq, hec, hbZ, sub_self, sub_self,
        addOrderOf_zero, addOrderOf_zero, Nat.lcm_one_left, Nat.lcm_one_right] at hf
      exact hBhigh hf
    have hbcQ : Q • (b - c) = 0 := by
      have hc0 : g ((e b).1.2 - (e a).1.2) = 0 := by rw [map_sub, hq, sub_self]
      have hc' : Q • ((e b).1.2 - (e a).1.2) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hc0)
      apply e.injective
      rw [map_nsmul, map_sub, hec, map_zero, nsmul_eq_mul]
      rw [nsmul_eq_mul] at hc'
      simp [Prod.ext_iff, hbZ, hc']
    have hcaP : P • (c - a) = 0 := by
      have hc0 : f ((e b).1.1 - (e a).1.1) = 0 := by rw [map_sub, hbP, sub_self]
      have hc' : P • ((e b).1.1 - (e a).1.1) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hc0)
      apply e.injective
      rw [map_nsmul, map_sub, hec, map_zero, nsmul_eq_mul]
      rw [nsmul_eq_mul] at hc'
      simp [Prod.ext_iff, hc']
    have hct := hline (c - a + t) (by rw [nsmul_add, hcaP, ht, zero_add])
    have hct' : c + t ∈ A := by
      rwa [show a + (c - a + t) = c + t by abel] at hct
    have hr := mask_two_top_orders_imply_rectangle hP hQ hR A hmix htop t (b - c) ht hbcQ c
    have hr' : indicator A (b + t) + indicator A c =
        indicator A (c + t) + indicator A b := by
      rwa [show c + t + (b - c) = b + t by abel, show c + (b - c) = b by abel] at hr
    have hmem : b + t ∈ A := by
      by_contra hn
      norm_num [indicator_apply, hn, hc, hct', hbA] at hr'
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    change ZMod.castHom hp (ZMod P) (b + t) = ZMod.castHom hp (ZMod P) a
    have ht0 : ZMod.castHom hp (ZMod P) t = 0 := by
      simp only [t, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast,
        ZMod.natCast_self, zero_mul]
    rw [map_add, ht0, add_zero]
    exact hbLo
  have hfreq : addOrderOf ((Q ^ 2 * R : ℕ) : ZMod n) = P ^ 2 := by
    have hn : n = (Q ^ 2 * R) * P ^ 2 := by dsimp [n]; ring
    have he : n / P ^ 2 = Q ^ 2 * R :=
      (congrArg (fun v => v / P ^ 2) hn).trans (Nat.mul_div_cancel _ (pow_pos hP.pos _))
    simpa only [he] using addOrderOf_cast_cofactor hpp
  have hnd : ¬addOrderOf t ∣ Q ^ 2 * R := by
    rw [hto]
    intro hd
    rcases hP.dvd_mul.mp hd with hd | hd
    · exact hPQ (((Nat.dvd_prime hQ).mp (hP.dvd_of_dvd_pow hd)).resolve_left hP.ne_one)
    · exact hPR (((Nat.dvd_prime hR).mp hd).resolve_left hP.ne_one)
  have hdiv := dvd_card_of_closed_shift_at_pure_order hP C t hclosed hfreq hnd
  apply hPval
  have hmass : A.card = P * C.card :=
    card_eq_prime_mul_residueCount hP A hp hAlow ((lowTriple P Q R a).1)
  rw [hmass]
  calc
    P ^ 2 = P * P := pow_two P
    _ ∣ P * C.card := Nat.mul_dvd_mul_left P hdiv

/-- In the large both-full-low-zero signature, the mixed row must be hit
unless the set is globally periodic in the Q-direction. -/
theorem mixed_row_zero_or_Q_period_of_both_top_zero_large {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card)
    (hAtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hAlow : cyclotomic P ℤ ∣ maskPolynomial A)
    (hBlow : cyclotomic Q ℤ ∣ maskPolynomial B) :
    (∀ a ∈ A, a + (((P ^ 2 * Q ^ 2 * R) / Q : ℕ) : ZMod (P ^ 2 * Q ^ 2 * R)) ∈ A) ∨
      (cyclotomic (P * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q ^ 2 * R) ℤ ∣ maskPolynomial B) := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  let t : ZMod n := (n / Q : ℕ)
  by_cases hper : ∀ a ∈ A, a + t ∈ A
  · exact Or.inl hper
  · right
    push Not at hper
    obtain ⟨a,ha,hn⟩ := hper
    have hmix := (both_double_square_modes_of_large_card hP hQ hR hPQ hPR hQR
      A B h hPval hQval hlarge).1
    have hq : Q ∣ n := dvd_trans (dvd_pow_self Q (by decide))
      ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
    have ht : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (by rw [show addOrderOf t = Q from addOrderOf_cast_cofactor hq])
    have hline := (pure_torsion_line_through_point_of_two_top_modes hP hQ hR A
      hmix hAtop a ha).resolve_right (fun hh => hn (hh t ht))
    have hbhi : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial B := by
      intro hh
      apply hQval
      have hd := card_dvd_of_prime_power_modes hQ B {0, 1} (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simpa using hBlow
        · simpa using hh)
      simpa only [h.1, Finset.card_pair (by decide : (0 : ℕ) ≠ 1)] using hd
    exact mixed_row_zero_of_P_line hP hQ hR hPQ hPR hQR A B (isSpectrum_swap h)
      hmix hAtop hAlow hbhi hPval a hline

end FugledeP2Q2R
