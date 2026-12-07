module

public import BalancedOddMissingTopClosure
public import LoneTopMissingBlock
public import SwappedPrimeCoordinates

/-! The common-anchor, noncentral singleton layers in the ordered
balanced branch with an actual singleton zero on the partner. -/

public section
open Polynomial Fuglede.Zp2q2r
open scoped BigOperators ZMod

namespace FugledeP2Q2R

/-- If every singleton slice of the actual cross has the balanced mass PQ,
then each noncentral slice is the entire corresponding native low cell. -/
theorem balanced_cross_singleton_zero_fills_noncentral_layers {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (B : Finset (ZMod (P^2*Q^2*R))) (hcard : B.card = P*Q*R)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial B)
    (c : ZMod P × ZMod Q × ZMod R)
    (hcross : ∀ b ∈ B, ((lowTriple P Q R b).1 = c.1 ∧
      (lowTriple P Q R b).2.1 = c.2.1) ∨
      ((lowTriple P Q R b).1 = c.1 ∧ (lowTriple P Q R b).2.2 = c.2.2) ∨
      ((lowTriple P Q R b).2.1 = c.2.1 ∧ (lowTriple P Q R b).2.2 = c.2.2))
    (b : ZMod (P^2*Q^2*R)) (hbP : (lowTriple P Q R b).1 = c.1)
    (hbQ : (lowTriple P Q R b).2.1 = c.2.1)
    (hbR : (lowTriple P Q R b).2.2 ≠ c.2.2) : b ∈ B := by
  classical
  let : NeZero R := ⟨hR.ne_zero⟩
  let n := P^2*Q^2*R
  let z := (lowTriple P Q R b).2.2
  let f := ZMod.castHom (Nat.dvd_mul_left R (P^2*Q^2)) (ZMod R)
  let D := B.filter (fun x => f x = z)
  let E := (Finset.univ : Finset (ZMod n)).filter (fun x => lowTriple P Q R x = (c.1,c.2.1,z))
  have hD : D.card = P*Q := by
    have hh := card_eq_prime_mul_residueCount hR B (Nat.dvd_mul_left R (P^2*Q^2)) hR0 z
    change B.card = R*D.card at hh
    rw [hcard,mul_comm (P*Q) R] at hh
    exact (Nat.eq_of_mul_eq_mul_left hR.pos hh).symm
  have hDE : D ⊆ E := by
    intro x hx
    obtain ⟨hxB,hxz⟩ := Finset.mem_filter.mp hx
    change (lowTriple P Q R x).2.2 = z at hxz
    have hpair := (hcross x hxB).resolve_right
      (fun h => h.elim (fun hh => hbR (hxz.symm.trans hh.2)) (fun hh => hbR (hxz.symm.trans hh.2)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Prod.ext hpair.1 (Prod.ext hpair.2 hxz)⟩
  have hEcap : E.card ≤ P*Q :=
    card_le_lowTriple_fiber hP hQ hR hPQ hPR hQR Finset.univ _
  have he : D = E := Finset.eq_of_subset_of_card_le hDE (hD.symm ▸ hEcap)
  have hbE : b ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Prod.ext hbP (Prod.ext hbQ rfl)⟩
  exact (Finset.mem_filter.mp (he.symm ▸ hbE)).1

private theorem native_cast_natVal {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    ZMod.castHom hd (ZMod d) x = (x.val : ZMod d) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x,map_natCast]

private theorem native_cast_zero_iff_dvd {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
  rw [native_cast_natVal,ZMod.natCast_eq_zero_iff]

/-- The anchored-profile coefficient formula in an arbitrary presentation
of the same cyclic modulus. -/
theorem dft_anchored_profile_of_modulus_eq {m k n : ℕ} [NeZero m] [NeZero k] [NeZero n]
    (hn : n = m*k) (hm : m ∣ n)
    (A : Finset (ZMod n)) (e : ZMod m ≃ ↥A)
    (he : ∀ x, ZMod.castHom hm (ZMod m) (e x).val = x)
    (u b : ZMod n) (v : ZMod m) :
    𝓕 (fun x => character n (e x).val (b-u)) v =
      ∑ a ∈ A, character n a (b-(u+(v.val : ZMod n)*k)) := by
  subst n
  classical
  rw [dft_eq_sum_character, ← A.sum_coe_sort (fun x =>
    character (m*k) x (b-(u+(v.val : ZMod (m*k))*k)))]
  apply Fintype.sum_equiv e
  intro x
  have hcomm {d : ℕ} [NeZero d] (a b : ZMod d) : character d a b = character d b a := by
    simp only [character_eq_stdAddChar,mul_comm a b]
  have hneg : scaledPoint m k (-v) = -scaledPoint m k v := by
    simpa only [zero_sub, scaledPoint, ZMod.val_zero, Nat.cast_zero, zero_mul] using
      scaledPoint_sub (k := k) (0 : ZMod m) v
  have hchar : character m x (-v) = character (m*k) (e x).val (-scaledPoint m k v) := by
    calc
      _ = character m (-v) x := hcomm x (-v)
      _ = character (m*k) (scaledPoint m k (-v)) (e x).val := by rw [character_scaledPoint,he]
      _ = _ := by rw [hneg,hcomm]
  rw [hchar]
  simp only [character_eq_stdAddChar, ← AddChar.map_add_eq_mul, scaledPoint]
  congr 2
  ring

private theorem char_one_of_torsion_and_zero_cast {n r : ℕ} [NeZero n]
    (hr : r ∣ n) (s v : ZMod n) (hs : r • s = 0) (hv : ZMod.castHom hr (ZMod r) v = 0) :
    character n s v = 1 := by
  obtain ⟨c,hc⟩ := (native_cast_zero_iff_dvd hr v).mp hv
  have he : v = ((r*c : ℕ) : ZMod n) := by rw [← hc,ZMod.natCast_zmod_val]
  have hzero : s * v = 0 := by
    rw [he,Nat.cast_mul,← mul_assoc,mul_comm s (r : ZMod n),← nsmul_eq_mul,hs,zero_mul]
  rw [character_eq_stdAddChar,hzero,AddChar.map_zero_eq_one]

/-- A full anchor column outside one singleton layer removes every
nonzero singleton Fourier index from each central-layer profile.
Consequently each such profile is invariant under all singleton shifts. -/
theorem anchored_profile_periodic_from_full_noncentral_layers {n m k p q r : ℕ}
    [NeZero n] [NeZero m] [NeZero k]
    (hn : n = m*k) (hm : m ∣ n) (hdp : p ∣ k) (hdq : q ∣ k)
    (hr : Nat.Prime r) (hrm : r ∣ m) (hkr : r.Coprime k)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (e : ZMod m ≃ ↥A) (he : ∀ x, ZMod.castHom hm (ZMod m) (e x).val = x)
    (hp : p ∣ n) (hq : q ∣ n) (hrn : r ∣ n)
    (u b : ZMod n) (hb : b ∈ B)
    (hbr : ZMod.castHom hrn (ZMod r) b = ZMod.castHom hrn (ZMod r) u)
    (hfull : ∀ c : ZMod n,
      ZMod.castHom hp (ZMod p) c = ZMod.castHom hp (ZMod p) u →
      ZMod.castHom hq (ZMod q) c = ZMod.castHom hq (ZMod q) u →
      ZMod.castHom hrn (ZMod r) c ≠ ZMod.castHom hrn (ZMod r) u → c ∈ B)
    (s : ZMod m) (hs : r • s = 0) :
    ∀ x : ZMod m, character n (e (x+s)).val (b-u) = character n (e x).val (b-u) := by
  let f := ZMod.castHom hrm (ZMod r)
  let g := ZMod.castHom hrn (ZMod r)
  let F := fun x : ZMod m => character n (e x).val (b-u)
  suffices hper : ∀ x, F (x+s) = F x from hper
  apply (periodic_iff_fourier_support F s).mpr
  intro v hv
  have hfv : f v = 0 := by
    by_contra hnv
    let c := u+(v.val : ZMod n)*k
    have hcp : ZMod.castHom hp (ZMod p) c = ZMod.castHom hp (ZMod p) u := by
      change ZMod.castHom hp (ZMod p) (u+(v.val : ZMod n)*(k : ZMod n)) = _
      rw [map_add,map_mul,map_natCast,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hdp,
        mul_zero,add_zero]
    have hcq : ZMod.castHom hq (ZMod q) c = ZMod.castHom hq (ZMod q) u := by
      change ZMod.castHom hq (ZMod q) (u+(v.val : ZMod n)*(k : ZMod n)) = _
      rw [map_add,map_mul,map_natCast,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hdq,
        mul_zero,add_zero]
    have hcr : g c ≠ g u := by
      let : Fact r.Prime := ⟨hr⟩
      change g (u+(v.val : ZMod n)*(k : ZMod n)) ≠ g u
      rw [map_add,map_mul,map_natCast,map_natCast,← native_cast_natVal hrm v]
      have hk : (k : ZMod r) ≠ 0 := fun hzero =>
        (hr.coprime_iff_not_dvd.mp hkr) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      intro heq
      exact (mul_ne_zero hnv hk) (add_left_cancel (heq.trans (add_zero (g u)).symm))
    have hc := hfull c hcp hcq hcr
    have hne : b ≠ c := fun hbc => hcr (hbc ▸ hbr)
    apply hv
    rw [dft_anchored_profile_of_modulus_eq hn hm A e he]
    exact h.2 b hb c hc hne
  exact char_one_of_torsion_and_zero_cast hrm s v hs hfv

private theorem zero_cast_of_product_and_coprime {n d : ℕ} [NeZero n]
    (hd : d ∣ n) (a b : ZMod n) (hc : d.Coprime b.val) (hz : a*b = 0) :
    ZMod.castHom hd (ZMod d) a = 0 := by
  apply (native_cast_zero_iff_dvd hd a).mpr
  have h : (↑(b.val*a.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm,hz]
  exact hc.dvd_of_dvd_mul_left (hd.trans ((ZMod.natCast_eq_zero_iff _ _).mp h))

private theorem zero_cast_of_torsion_and_coprime {n d r : ℕ} [NeZero n]
    (hd : d ∣ n) (a : ZMod n) (hc : d.Coprime r) (hz : r • a = 0) :
    ZMod.castHom hd (ZMod d) a = 0 := by
  apply (native_cast_zero_iff_dvd hd a).mpr
  have h : (↑(r*a.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul,hz]
  exact hc.dvd_of_dvd_mul_left (hd.trans ((ZMod.natCast_eq_zero_iff _ _).mp h))

private theorem singleton_phase_cancellation {n : ℕ} [NeZero n]
    (x y z : ZMod n) (h : character n x z = character n y z) : (x-y)*z = 0 := by
  rw [character_eq_stdAddChar,character_eq_stdAddChar] at h
  rw [sub_mul, ZMod.injective_stdAddChar h, sub_self]

/-- Common-anchor saturation in all off-center singleton layers, together
with one point on each transverse arm, makes the section invariant under
all singleton torsion translations. -/
theorem R_period_of_full_noncentral_layers {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hm : P*Q*R ∣ P^2*Q^2*R)
    (e : ZMod (P*Q*R) ≃ ↥A)
    (he : ∀ x, ZMod.castHom hm (ZMod (P*Q*R)) (e x).val = x)
    (u bp bq : ZMod (P^2*Q^2*R)) (hbP : bp ∈ B) (hbQ : bq ∈ B)
    (hPdiff : (lowTriple P Q R bp).1 ≠ (lowTriple P Q R u).1)
    (hQdiff : (lowTriple P Q R bq).2.1 ≠ (lowTriple P Q R u).2.1)
    (hPRsame : (lowTriple P Q R bp).2.2 = (lowTriple P Q R u).2.2)
    (hQRsame : (lowTriple P Q R bq).2.2 = (lowTriple P Q R u).2.2)
    (hfull : ∀ b : ZMod (P^2*Q^2*R),
      (lowTriple P Q R b).1 = (lowTriple P Q R u).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R u).2.1 →
      (lowTriple P Q R b).2.2 ≠ (lowTriple P Q R u).2.2 → b ∈ B) :
    ∀ a ∈ A, ∀ t : ZMod (P^2*Q^2*R), R • t = 0 → a+t ∈ A := by
  let n := P^2*Q^2*R
  let m := P*Q*R
  let k := P*Q
  let : NeZero m := ⟨(Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos).ne'⟩
  let : NeZero k := ⟨mul_ne_zero hP.ne_zero hQ.ne_zero⟩
  let hp : P ∣ n := ⟨P*Q^2*R,by dsimp [n]; ring⟩
  let hq : Q ∣ n := ⟨P^2*Q*R,by dsimp [n]; ring⟩
  let hrn : R ∣ n := Nat.dvd_mul_left _ _
  let hpm : P^2 ∣ n := ⟨Q^2*R,by dsimp [n]; ring⟩
  let hqm : Q^2 ∣ n := ⟨P^2*R,by dsimp [n]; ring⟩
  let hrm : R ∣ m := Nat.dvd_mul_left _ _
  let hdp : P ∣ k := Nat.dvd_mul_right _ _
  let hdq : Q ∣ k := Nat.dvd_mul_left _ _
  have hpcq := (Nat.coprime_primes hP hQ).mpr hPQ
  have hpcr := (Nat.coprime_primes hP hR).mpr hPR
  have hqcr := (Nat.coprime_primes hQ hR).mpr hQR
  have hkr : R.Coprime k := (hpcr.mul_left hqcr).symm
  have hn : n = m*k := by dsimp [n,m,k]; ring
  let f := ZMod.castHom hm (ZMod m)
  let fp := ZMod.castHom hp (ZMod P)
  let fq := ZMod.castHom hq (ZMod Q)
  let fr := ZMod.castHom hrn (ZMod R)
  let fP := ZMod.castHom hpm (ZMod (P^2))
  let fQ := ZMod.castHom hqm (ZMod (Q^2))
  have hrcomp (x : ZMod n) : ZMod.castHom hrm (ZMod R) (f x) = fr x := by
    rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast,map_natCast]
  have hbpc : (P^2).Coprime (bp-u).val := by
    apply Nat.Coprime.pow_left
    apply hP.coprime_iff_not_dvd.mpr
    intro hd
    have hh := (native_cast_zero_iff_dvd hp (bp-u)).mpr hd
    rw [map_sub,sub_eq_zero] at hh
    exact hPdiff hh
  have hbqc : (Q^2).Coprime (bq-u).val := by
    apply Nat.Coprime.pow_left
    apply hQ.coprime_iff_not_dvd.mpr
    intro hd
    have hh := (native_cast_zero_iff_dvd hq (bq-u)).mpr hd
    rw [map_sub,sub_eq_zero] at hh
    exact hQdiff hh
  intro a ha t ht
  let x := f a
  let s := f t
  have hs : R • s = 0 := by rw [← map_nsmul,ht,map_zero]
  have haeq : (e x).val = a := by
    have hx : f a = e.symm ⟨a,ha⟩ := by
      have hh := he (e.symm ⟨a,ha⟩)
      rwa [Equiv.apply_symm_apply] at hh
    change (e (f a)).val = a
    rw [hx,Equiv.apply_symm_apply]
  let a' := (e (x+s)).val
  have haa' : f a' = x+s := he _
  have hperm (b : ZMod n) (hb : b ∈ B) (hbr : fr b = fr u) :
      (a'-a)*(b-u) = 0 := by
    have hh := anchored_profile_periodic_from_full_noncentral_layers hn hm hdp hdq
      hR hrm hkr A B h e he hp hq hrn u b hb hbr hfull s hs x
    rw [haeq] at hh
    exact singleton_phase_cancellation a' a (b-u) hh
  have hp0 : fP (a'-a) = 0 :=
    zero_cast_of_product_and_coprime hpm (a'-a) (bp-u) hbpc (hperm bp hbP hPRsame)
  have hq0 : fQ (a'-a) = 0 :=
    zero_cast_of_product_and_coprime hqm (a'-a) (bq-u) hbqc (hperm bq hbQ hQRsame)
  have hpt : fP t = 0 := zero_cast_of_torsion_and_coprime hpm t (hpcr.pow_left 2) ht
  have hqt : fQ t = 0 := zero_cast_of_torsion_and_coprime hqm t (hqcr.pow_left 2) ht
  let d := a'-a-t
  have hpd : fP d = 0 := by dsimp only [d]; rw [map_sub,hp0,hpt,sub_self]
  have hqd : fQ d = 0 := by dsimp only [d]; rw [map_sub,hq0,hqt,sub_self]
  have hRd : fr d = 0 := by
    rw [← hrcomp]
    have hd0 : f d = 0 := by dsimp only [d]; rw [map_sub,map_sub,haa',show f a = x from rfl,
      show f t = s from rfl]; abel
    rw [hd0,map_zero]
  have hnD : n ∣ d.val := ((hpcr.pow_left 2).mul_left (hqcr.pow_left 2)).mul_dvd_of_dvd_of_dvd
    ((hpcq.pow 2 2).mul_dvd_of_dvd_of_dvd ((native_cast_zero_iff_dvd hpm d).mp hpd)
      ((native_cast_zero_iff_dvd hqm d).mp hqd)) ((native_cast_zero_iff_dvd hrn d).mp hRd)
  have hd0 : d = 0 := by
    rw [← ZMod.natCast_zmod_val d, ZMod.natCast_eq_zero_iff]
    exact hnD
  have heq : a' = a+t := by
    have hh : a'-(a+t) = 0 := by rw [← sub_sub]; exact hd0
    exact sub_eq_zero.mp hh
  exact heq ▸ (e (x+s)).property

private theorem native_quotient_section_of_unique {m n : ℕ} (hd : m ∣ n)
    (A : Finset (ZMod n))
    (h : ∀ x : ZMod m, ∃! a, a ∈ A ∧ ZMod.castHom hd (ZMod m) a = x) :
    ∃ e : ZMod m ≃ ↥A, ∀ x, ZMod.castHom hd (ZMod m) (e x).val = x := by
  obtain ⟨k,hk⟩ := hd
  subst n
  exact exists_quotientSection_of_unique (m := m) (k := k) A h

private theorem primitive_zero_of_nonzero_period {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (t : ZMod n) (ht : t ≠ 0)
    (h : ∀ a ∈ A, a+t ∈ A) : cyclotomic n ℤ ∣ maskPolynomial A := by
  classical
  let T := fun a : ZMod n => a+t
  have himg : A.image T = A := Finset.eq_of_subset_of_card_le
    (by rintro x hx; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx; exact h a ha)
    (by rw [Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)])
  have hmem (a : ZMod n) : a+t ∈ A ↔ a ∈ A := by
    constructor
    · intro ha
      rw [← himg] at ha
      obtain ⟨x,hx,hxa⟩ := Finset.mem_image.mp ha
      have hx' : x=a := add_right_cancel hxa
      exact hx' ▸ hx
    · exact h a
  have hper (a : ZMod n) : indicator A (a+t) = indicator A a := by
    simp only [indicator_apply,hmem a]
  have hc : character n t (-1) ≠ 1 := by
    intro he
    rw [character_eq_stdAddChar,← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at he
    have hz := ZMod.injective_stdAddChar he
    rw [mul_neg,mul_one,neg_eq_zero] at hz
    exact ht hz
  have hDFT : 𝓕 (indicator A) (-1 : ZMod n) = 0 := by
    by_contra hn
    exact hc ((periodic_iff_fourier_support (indicator A) t).mp hper _ hn)
  rw [dft_indicator,neg_neg] at hDFT
  have hz := (spectral_sum_zero_iff_cyclotomic_order A 1).mp hDFT
  rwa [← Nat.cast_one, ZMod.addOrderOf_coe _ (NeZero.ne n),Nat.gcd_one_right,Nat.div_one] at hz

/-- The largest-singleton balanced order with all pure lows of A zero
and its primitive mode nonzero cannot have a zero singleton mode on B
unless B lies in a proper coordinate plane. -/
theorem balanced_largest_singleton_missing_top_and_partner_singleton_zero_impossible
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hNoPlane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hBR : cyclotomic R ℤ ∣ maskPolynomial B) : False := by
  let n := P^2*Q^2*R
  let m := P*Q*R
  let hm : m ∣ n := ⟨P*Q,by dsimp [m,n]; ring⟩
  let : NeZero m := ⟨(Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos).ne'⟩
  have hPR := (hPQ.trans hQR).ne
  obtain ⟨⟨c,hc⟩,_,_,_,_⟩ := balanced_missing_top_no_plane_forces_mixed_low_modes
    hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hTop hNoPlane
  obtain ⟨e,he⟩ := native_quotient_section_of_unique hm A
    (quotient_unique_balanced_missing_top_of_pure_low_modes
      hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hR0 hTop hNoPlane)
  have hcPQ := (Nat.coprime_primes hP hQ).mpr hPQ.ne
  have hcPR := (Nat.coprime_primes hP hR).mpr hPR
  have hcQR := (Nat.coprime_primes hQ hR).mpr hQR.ne
  let el := (ZMod.chineseRemainder (hcPR.mul_left hcQR)).trans
    ((ZMod.chineseRemainder hcPQ).prodCongr (RingEquiv.refl (ZMod R)))
  let c' : (ZMod P × ZMod Q) × ZMod R := ((c.1,c.2.1),c.2.2)
  let u := (e (el.symm c')).val
  have hu' (a : ZMod n) :
      el (ZMod.castHom hm (ZMod m) a) =
        (((lowTriple P Q R a).1,(lowTriple P Q R a).2.1),(lowTriple P Q R a).2.2) := by
    rw [← ZMod.natCast_zmod_val a,map_natCast,map_natCast]
    simp only [lowTriple,map_natCast]
    rfl
  have hu : lowTriple P Q R u = c := by
    have hh := hu' u
    have hcast : ZMod.castHom hm (ZMod m) u = el.symm c' := he _
    rw [hcast,RingEquiv.apply_symm_apply] at hh
    exact Prod.ext (congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.1.1) hh.symm)
      (Prod.ext (congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.1.2) hh.symm)
        (congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.2) hh.symm))
  have hcross b (hb : b ∈ B) := hc (lowTriple P Q R b) ⟨b,hb,rfl⟩
  obtain ⟨bp,hbp,hpd⟩ := (noPlane_iff_each_residue_not_constant B).mp hNoPlane |>.1 c.1
  obtain ⟨bq,hbq,hqd⟩ := (noPlane_iff_each_residue_not_constant B).mp hNoPlane |>.2.1 c.2.1
  have hpR := ((hcross bp hbp).resolve_left (fun h => hpd h.1)).resolve_left (fun h => hpd h.1) |>.2
  have hqR := ((hcross bq hbq).resolve_left (fun h => hqd h.2)).elim
    (fun h => h.2) (fun h => (hqd h.1).elim)
  have hper := R_period_of_full_noncentral_layers hP hQ hR hPQ.ne hPR hQR.ne A B h hm e he
    u bp bq hbp hbq (by rw [hu]; exact hpd) (by rw [hu]; exact hqd)
    (by rw [hu]; exact hpR) (by rw [hu]; exact hqR) (by
      intro b hbP hbQ hbR
      rw [hu] at hbP hbQ hbR
      exact balanced_cross_singleton_zero_fills_noncentral_layers hP hQ hR
        hPQ.ne hPR hQR.ne B (h.1.trans hs) hBR c hcross b hbP hbQ hbR)
  let t : ZMod n := (n/R : ℕ)
  have ht : addOrderOf t = R := addOrderOf_cast_cofactor (Nat.dvd_mul_left R (P^2*Q^2))
  have htn : t ≠ 0 := by
    intro hz
    rw [hz,addOrderOf_zero] at ht
    exact hR.ne_one ht.symm
  have ht0 : R • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  exact hTop (primitive_zero_of_nonzero_period A t htn (fun a ha => hper a ha t ht0))

/-- Bilateral tiling in the ordered balanced, primitive-nonzero all-low
signature. Both choices of the partner's singleton mode now lead to a
proper coordinate plane; no common-complement assumption is needed. -/
theorem tiles_both_ordered_odd_balanced_missing_top_and_all_pure_lows
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hPsmall : ∀ S : Finset (ZMod (P*Q^2*R)), S.Nonempty → Spectral _ S → Tiles _ S)
    (hQsmall : ∀ S : Finset (ZMod (P^2*Q*R)), S.Nonempty → Spectral _ S → Tiles _ S)
    (hRsmall : ∀ S : Finset (ZMod (P^2*Q^2)), S.Nonempty → Spectral _ S → Tiles _ S) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  by_cases hx : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))
  · exfalso
    by_cases hB0 : cyclotomic R ℤ ∣ maskPolynomial B
    · exact balanced_largest_singleton_missing_top_and_partner_singleton_zero_impossible
        hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hR0 hTop hx hB0
    · exact balanced_missing_top_pure_lows_incompatible_with_missing_partner_singleton
        hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hR0 hTop hx hB0
  · have hA : A.Nonempty := Finset.card_pos.mp
      (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
    exact tiles_both_of_one_low_plane hP hQ hR A B hA h hx hPsmall hQsmall hRsmall

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_cross_singleton_zero_fills_noncentral_layers
#print axioms FugledeP2Q2R.dft_anchored_profile_of_modulus_eq
#print axioms FugledeP2Q2R.anchored_profile_periodic_from_full_noncentral_layers
#print axioms FugledeP2Q2R.R_period_of_full_noncentral_layers
#print axioms FugledeP2Q2R.balanced_largest_singleton_missing_top_and_partner_singleton_zero_impossible
#print axioms FugledeP2Q2R.tiles_both_ordered_odd_balanced_missing_top_and_all_pure_lows
