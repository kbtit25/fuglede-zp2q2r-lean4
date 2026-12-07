module

public import SpectrumDigits
public import CycleArrays
public import SpectralCellRectangles
public import SwappedPrimeCoordinates
public import CyclicDigits
public import BalancedForceQRWeighted
import all BalancedForceQRWeighted
import all SpectralCellRectangles

/-! Pure signature rigidity for two genuine tiles sharing a spectrum
in the product of two squared primes. -/

public section
open Polynomial
open scoped BigOperators ZMod
namespace FugledeP2Q2R

private theorem pureSignature_factorization {p q i j : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p ≠ q) :
    (p^i*q^j).factorization p = i := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_pow, hq.factorization, Finsupp.smul_apply]
  simp [hpq]

private theorem pureSignature_card_of_tile {n p : ℕ} [NeZero n] (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (ht : Tiles n A) :
    (primaryLevels p A).card = A.card.factorization p := by
  obtain ⟨T,hT⟩ := ht
  exact (tiles_primaryLevels_exact hp A T hT).2.2.1

private theorem pureSignature_levels_of_fixed_exponent {n p d : ℕ} [NeZero n]
    (hp : Nat.Prime p) (A D : Finset (ZMod n))
    (hA : Tiles n A) (hD : Tiles n D) (hcard : A.card = D.card)
    (hpow : n.factorization p = d)
    (hfix : A.card.factorization p = 0 ∨ A.card.factorization p = d) :
    primaryLevels p A = primaryLevels p D := by
  have ha := pureSignature_card_of_tile hp A hA
  have hd := pureSignature_card_of_tile hp D hD
  rw [← hcard] at hd
  rcases hfix with hz | hh
  · rw [hz] at ha hd
    rw [Finset.card_eq_zero.mp ha,Finset.card_eq_zero.mp hd]
  · have he (S : Finset (ZMod n)) (hS : (primaryLevels p S).card = A.card.factorization p) :
        primaryLevels p S = Finset.range d := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        exact Finset.mem_range.mpr (hpow ▸ ((mem_primaryLevels S).mp hi).1)
      · rw [Finset.card_range,hS,hh]
    rw [he A ha,he D hd]

private theorem pureSignature_levels_of_common_mode {n p i : ℕ} [NeZero n]
    (hp : Nat.Prime p) (A D : Finset (ZMod n))
    (hA : Tiles n A) (hD : Tiles n D) (hcard : A.card = D.card)
    (hOne : A.card.factorization p = 1) (hi : i < n.factorization p)
    (ha : cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial A)
    (hd : cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial D) :
    primaryLevels p A = primaryLevels p D := by
  have h1 := pureSignature_card_of_tile hp A hA
  have h2 := pureSignature_card_of_tile hp D hD
  rw [hOne] at h1
  rw [← hcard,hOne] at h2
  have hs (S : Finset (ZMod n)) (hc : (primaryLevels p S).card = 1)
      (hm : cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial S) : primaryLevels p S = {i} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr ((mem_primaryLevels S).mpr ⟨hi,hm⟩)
    · rw [hc,Finset.card_singleton]
  rw [hs A h1 ha,hs D h2 hd]

private theorem pureSignature_order_sq {p : ℕ} (hp : Nat.Prime p) {a : ZMod (p^2)}
    (ha : a ≠ 0) : addOrderOf a = p ∨ addOrderOf a = p^2 := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (p^2) • a = 0 by
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  interval_cases j
  · exact (ha (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using he))).elim
  · exact Or.inl (by simpa using he)
  · exact Or.inr he

private theorem pureSignature_large_same_fiber {α β : Type*} [Fintype β]
    (B : Finset α) (f : α → β) (h : Fintype.card β < B.card) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ f x = f y := by
  classical
  by_contra! hno
  have hi : Set.InjOn f (B : Set α) :=
    fun x hx y hy he => by
      by_contra hh
      exact (hno x hx y hy hh) he
  have hc := (Finset.card_image_of_injOn hi) ▸ (Finset.card_le_univ (B.image f))
  exact h.not_ge hc

/-- Exceeding the size of a square-coordinate quotient forces a common
pure zero in the other prime; both masks have the same actual spectrum. -/
theorem twoSquares_common_q_mode_of_large {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A D B : Finset (ZMod (p^2*q^2))) (hA : IsSpectrum _ A B) (hD : IsSpectrum _ D B)
    (hbig : p^2 < B.card) :
    ∃ i < 2, (cyclotomic (q^(i+1)) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (q^(i+1)) ℤ ∣ maskPolynomial D) := by
  let e := ZMod.chineseRemainder (Nat.coprime_pow_primes 2 2 hp hq hpq)
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨x,hx,y,hy,hxy,he⟩ := pureSignature_large_same_fiber B
    (fun x => (e x).1) (by simpa only [ZMod.card] using hbig)
  have hyq : (e (x-y)).2 ≠ 0 := by
    rw [map_sub]
    change (e x).2 - (e y).2 ≠ 0
    exact sub_ne_zero.mpr (fun hc => hxy (e.injective (Prod.ext he hc)))
  have horder : addOrderOf (x-y) = addOrderOf (e (x-y)).2 := by
    rw [← AddEquiv.addOrderOf_eq e.toAddEquiv (x-y),Prod.addOrderOf]
    change Nat.lcm (addOrderOf (e (x-y)).1) (addOrderOf (e (x-y)).2) = _
    have h0 : (e (x-y)).1 = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
    rw [h0,addOrderOf_zero,Nat.lcm_one_left]
  have ha := isSpectrum_difference_forces_cyclotomic A B hA x hx y hy hxy
  have hd := isSpectrum_difference_forces_cyclotomic D B hD x hx y hy hxy
  rcases pureSignature_order_sq hq hyq with hz | hz
  · exact ⟨0,by decide, by simpa only [horder,hz,zero_add,pow_one] using ha,
      by simpa only [horder,hz,zero_add,pow_one] using hd⟩
  · exact ⟨1,by decide, by simpa only [horder,hz] using ha,
      by simpa only [horder,hz] using hd⟩

/-- All divisor cases without an unsaturated (p)- or (q)-mode are
immediate from primary allocation. If exactly one mode is unsaturated
at size (p^2q) or (pq^2), a common pure difference fixes it. -/
theorem twoSquares_common_signature_saturated {p q i j : ℕ} [NeZero (p^2*q^2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hi : i ≤ 2) (hj : j ≤ 2) (hsat : i = 2 ∨ j = 2 ∨ (i = 0 ∧ j = 0))
    (A D B : Finset (ZMod (p^2*q^2))) (hA : IsSpectrum _ A B) (hD : IsSpectrum _ D B)
    (ta : Tiles _ A) (td : Tiles _ D) (hs : B.card = p^i*q^j) :
    primaryLevels p A = primaryLevels p D ∧ primaryLevels q A = primaryLevels q D := by
  have hab := hA.1.symm.trans hD.1
  have ha : A.card.factorization p = i := by
    rw [← hA.1,hs]; exact pureSignature_factorization hp hq hpq
  have hb : A.card.factorization q = j := by
    rw [← hA.1,hs,mul_comm]; exact pureSignature_factorization hq hp hpq.symm
  have hnp : (p^2*q^2).factorization p = 2 := pureSignature_factorization hp hq hpq
  have hnq : (p^2*q^2).factorization q = 2 := by rw [mul_comm]; exact pureSignature_factorization hq hp hpq.symm
  constructor
  · by_cases h : i = 1
    · have hJ : j = 2 := by omega
      have hbig : q^2 < B.card := by
        rw [hs,h,hJ,pow_one]; conv_lhs => rw [← one_mul (q^2)]
        exact Nat.mul_lt_mul_of_pos_right hp.one_lt (pow_pos hq.pos _)
      let e : p^2*q^2 = q^2*p^2 := mul_comm _ _
      let : NeZero (q^2*p^2) := ⟨e ▸ NeZero.ne (p^2*q^2)⟩
      obtain ⟨k,hk,hma,hmd⟩ := twoSquares_common_q_mode_of_large hq hp hpq.symm
        (transportCyclicSet e A) (transportCyclicSet e D) (transportCyclicSet e B)
        ((transportCyclicSet_spectrum e A B).mpr hA) ((transportCyclicSet_spectrum e D B).mpr hD)
        (by rwa [transportCyclicSet_card])
      rw [transportCyclicSet_mask] at hma hmd
      exact pureSignature_levels_of_common_mode hp A D ta td hab (ha.trans h)
        (hnp.symm ▸ hk) hma hmd
    · exact pureSignature_levels_of_fixed_exponent hp A D ta td hab hnp (by omega)
  · by_cases h : j = 1
    · have hI : i = 2 := by omega
      have hbig : p^2 < B.card := by
        rw [hs,h,hI,pow_one]; conv_lhs => rw [← mul_one (p^2)]
        exact Nat.mul_lt_mul_of_pos_left hq.one_lt (pow_pos hp.pos _)
      obtain ⟨k,hk,hma,hmd⟩ := twoSquares_common_q_mode_of_large hp hq hpq A D B hA hD hbig
      exact pureSignature_levels_of_common_mode hq A D ta td hab (hb.trans h)
        (hnq.symm ▸ hk) hma hmd
    · exact pureSignature_levels_of_fixed_exponent hq A D ta td hab hnq (by omega)

private theorem pureSignature_pow_not_dvd {p q i j : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p ≠ q) (hij : j < i) :
    ¬ p^i ∣ p^j*q := by
  intro hd
  have h := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)).mp hd
  rw [← pow_one q] at h
  rw [pureSignature_factorization hp hq hpq] at h
  exact hij.not_ge h

/-- If all nonzero differences in a square coordinate have a fixed
positive prime-power order, that coordinate can support at most q points.
For order q they stay in one low class; for order q² the low digits differ. -/
theorem twoSquares_fixed_coordinate_order_card_le {α : Type*} {q j : ℕ}
    (hq : Nat.Prime q) (hj : j < 2) (B : Finset α)
    (f : α → ZMod (q*q))
    (h : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → addOrderOf (f x-f y) = q^(j+1)) :
    B.card ≤ q := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let g := ZMod.castHom (Nat.dvd_mul_right q q) (ZMod q)
  interval_cases j
  · let E := cyclicDigits q q
    have hi : Set.InjOn (fun x => (E (f x)).2) (B : Set α) := by
      intro x hx y hy hxy
      by_contra hn
      have ho : addOrderOf (f x-f y) = q := by simpa using h x hx y hy hn
      have hc : g (f x) = g (f y) := by
        have hz := primeSquare_cast_eq_zero_of_small_order (x := f x-f y) (by rw [ho])
        change g (f x-f y) = 0 at hz
        rw [map_sub] at hz
        exact sub_eq_zero.mp hz
      have he : E (f x) = E (f y) :=
        Prod.ext (by simpa [E,g,cyclicDigits_fst] using hc) hxy
      have hfx := E.injective he
      rw [hfx,sub_self,addOrderOf_zero] at ho
      exact hq.ne_one ho.symm
    have hcard := Finset.card_le_univ (B.image (fun x => (E (f x)).2))
    rwa [Finset.card_image_of_injOn hi,Fintype.card_fin] at hcard
  · have hi : Set.InjOn (g ∘ f) (B : Set α) := by
      intro x hx y hy hxy
      by_contra hn
      change g (f x) = g (f y) at hxy
      have he : g (f x-f y) = 0 := by rw [map_sub,hxy,sub_self]
      have hh := addOrderOf_dvd_right_factor_of_cast_eq_zero (f x-f y) he
      have ho : addOrderOf (f x-f y) = q^2 := by simpa using h x hx y hy hn
      rw [ho] at hh
      have hle := Nat.le_of_dvd hq.pos hh
      have hgt := Nat.mul_lt_mul_of_pos_left hq.one_lt hq.pos
      rw [mul_one,← pow_two] at hgt
      exact hgt.not_ge hle
    have hcard := Finset.card_le_univ (B.image (g ∘ f))
    rwa [Finset.card_image_of_injOn hi,ZMod.card] at hcard

private theorem signature_order_if_avoids_primes {p q i j : ℕ}
    [NeZero ((p^i*p)*(q^j*q))]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (a : ZMod ((p^i*p)*(q^j*q)))
    (hpa : ¬p ∣ a.val) (hqa : ¬q ∣ a.val) : addOrderOf a = (p^i*p)*(q^j*q) := by
  have hc := ((hp.coprime_iff_not_dvd.mpr hpa).pow_left i).mul_left
    (hp.coprime_iff_not_dvd.mpr hpa)
  have hd := ((hq.coprime_iff_not_dvd.mpr hqa).pow_left j).mul_left
    (hq.coprime_iff_not_dvd.mpr hqa)
  have h := hc.mul_left hd
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne _), h.gcd_eq_one, Nat.div_one]

private theorem signature_rect_of_top_weighted {p q i j : ℕ}
    [NeZero ((p^i*p)*(q^j*q))]
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (F : ZMod ((p^i*p)*(q^j*q)) → ℂ)
    (hF : ∀ a, addOrderOf a = (p^i*p)*(q^j*q) → 𝓕 F a = 0)
    (s t : ZMod ((p^i*p)*(q^j*q))) (hs : p • s = 0) (ht : q • t = 0) :
    ∀ x, F (x+s+t)+F x = F (x+s)+F (x+t) := by
  apply rectangle_identity_of_separated_support
  intro a ha
  by_cases hpa : p ∣ a.val
  · exact Or.inl (character_eq_one_of_nsmul_zero_and_dvd s a hs hpa)
  by_cases hqa : q ∣ a.val
  · exact Or.inr (character_eq_one_of_nsmul_zero_and_dvd t a ht hqa)
  exact (ha (hF a (signature_order_if_avoids_primes hp hq a hpa hqa))).elim

private theorem signature_shift_kills {a p : ℕ} [NeZero (a*p)]
    (x y : ZMod (a*p)) (h : ZMod.castHom (Nat.dvd_mul_right a p) (ZMod a) x =
      ZMod.castHom (Nat.dvd_mul_right a p) (ZMod a) y) : p • (x-y) = 0 := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  apply addOrderOf_dvd_right_factor_of_cast_eq_zero
  rw [map_sub,h,sub_self]

private theorem signature_pure_of_weighted_torsion_period
    {p a b k : ℕ} [NeZero (a*p*b)] [NeZero k] [NeZero (a*p*b*k)]
    (hp : Nat.Prime p)
    (e : ZMod (a*p*b) ≃+* ZMod (a*p) × ZMod b)
    (hc : p.Coprime b) (ha : a ≠ 0)
    (C : Finset (ZMod (a*p*b*k)))
    (hper : ∀ x : ZMod (a*p*b), residueCount (Nat.dvd_mul_right (a*p*b) k) C
      (x+e.symm (((a : ℕ) : ZMod (a*p)),0)) = residueCount (Nat.dvd_mul_right (a*p*b) k) C x) :
    cyclotomic (a*p) ℤ ∣ maskPolynomial C := by
  let m := a*p*b
  let F (x : ZMod m) : ℂ := residueCount (Nat.dvd_mul_right m k) C x
  let t : ZMod m := e.symm ((a : ZMod (a*p)),0)
  let w : ZMod m := b
  have ho : addOrderOf w = a*p := by
    have d : a*p ∣ m := Nat.dvd_mul_right _ _
    have h : m / (a*p) = b := Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) hp.pos)
    simpa only [h,w] using addOrderOf_cast_cofactor d
  have hchar : character m t w ≠ 1 := by
    intro h
    rw [character_eq_stdAddChar,← (ZMod.stdAddChar (N := m)).map_zero_eq_one] at h
    have he := congrArg e (ZMod.injective_stdAddChar h)
    rw [map_mul,map_zero,show e t = ((a : ZMod (a*p)),0) from e.apply_symm_apply _,map_natCast] at he
    have hp0 := congrArg Prod.fst he
    change (a : ZMod (a*p)) * b = 0 at hp0
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at hp0
    exact (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha) hp0)
  have hz : 𝓕 F w = 0 := by
    by_contra hn
    exact hchar ((periodic_iff_fourier_support F t).mp (fun x => congrArg (fun i : ℕ => (i : ℂ)) (hper x)) w hn)
  change 𝓕 (fun x : ZMod (m) => (residueCount (Nat.dvd_mul_right m k) C x : ℂ)) w = 0 at hz
  rw [qrResidueDFT,spectral_sum_zero_iff_cyclotomic_order,scaledPoint_addOrder,addOrderOf_neg,ho] at hz
  exact hz

private theorem signature_pure_of_weighted_torsion_period_right
    {p a b k : ℕ} [NeZero (b*(a*p))] [NeZero k] [NeZero (b*(a*p)*k)]
    (hp : Nat.Prime p)
    (e : ZMod (b*(a*p)) ≃+* ZMod b × ZMod (a*p))
    (hc : p.Coprime b) (ha : a ≠ 0)
    (C : Finset (ZMod (b*(a*p)*k)))
    (hper : ∀ x : ZMod (b*(a*p)), residueCount (Nat.dvd_mul_right (b*(a*p)) k) C
      (x+e.symm (0,((a : ℕ) : ZMod (a*p)))) = residueCount (Nat.dvd_mul_right (b*(a*p)) k) C x) :
    cyclotomic (a*p) ℤ ∣ maskPolynomial C := by
  let m := b*(a*p)
  let F (x : ZMod m) : ℂ := residueCount (Nat.dvd_mul_right m k) C x
  let t : ZMod m := e.symm (0,(a : ZMod (a*p)))
  let w : ZMod m := b
  have ho : addOrderOf w = a*p := by
    have d : a*p ∣ m := Nat.dvd_mul_left _ _
    have h : m / (a*p) = b := Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) hp.pos)
    simpa only [h,w] using addOrderOf_cast_cofactor d
  have hchar : character m t w ≠ 1 := by
    intro h
    rw [character_eq_stdAddChar,← (ZMod.stdAddChar (N := m)).map_zero_eq_one] at h
    have he := congrArg e (ZMod.injective_stdAddChar h)
    rw [map_mul,map_zero,show e t = (0,(a : ZMod (a*p))) from e.apply_symm_apply _,map_natCast] at he
    have hp0 := congrArg Prod.snd he
    change (a : ZMod (a*p)) * b = 0 at hp0
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at hp0
    exact (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha) hp0)
  have hz : 𝓕 F w = 0 := by
    by_contra hn
    exact hchar ((periodic_iff_fourier_support F t).mp (fun x => congrArg (fun i : ℕ => (i : ℂ)) (hper x)) w hn)
  change 𝓕 (fun x : ZMod (m) => (residueCount (Nat.dvd_mul_right m k) C x : ℂ)) w = 0 at hz
  rw [qrResidueDFT,spectral_sum_zero_iff_cyclotomic_order,scaledPoint_addOrder,addOrderOf_neg,ho] at hz
  exact hz

private theorem signature_sum_grid_weights {p q : ℕ}
    {U : Type*} [Fintype U] (a : U → Fin p → ℕ) (b : U → Fin q → ℕ) :
    (∑ u, ∑ i, ∑ j, (a u i+b u j)) = q*(∑ u, ∑ i, a u i)+p*(∑ u, ∑ j, b u j) := by
  classical
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum]
  rfl

private theorem signature_zero_grid_coeffs {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℕ) (ha : (∑ u, ∑ v, a u v) = 0) : ∀ u v, a u v = 0 := by
  classical
  intro u v
  exact Nat.eq_zero_of_le_zero (ha ▸ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, a x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))))

/-- At total mass p, q, or pq a mixed zero in a two-prime cyclic
quotient leaves only one kind of prime cycle. Unlike binary
parallel-lines arguments, this statement allows all multiplicities
caused by projection from the ambient group. -/
theorem twoSquares_tiny_mass_mixed_zero_pure {n p q i j : ℕ} [NeZero n]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A : Finset (ZMod n)) (hd : (p^i*p)*(q^j*q) ∣ n)
    (hmix : cyclotomic ((p^i*p)*(q^j*q)) ℤ ∣ maskPolynomial A) :
    (A.card = p → cyclotomic (p^i*p) ℤ ∣ maskPolynomial A) ∧
    (A.card = q → cyclotomic (q^j*q) ℤ ∣ maskPolynomial A) ∧
    (A.card = p*q → (cyclotomic (p^i*p) ℤ ∣ maskPolynomial A) ∨
      (cyclotomic (q^j*q) ℤ ∣ maskPolynomial A)) := by
  classical
  obtain ⟨k,rfl⟩ := hd
  let a := p^i
  let b := q^j
  let m := (a*p)*(b*q)
  let : NeZero a := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero b := ⟨pow_ne_zero _ hq.ne_zero⟩
  let : NeZero (a*p) := ⟨mul_ne_zero (NeZero.ne a) hp.ne_zero⟩
  let : NeZero (b*q) := ⟨mul_ne_zero (NeZero.ne b) hq.ne_zero⟩
  let : NeZero m := ⟨mul_ne_zero (NeZero.ne (a*p)) (NeZero.ne (b*q))⟩
  let : NeZero k := ⟨fun hk => (NeZero.ne (m*k)) (by simp [hk])⟩
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  let e : ZMod m ≃+* ZMod (a*p) × ZMod (b*q) :=
    ZMod.chineseRemainder (by simpa only [a,b,pow_succ] using Nat.coprime_pow_primes (i+1) (j+1) hp hq hpq)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let dp := cyclicDigits a p
  let dq := cyclicDigits b q
  let W : ZMod m → ℕ := residueCount (Nat.dvd_mul_right m k) A
  let G (u : ZMod a × ZMod b) (x : Fin p) (y : Fin q) :=
    e.symm (dp.symm (u.1,x),dq.symm (u.2,y))
  let f (u : ZMod a × ZMod b) (x : Fin p) (y : Fin q) := W (G u x y)
  have hw : ∀ x : ZMod m, addOrderOf x = m → 𝓕 (fun z => (W z : ℂ)) x = 0 := by
    intro x hx
    change 𝓕 (fun z : ZMod m => (residueCount (Nat.dvd_mul_right m k) A z : ℂ)) x = 0
    rw [qrResidueDFT,spectral_sum_zero_iff_cyclotomic_order,scaledPoint_addOrder,addOrderOf_neg,hx]
    exact hmix
  have hrect (u : ZMod a × ZMod b) (x x' : Fin p) (y y' : Fin q) :
      f u x y + f u x' y' = f u x y' + f u x' y := by
    let dx := dp.symm (u.1,x) - dp.symm (u.1,x')
    let dy := dq.symm (u.2,y) - dq.symm (u.2,y')
    let s := e.symm (dx,0)
    let t := e.symm (0,dy)
    have hdx : p • dx = 0 := by
      apply signature_shift_kills
      rw [← cyclicDigits_fst,← cyclicDigits_fst]
      change (dp (dp.symm (u.1,x))).1 = (dp (dp.symm (u.1,x'))).1
      rw [dp.apply_symm_apply,dp.apply_symm_apply]
    have hdy : q • dy = 0 := by
      apply signature_shift_kills
      rw [← cyclicDigits_fst,← cyclicDigits_fst]
      change (dq (dq.symm (u.2,y))).1 = (dq (dq.symm (u.2,y'))).1
      rw [dq.apply_symm_apply,dq.apply_symm_apply]
    have hs : p • s = 0 := e.injective (by
      rw [map_nsmul,map_zero,show e s = (dx,0) from e.apply_symm_apply _]
      exact Prod.ext hdx (nsmul_zero _))
    have ht : q • t = 0 := e.injective (by
      rw [map_nsmul,map_zero,show e t = (0,dy) from e.apply_symm_apply _]
      exact Prod.ext (nsmul_zero _) hdy)
    have h1 : G u x' y' + s = G u x y' := e.injective (by
      simp only [G,s,map_add,e.apply_symm_apply,dx]
      exact Prod.ext (by change _ + (_-_) = _; abel) (by exact add_zero _))
    have h2 (v : Fin p) : G u v y' + t = G u v y := e.injective (by
      simp only [G,t,map_add,e.apply_symm_apply,dy]
      exact Prod.ext (by exact add_zero _) (by change _ + (_-_) = _; abel))
    have hh := signature_rect_of_top_weighted hp hq _ hw s t hs ht (G u x' y')
    rw [h1,h2,h2] at hh
    change ((f u x y : ℕ) : ℂ) + (f u x' y' : ℕ) =
      (f u x y' : ℕ) + (f u x' y : ℕ) at hh
    exact_mod_cast hh
  let : Nonempty (Fin p) := ⟨⟨0,hp.pos⟩⟩
  let : Nonempty (Fin q) := ⟨⟨0,hq.pos⟩⟩
  have hh (u : ZMod a × ZMod b) := nonnegative_rectangle_decompose (f u) (hrect u)
  choose c d hcd using hh
  let C := ∑ u, ∑ x, c u x
  let D := ∑ u, ∑ y, d u y
  have hsum : A.card = q*C + p*D := by
    let E := (e.toEquiv.trans (dp.prodCongr dq)).trans
      (Equiv.prodProdProdComm (ZMod a) (Fin p) (ZMod b) (Fin q))
    calc
      A.card = ∑ w, W w := Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = ∑ z : (ZMod a × ZMod b) × Fin p × Fin q, f z.1 z.2.1 z.2.2 :=
        Fintype.sum_equiv E _ _ (fun x => by
          change W x = W (G (E x).1 (E x).2.1 (E x).2.2)
          congr 1
          exact (E.symm_apply_apply x).symm)
      _ = ∑ u, ∑ x, ∑ y, f u x y := by simp only [Fintype.sum_prod_type]
      _ = q*C+p*D := by simp only [hcd,C,D,signature_sum_grid_weights]
  have hpure (hz : C = 0) : cyclotomic (a*p) ℤ ∣ maskPolynomial A := by
    have hzero := signature_zero_grid_coeffs c hz
    apply signature_pure_of_weighted_torsion_period hp e (hc.pow_right j |>.mul_right hc) (NeZero.ne a) A
    intro w
    let w' := w+e.symm ((a : ZMod (a*p)),0)
    let u : ZMod a × ZMod b := ((dp (e w).1).1,(dq (e w).2).1)
    have he2 : (e w').2 = (e w).2 := by
      simp only [w',map_add,e.apply_symm_apply,Prod.snd_add,add_zero]
    have he1 : (dp (e w').1).1 = (dp (e w).1).1 := by
      dsimp only [dp,w']
      rw [cyclicDigits_fst,cyclicDigits_fst,map_add,e.apply_symm_apply]
      change ZMod.castHom _ (ZMod a) ((e w).1 + (a : ZMod (a*p))) = _
      rw [map_add,map_natCast,ZMod.natCast_self,add_zero]
    change W w' = W w
    calc
      W w' = f u (dp (e w').1).2 (dq (e w).2).2 := by
        simp only [f,G,u,← he1,← he2,Prod.eta,dp.symm_apply_apply,dq.symm_apply_apply,e.symm_apply_apply]
      _ = f u (dp (e w).1).2 (dq (e w).2).2 := by rw [hcd,hcd,hzero,hzero]
      _ = W w := by simp only [f,G,u,Prod.eta,dp.symm_apply_apply,dq.symm_apply_apply,e.symm_apply_apply]
  have qpure (hz : D = 0) : cyclotomic (b*q) ℤ ∣ maskPolynomial A := by
    have hzero := signature_zero_grid_coeffs d hz
    apply signature_pure_of_weighted_torsion_period_right hq e
      ((hc.symm.pow_right i).mul_right hc.symm) (NeZero.ne b) A
    intro w
    let w' := w+e.symm (0,(b : ZMod (b*q)))
    let u : ZMod a × ZMod b := ((dp (e w).1).1,(dq (e w).2).1)
    have he1 : (e w').1 = (e w).1 := by
      simp only [w',map_add,e.apply_symm_apply,Prod.fst_add,add_zero]
    have he2 : (dq (e w').2).1 = (dq (e w).2).1 := by
      dsimp only [dq,w']
      rw [cyclicDigits_fst,cyclicDigits_fst,map_add,e.apply_symm_apply]
      change ZMod.castHom _ (ZMod b) ((e w).2 + (b : ZMod (b*q))) = _
      rw [map_add,map_natCast,ZMod.natCast_self,add_zero]
    change W w' = W w
    calc
      W w' = f u (dp (e w).1).2 (dq (e w').2).2 := by
        simp only [f,G,u,← he1,← he2,Prod.eta,dp.symm_apply_apply,dq.symm_apply_apply,e.symm_apply_apply]
      _ = f u (dp (e w).1).2 (dq (e w).2).2 := by rw [hcd,hcd,hzero,hzero]
      _ = W w := by simp only [f,G,u,Prod.eta,dp.symm_apply_apply,dq.symm_apply_apply,e.symm_apply_apply]
  have hpc (hs : p ∣ A.card) : p ∣ C := by
    rw [hsum] at hs
    have he : p ∣ q*C := (Nat.dvd_add_iff_left (Nat.dvd_mul_right p D)).mpr hs
    exact hc.dvd_of_dvd_mul_left he
  have hqd (hs : q ∣ A.card) : q ∣ D := by
    rw [hsum] at hs
    have he : q ∣ p*D := (Nat.dvd_add_iff_right (Nat.dvd_mul_right q C)).mpr hs
    exact hc.symm.dvd_of_dvd_mul_left he
  refine ⟨fun hs => hpure ?_,fun hs => qpure ?_,fun hs => ?_⟩
  · by_contra hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hpc (by rw [hs]))
    have h₁ := Nat.mul_le_mul_left q hle
    have h₂ := Nat.mul_lt_mul_of_pos_right hq.one_lt hp.pos
    rw [one_mul] at h₂
    omega
  · by_contra hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hqd (by rw [hs]))
    have h₁ := Nat.mul_le_mul_left p hle
    have h₂ := Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
    rw [one_mul] at h₂
    omega
  · by_cases hz : C = 0
    · exact Or.inl (hpure hz)
    · apply Or.inr
      apply qpure
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (hpc (by rw [hs]; exact Nat.dvd_mul_right p q))
      have h₁ := Nat.mul_le_mul_left q hle
      rw [mul_comm q p] at h₁
      have hzero : p*D = 0 := by omega
      exact (Nat.mul_eq_zero.mp hzero).resolve_left hp.ne_zero

private theorem signature_component_pow_order {p : ℕ} (hp : Nat.Prime p) (x : ZMod (p^2)) :
    ∃ i ≤ 2, addOrderOf x = p^i :=
  (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))

private theorem signature_same_mode_index {n p i j : ℕ} [NeZero n] (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (ta : Tiles n A)
    (hs : A.card.factorization p = 1) (hi : i < n.factorization p) (hj : j < n.factorization p)
    (ha : cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial A)
    (hb : cyclotomic (p^(j+1)) ℤ ∣ maskPolynomial A) : i = j := by
  have hc := (pureSignature_card_of_tile hp A ta).trans hs
  exact Finset.card_le_one.mp (le_of_eq hc)
    i ((mem_primaryLevels A).mpr ⟨hi,ha⟩) j ((mem_primaryLevels A).mpr ⟨hj,hb⟩)

private theorem signature_product_power_dvd {p q i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) :
    p^i*q^j ∣ p^2*q^2 :=
  Nat.mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj)

private theorem signature_crt_order {p q i j : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p ≠ q) (e : ZMod (p^2*q^2) ≃+* ZMod (p^2) × ZMod (q^2))
    (x : ZMod (p^2*q^2))
    (h₁ : addOrderOf (e x).1 = p^i) (h₂ : addOrderOf (e x).2 = q^j) :
    addOrderOf x = p^i*q^j := by
  rw [← AddEquiv.addOrderOf_eq e.toAddEquiv x,Prod.addOrderOf]
  change Nat.lcm (addOrderOf (e x).1) (addOrderOf (e x).2) = _
  rw [h₁,h₂,(Nat.coprime_pow_primes i j hp hq hpq).lcm_eq_mul]

private theorem signature_mixed_gives_p_at_prime_size {p q i j : ℕ} [NeZero (p^2*q^2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A : Finset (ZMod (p^2*q^2))) (hs : A.card = p) (hi : i < 2) (hj : j < 2)
    (hm : cyclotomic (p^(i+1)*q^(j+1)) ℤ ∣ maskPolynomial A) :
    cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial A := by
  simpa only [pow_succ] using (twoSquares_tiny_mass_mixed_zero_pure (i := i) (j := j) hp hq hpq A
    (by simpa only [pow_succ] using (signature_product_power_dvd (p := p) (q := q)
      (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj)))
    (by simpa only [pow_succ] using hm)).1 hs

/-- A common spectrum of prime size forces the sole unsaturated
prime-power level. Mixed differences use the projected cycle result. -/
theorem twoSquares_common_signature_at_prime_size {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A D B : Finset (ZMod (p^2*q^2)))
    (hA : IsSpectrum _ A B) (hD : IsSpectrum _ D B)
    (ta : Tiles _ A) (td : Tiles _ D) (hs : B.card = p) :
    primaryLevels p A = primaryLevels p D ∧ primaryLevels q A = primaryLevels q D := by
  have hac : A.card = p := hA.1.symm.trans hs
  have hdc : D.card = p := hD.1.symm.trans hs
  have hab := hA.1.symm.trans hD.1
  have hnp : (p^2*q^2).factorization p = 2 := pureSignature_factorization hp hq hpq
  have hnq : (p^2*q^2).factorization q = 2 := by rw [mul_comm]; exact pureSignature_factorization hq hp hpq.symm
  have ha : A.card.factorization p = 1 := by rw [hac]; exact hp.factorization_self
  have hb : A.card.factorization q = 0 := by
    rw [hac,hp.factorization]
    simp [hpq]
  refine ⟨?_,pureSignature_levels_of_fixed_exponent hq A D ta td hab hnq (Or.inl hb)⟩
  let e := ZMod.chineseRemainder (Nat.coprime_pow_primes 2 2 hp hq hpq)
  let g : ZMod (p^2*q^2) → Unit := fun _ => ()
  obtain ⟨x,hx,y,hy,hxy,_⟩ := pureSignature_large_same_fiber B g (by simpa [g,hs] using hp.one_lt)
  obtain ⟨i,hi,hio⟩ := signature_component_pow_order hp (e (x-y)).1
  obtain ⟨j,hj,hjo⟩ := signature_component_pow_order hq (e (x-y)).2
  have ho := signature_crt_order hp hq hpq e (x-y) hio hjo
  have hma := isSpectrum_difference_forces_cyclotomic A B hA x hx y hy hxy
  have hmd := isSpectrum_difference_forces_cyclotomic D B hD x hx y hy hxy
  rw [ho] at hma hmd
  have hin : i ≠ 0 := by
    intro hi0
    have hjn : j ≠ 0 := by
      intro hj0
      simp [hi0,hj0,AddMonoid.addOrderOf_eq_one_iff,sub_eq_zero] at ho
      exact hxy ho
    cases j with
    | zero => exact hjn rfl
    | succ j =>
      rw [hi0,pow_zero,one_mul] at hma
      have hd := prime_dvd_card_of_pure_cyclotomic_mode hq A hma
      rw [hac] at hd
      exact (hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr hpq.symm)) hd
  cases i with
  | zero => exact (hin rfl).elim
  | succ i =>
    have hil : i < 2 := Nat.lt_of_succ_le hi
    apply pureSignature_levels_of_common_mode hp A D ta td hab ha (hnp.symm ▸ hil)
    · cases j with
      | zero => simpa only [pow_zero,mul_one] using hma
      | succ j => exact signature_mixed_gives_p_at_prime_size hp hq hpq A hac hil (Nat.lt_of_succ_le hj) hma
    · cases j with
      | zero => simpa only [pow_zero,mul_one] using hmd
      | succ j => exact signature_mixed_gives_p_at_prime_size hp hq hpq D hdc hil (Nat.lt_of_succ_le hj) hmd

private theorem signature_mixed_at_pq {p q i j : ℕ} [NeZero (p^2*q^2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A : Finset (ZMod (p^2*q^2))) (hs : A.card = p*q) (hi : i < 2) (hj : j < 2)
    (hm : cyclotomic (p^(i+1)*q^(j+1)) ℤ ∣ maskPolynomial A) :
    cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial A ∨ cyclotomic (q^(j+1)) ℤ ∣ maskPolynomial A := by
  simpa only [pow_succ] using (twoSquares_tiny_mass_mixed_zero_pure (i := i) (j := j) hp hq hpq A
    (by simpa only [pow_succ] using (signature_product_power_dvd (p := p) (q := q)
      (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj)))
    (by simpa only [pow_succ] using hm)).2.2 hs

/-- Both unsaturated signatures agree at balanced size (pq).
If the p signatures differed, each distinct pair in the spectrum
would have the same q-coordinate difference order, bounding its
cardinality by q. -/
theorem twoSquares_common_signature_at_pq {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (A D B : Finset (ZMod (p^2*q^2)))
    (hA : IsSpectrum _ A B) (hD : IsSpectrum _ D B)
    (ta : Tiles _ A) (td : Tiles _ D) (hs : B.card = p*q) :
    primaryLevels p A = primaryLevels p D ∧ primaryLevels q A = primaryLevels q D := by
  have hab := hA.1.symm.trans hD.1
  have hac := hA.1.symm.trans hs
  have hdc := hD.1.symm.trans hs
  have ha : A.card.factorization p = 1 := by
    rw [hac]; simpa only [pow_one] using pureSignature_factorization (i := 1) (j := 1) hp hq hpq.ne
  have hqa : A.card.factorization q = 1 := by
    rw [hac,mul_comm]; simpa only [pow_one] using pureSignature_factorization (i := 1) (j := 1) hq hp hpq.ne.symm
  have hqd : D.card.factorization q = 1 := by rwa [← hab]
  have hnp : (p^2*q^2).factorization p = 2 := pureSignature_factorization hp hq hpq.ne
  have hnq : (p^2*q^2).factorization q = 2 := by rw [mul_comm]; exact pureSignature_factorization hq hp hpq.ne.symm
  have hbig : p^2 < B.card := by rw [hs]; simpa only [pow_two] using Nat.mul_lt_mul_of_pos_left hpq hp.pos
  obtain ⟨j₀,hj₀,hjA,hjD⟩ := twoSquares_common_q_mode_of_large hp hq hpq.ne A D B hA hD hbig
  refine ⟨?_,pureSignature_levels_of_common_mode hq A D ta td hab hqa (hnq.symm ▸ hj₀) hjA hjD⟩
  by_contra hn
  let e := ZMod.chineseRemainder (Nat.coprime_pow_primes 2 2 hp hq hpq.ne)
  have hfix (x : ZMod (p^2*q^2)) (hx : x ∈ B) (y : ZMod (p^2*q^2)) (hy : y ∈ B)
      (hxy : x ≠ y) : addOrderOf (e (x-y)).2 = q^(j₀+1) := by
    obtain ⟨i,hi,hio⟩ := signature_component_pow_order hp (e (x-y)).1
    obtain ⟨j,hj,hjo⟩ := signature_component_pow_order hq (e (x-y)).2
    have ho := signature_crt_order hp hq hpq.ne e (x-y) hio hjo
    have hma := isSpectrum_difference_forces_cyclotomic A B hA x hx y hy hxy
    have hmd := isSpectrum_difference_forces_cyclotomic D B hD x hx y hy hxy
    rw [ho] at hma hmd
    have hjn : j ≠ 0 := by
      intro hj0
      cases i with
      | zero =>
        simp [hj0,AddMonoid.addOrderOf_eq_one_iff,sub_eq_zero] at ho
        exact hxy ho
      | succ i =>
        apply hn
        apply pureSignature_levels_of_common_mode hp A D ta td hab ha
          (hnp.symm ▸ Nat.lt_of_succ_le hi)
        · simpa only [hj0,pow_zero,mul_one] using hma
        · simpa only [hj0,pow_zero,mul_one] using hmd
    cases j with
    | zero => exact (hjn rfl).elim
    | succ j =>
      have hjl := Nat.lt_of_succ_le hj
      have hZj : (cyclotomic (q^(j+1)) ℤ ∣ maskPolynomial A) ∨
          (cyclotomic (q^(j+1)) ℤ ∣ maskPolynomial D) := by
        cases i with
        | zero => exact Or.inl (by simpa only [pow_zero,one_mul] using hma)
        | succ i =>
          have hi' := Nat.lt_of_succ_le hi
          rcases signature_mixed_at_pq hp hq hpq.ne A hac hi' hjl hma with hAP | hAQ
          · rcases signature_mixed_at_pq hp hq hpq.ne D hdc hi' hjl hmd with hDP | hDQ
            · exact (hn (pureSignature_levels_of_common_mode hp A D ta td hab ha
                (hnp.symm ▸ hi') hAP hDP)).elim
            · exact Or.inr hDQ
          · exact Or.inl hAQ
      have heq : j = j₀ := hZj.elim
        (fun hz => signature_same_mode_index hq A ta hqa (hnq.symm ▸ hjl) (hnq.symm ▸ hj₀) hz hjA)
        (fun hz => signature_same_mode_index hq D td hqd (hnq.symm ▸ hjl) (hnq.symm ▸ hj₀) hz hjD)
      rw [hjo,heq]
  let E : ZMod (q^2) ≃+* ZMod (q*q) := ZMod.ringEquivCongr (pow_two q)
  let f := fun x : ZMod (p^2*q^2) => E (e x).2
  have hbound := twoSquares_fixed_coordinate_order_card_le hq hj₀ B f (by
    intro x hx y hy hxy
    change addOrderOf (E (e x).2 - E (e y).2) = _
    rw [← map_sub]
    change addOrderOf (E.toAddEquiv ((e x).2-(e y).2)) = _
    rw [AddEquiv.addOrderOf_eq]
    simpa only [map_sub,Prod.snd_sub] using hfix x hx y hy hxy)
  have hlt : q < B.card := by
    rw [hs]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  exact hlt.not_ge hbound

private theorem signature_transport_levels {n m p : ℕ} (e : n = m) (A : Finset (ZMod n)) :
    primaryLevels p (transportCyclicSet e A) = primaryLevels p A := by
  subst m
  rw [transportCyclicSet_rfl]

private theorem signature_transport_tiles {n m : ℕ} (e : n = m) (A : Finset (ZMod n)) :
    Tiles m (transportCyclicSet e A) ↔ Tiles n A := by
  subst m
  rw [transportCyclicSet_rfl]

/-- The main pure-signature theorem: when p<q, two tiles sharing one
actual spectrum have exactly the same pure prime-power cyclotomic zeros
in (mathbb Z/(p^2q^2)). This does not assert that every spectral set
tiles and does not use (T2). -/
theorem twoSquares_tiles_commonSpectrum_primaryLevels {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (A D B : Finset (ZMod (p^2*q^2)))
    (hA : IsSpectrum _ A B) (hD : IsSpectrum _ D B)
    (ta : Tiles _ A) (td : Tiles _ D) :
    primaryLevels p A = primaryLevels p D ∧ primaryLevels q A = primaryLevels q D := by
  have hd : B.card ∣ p^2*q^2 := hA.1 ▸ tiles_card_dvd A ta
  obtain ⟨a,b,ha,hb,hcard⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hb
  by_cases hsat : i = 2 ∨ j = 2 ∨ (i = 0 ∧ j = 0)
  · exact twoSquares_common_signature_saturated hp hq hpq.ne hi hj hsat A D B hA hD ta td hcard.symm
  · have hh : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact twoSquares_common_signature_at_prime_size hp hq hpq.ne A D B hA hD ta td
        (by simpa using hcard.symm)
    · let e : p^2*q^2 = q^2*p^2 := mul_comm _ _
      let : NeZero (q^2*p^2) := ⟨e ▸ NeZero.ne (p^2*q^2)⟩
      have h := twoSquares_common_signature_at_prime_size hq hp hpq.ne.symm
        (transportCyclicSet e A) (transportCyclicSet e D) (transportCyclicSet e B)
        ((transportCyclicSet_spectrum e A B).mpr hA) ((transportCyclicSet_spectrum e D B).mpr hD)
        ((signature_transport_tiles e A).mpr ta) ((signature_transport_tiles e D).mpr td)
        (by simpa [transportCyclicSet_card] using hcard.symm)
      simpa only [signature_transport_levels] using h.symm
    · exact twoSquares_common_signature_at_pq hp hq hpq A D B hA hD ta td
        (by simpa using hcard.symm)

/-- Unordered version, for downstream two-square rank reductions. -/
theorem twoSquares_tiles_commonSpectrum_primaryLevels_unordered {p q : ℕ}
    [NeZero (p^2*q^2)] (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A D B : Finset (ZMod (p^2*q^2)))
    (hA : IsSpectrum _ A B) (hD : IsSpectrum _ D B)
    (ta : Tiles _ A) (td : Tiles _ D) :
    primaryLevels p A = primaryLevels p D ∧ primaryLevels q A = primaryLevels q D := by
  rcases lt_or_gt_of_ne hpq with hpq' | hqp
  · exact twoSquares_tiles_commonSpectrum_primaryLevels hp hq hpq' A D B hA hD ta td
  · let e : p^2*q^2 = q^2*p^2 := mul_comm _ _
    let : NeZero (q^2*p^2) := ⟨e ▸ NeZero.ne (p^2*q^2)⟩
    have h := twoSquares_tiles_commonSpectrum_primaryLevels hq hp hqp
      (transportCyclicSet e A) (transportCyclicSet e D) (transportCyclicSet e B)
      ((transportCyclicSet_spectrum e A B).mpr hA) ((transportCyclicSet_spectrum e D B).mpr hD)
      ((signature_transport_tiles e A).mpr ta) ((signature_transport_tiles e D).mpr td)
    simpa only [signature_transport_levels] using h.symm

/-- Literal correspondence of the two allowed pure Fourier modes at
each prime, with the exponent represented as a level below two. -/
theorem twoSquares_tiles_commonSpectrum_pure_modes {p q : ℕ}
    [NeZero (p^2*q^2)] (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A D B : Finset (ZMod (p^2*q^2)))
    (hA : IsSpectrum _ A B) (hD : IsSpectrum _ D B)
    (ta : Tiles _ A) (td : Tiles _ D) :
    (∀ i < 2, cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial A ↔
      cyclotomic (p^(i+1)) ℤ ∣ maskPolynomial D) ∧
    (∀ i < 2, cyclotomic (q^(i+1)) ℤ ∣ maskPolynomial A ↔
      cyclotomic (q^(i+1)) ℤ ∣ maskPolynomial D) := by
  obtain ⟨he,hf⟩ := twoSquares_tiles_commonSpectrum_primaryLevels_unordered hp hq hpq A D B hA hD ta td
  have hp2 : (p^2*q^2).factorization p = 2 := pureSignature_factorization hp hq hpq
  have hq2 : (p^2*q^2).factorization q = 2 := by rw [mul_comm]; exact pureSignature_factorization hq hp hpq.symm
  constructor
  · intro i hi
    have hh : i ∈ primaryLevels p A ↔ i ∈ primaryLevels p D := by rw [he]
    simpa only [mem_primaryLevels,hp2,hi,true_and] using hh
  · intro i hi
    have hh : i ∈ primaryLevels q A ↔ i ∈ primaryLevels q D := by rw [hf]
    simpa only [mem_primaryLevels,hq2,hi,true_and] using hh

end FugledeP2Q2R

#print axioms FugledeP2Q2R.twoSquares_common_q_mode_of_large
#print axioms FugledeP2Q2R.twoSquares_common_signature_saturated

#print axioms FugledeP2Q2R.twoSquares_fixed_coordinate_order_card_le

#print axioms FugledeP2Q2R.twoSquares_tiny_mass_mixed_zero_pure

#print axioms FugledeP2Q2R.twoSquares_common_signature_at_prime_size
#print axioms FugledeP2Q2R.twoSquares_common_signature_at_pq
#print axioms FugledeP2Q2R.twoSquares_tiles_commonSpectrum_primaryLevels

#print axioms FugledeP2Q2R.twoSquares_tiles_commonSpectrum_primaryLevels_unordered
#print axioms FugledeP2Q2R.twoSquares_tiles_commonSpectrum_pure_modes
