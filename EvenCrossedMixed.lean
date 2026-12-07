module

public import EvenBothSingletonZero
public import TilingSubgroup

/-! The mixed-mode obstruction from an isolated prime residue consisting
of exactly two parallel odd-order cycles. -/

public section

open scoped BigOperators ZMod
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private theorem addOrder_add_scaled_prime_same {p k : ℕ} [NeZero p] [NeZero k]
    [NeZero (p * k)] (hp : Nat.Prime p) (b : ZMod (p * k))
    (hpb : p ^ 2 ∣ addOrderOf b) (j : ZMod p) :
    addOrderOf (b + scaledPoint p k j) = addOrderOf b := by
  have hpd : addOrderOf (scaledPoint p k j) ∣ p := by
    rw [scaledPoint_addOrder]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  apply (AddCommute.all b (scaledPoint p k j)).addOrderOf_add_eq_left_of_forall_prime_mul_dvd
    (isOfFinAddOrder_of_finite b)
  intro D hD hdiv
  have he : D = p := ((Nat.dvd_prime hp).mp (hdiv.trans hpd)).resolve_left hD.ne_one
  have hp' : p ∣ addOrderOf (scaledPoint p k j) := he ▸ hdiv
  have ho := Nat.dvd_antisymm hpd hp'
  simpa only [he, ho, pow_two] using hpb

/-- Primitive mode vanishing is visible on each individual prime residue
when the character order contains the square of that prime. -/
theorem masked_mode_zero_on_prime_residue {n p : ℕ} [NeZero n] [NeZero p]
    (hp : Nat.Prime p) (hpn : p ∣ n) (A : Finset (ZMod n)) (b : ZMod n)
    (hb : p ^ 2 ∣ addOrderOf b) (hzero : cyclotomic (addOrderOf b) ℤ ∣ maskPolynomial A)
    (r : ZMod p) :
    ∑ a ∈ A.filter (fun a => ZMod.castHom hpn (ZMod p) a = r), character n a b = 0 := by
  classical
  obtain ⟨k,rfl⟩ := hpn
  let : NeZero k := ⟨fun hk => (NeZero.ne (p * k)) (by simp [hk])⟩
  let f := ZMod.castHom (Nat.dvd_mul_right p k) (ZMod p)
  let F (u : ZMod p) : ℂ := ∑ a ∈ A.filter (fun a => f a = u), character (p * k) a b
  have hF (j : ZMod p) :
      𝓕 F j = ∑ a ∈ A, character (p * k) a (b + scaledPoint p k (-j)) := by
    rw [dft_eq_sum_character, ← Finset.sum_fiberwise A f
      (fun a => character (p * k) a (b + scaledPoint p k (-j)))]
    apply Finset.sum_congr rfl
    intro u _
    change character p u (-j) * (∑ a ∈ A.filter (fun a => f a = u), character (p * k) a b) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hu := (Finset.mem_filter.mp ha).2
    have hscaled : character (p * k) a (scaledPoint p k (-j)) = character p u (-j) := by
      calc
        _ = character (p * k) (scaledPoint p k (-j)) a := by
          simp only [character_eq_stdAddChar, mul_comm]
        _ = character p (-j) (f a) := character_scaledPoint (-j) a
        _ = _ := by simp only [hu, character_eq_stdAddChar, mul_comm]
    rw [← hscaled, character_eq_stdAddChar, character_eq_stdAddChar, character_eq_stdAddChar,
      mul_add, AddChar.map_add_eq_mul, mul_comm]
  have hz (j : ZMod p) : 𝓕 F j = 0 := by
    rw [hF]
    apply (spectral_sum_zero_iff_cyclotomic_order A _).mpr
    rwa [addOrder_add_scaled_prime_same hp b hb (-j)]
  change F r = 0
  rw [fourier_inversion F r]
  simp only [hz, mul_zero, Finset.sum_const_zero]

private theorem character_pow_of_order {n d : ℕ} [NeZero n] (a b : ZMod n)
    (h : d • b = 0) : character n a b ^ d = 1 := by
  rw [character_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm,
    ← nsmul_eq_mul, h, mul_zero, AddChar.map_zero_eq_one]

private theorem no_odd_opposite {d : ℕ} (h : Odd d) {x y : ℂ}
    (hx : x ^ d = 1) (hy : y ^ d = 1) : x + y ≠ 0 := by
  intro hh
  rw [eq_neg_of_add_eq_zero_left hh, h.neg_pow, hy] at hx
  exact (by norm_num : (-1 : ℂ) ≠ 1) hx

/-- An occupied prime residue consisting of exactly two full cosets of
the order-k subgroup cannot vanish at an odd character order containing
the square of the residue prime, provided the character kills the
order-k subgroup. -/
theorem nonzero_mode_of_two_periodic_cycles_in_prime_residue
    {m k p d : ℕ} [NeZero m] [NeZero k] [NeZero p] [NeZero (m * k)]
    (hp : Nat.Prime p) (hpn : p ∣ m * k) (B : Finset (ZMod (m * k)))
    (v : ZMod p) (b : ZMod m)
    (hodd : Odd d) (hbo : addOrderOf b = d) (hpd : p ^ 2 ∣ d)
    (hcard : (B.filter (fun z => ZMod.castHom hpn (ZMod p) z = v)).card = 2 * k)
    (hperiod : ∀ x ∈ B.filter (fun z => ZMod.castHom hpn (ZMod p) z = v),
      ∀ s : ZMod (m * k), k • s = 0 →
        x + s ∈ B.filter (fun z => ZMod.castHom hpn (ZMod p) z = v)) :
    ¬ cyclotomic d ℤ ∣ maskPolynomial B := by
  classical
  intro hz
  let C := B.filter (fun z => ZMod.castHom hpn (ZMod p) z = v)
  let E := C.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m))
  have hre : C = fiberPreimage (k := k) E := eq_fiberPreimage_of_torsion_closure C hperiod
  have ho : addOrderOf (scaledPoint m k b) = d := (scaledPoint_addOrder _).trans hbo
  have hval : ∑ a ∈ C, character (m * k) a (scaledPoint m k b) = 0 :=
    masked_mode_zero_on_prime_residue hp hpn B _ (by rwa [ho]) (by rwa [ho]) v
  rw [hre, sum_character_fiberPreimage] at hval
  have hval' := (mul_eq_zero.mp hval).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne k))
  have hCcard : E.card = 2 := by
    change C.card = 2 * k at hcard
    rw [hre, card_fiberPreimage] at hcard
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos k) hcard
  obtain ⟨x,y,hxy,hE⟩ := Finset.card_eq_two.mp hCcard
  rw [hE, Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at hval'
  have hb0 : d • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hbo])
  exact no_odd_opposite hodd (character_pow_of_order x b hb0)
    (character_pow_of_order y b hb0) hval'

private theorem period_by_cofactor_to_torsion {n k d : ℕ} [NeZero n] (he : n = k * d)
    (E : Finset (ZMod n)) (h : ∀ x ∈ E, x + (k : ZMod n) ∈ E)
    (x : ZMod n) (hx : x ∈ E) (z : ZMod n) (hz : d • z = 0) :
    x + z ∈ E := by
  subst n
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => (NeZero.ne (k * d)) (by simp [h]))
  have hk : k ∣ z.val := by
    have hdz : (↑(d * z.val : ℕ) : ZMod (k * d)) = 0 := by
      rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    apply Nat.dvd_of_mul_dvd_mul_left hd
    simpa only [mul_comm d k] using (ZMod.natCast_eq_zero_iff _ _).mp hdz
  obtain ⟨i, hi⟩ := hk
  have hh (j : ℕ) : x + (↑(k * j : ℕ) : ZMod (k * d)) ∈ E := by
    induction j with
    | zero => simpa using hx
    | succ j hj =>
      rw [Nat.mul_succ, Nat.cast_add, ← add_assoc]
      exact h _ hj
  simpa only [← hi, ZMod.natCast_zmod_val] using hh i

private theorem period_by_cofactor_dvd_card {n k d : ℕ} [NeZero n] (he : n = k * d)
    (E : Finset (ZMod n)) (h : ∀ x ∈ E, x + (k : ZMod n) ∈ E) :
    d ∣ E.card := by
  subst n
  let : NeZero k := ⟨fun hk => (NeZero.ne (k * d)) (by simp [hk])⟩
  let : NeZero d := ⟨fun hd => (NeZero.ne (k * d)) (by simp [hd])⟩
  have hcopy := eq_fiberPreimage_of_torsion_closure (m := k) (k := d) E
    (fun x hx z hz => period_by_cofactor_to_torsion rfl E h x hx z hz)
  rw [hcopy, card_fiberPreimage]
  exact Nat.dvd_mul_left _ _

private theorem mode_two_of_period_at_odd_half {n k : ℕ} [NeZero n]
    (he : n = k * 2) (hk : ¬ 2 ∣ k)
    (E : Finset (ZMod n)) (h : ∀ x ∈ E, x + (k : ZMod n) ∈ E) :
    cyclotomic 2 ℤ ∣ maskPolynomial E := by
  subst n
  let w : ZMod (k * 2) := k
  have horder : addOrderOf w = 2 := by
    simpa only [Nat.mul_div_cancel k (by decide : 0 < 2), w] using
      (addOrderOf_cast_cofactor (Nat.dvd_mul_left 2 k))
  have hsum : ∑ x ∈ E, character (k * 2) x w = 0 := by
    classical
    let e := (Equiv.addRight w).toEmbedding
    have hsub : E.map e ⊆ E := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact h a ha
    have hEq : E.map e = E := Finset.eq_of_subset_of_card_le hsub (by simp)
    have hphase_ne : character (k * 2) w w ≠ 1 := by
      intro he
      rw [character_eq_stdAddChar, ← (ZMod.stdAddChar (N := k * 2)).map_zero_eq_one] at he
      have hzero := ZMod.injective_stdAddChar he
      have hn : k • w = 0 := by simpa only [nsmul_eq_mul, w] using hzero
      apply hk
      simpa only [horder] using addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
    have hadd (x : ZMod (k * 2)) : character (k * 2) (x + w) w =
         character (k * 2) x w * character (k * 2) w w := by
      simp only [character_eq_stdAddChar, add_mul, AddChar.map_add_eq_mul]
    have ht : (∑ x ∈ E, character (k * 2) x w) * character (k * 2) w w =
        ∑ x ∈ E, character (k * 2) x w := by
      rw [Finset.sum_mul]
      simp_rw [← hadd]
      calc
        _ = ∑ x ∈ E.map e, character (k * 2) x w := (Finset.sum_map E e _).symm
        _ = _ := by rw [hEq]
    by_contra hne
    exact hphase_ne (mul_left_cancel₀ hne (ht.trans (mul_one _).symm))
  simpa only [horder] using (spectral_sum_zero_iff_cyclotomic_order E w).mp hsum

/-- Reverse the square-prime ordering in the already proved crossed
slice-cardinality theorem. The only transport is along modulus equality. -/
private theorem partner_crossed_slice_card {P Q n : ℕ} [NeZero n]
    (he : n = Q ^ 2 * P ^ 2 * 2) (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B) (hs : B.card = 2 * Q * P)
    (hTopA : cyclotomic n ℤ ∣ maskPolynomial A)
    (hBQ : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hpa : ∃ a ∈ A, a + (↑(n / 2 : ℕ) : ZMod n) ∈ A)
    (hua : ∃ a ∈ A, a + (↑(n / 2 : ℕ) : ZMod n) ∉ A)
    (hpd : P ∣ n) (h2d : 2 ∣ n) (u : ZMod P) (z : ZMod 2) :
    (cyclotomic P ℤ ∣ maskPolynomial B) ∧
      Q ∣ (B.filter fun b => ZMod.castHom hpd (ZMod P) b = u ∧
        ZMod.castHom h2d (ZMod 2) b = z).card := by
  subst n
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at hpa hua
  obtain ⟨hpz,hcard,_⟩ := balanced_crossed_slice_cardinality hQ hP hQodd hPodd
    B A (isSpectrum_swap h) hs hTopA hBQ hpa hua u z
  exact ⟨hpz,hcard⟩

private theorem mixed_mode_of_segregated_residue {P Q n : ℕ} [NeZero n]
    (he : n = (P ^ 2 * Q * 2) * Q)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hodd : Odd (P ^ 2 * Q))
    (hpd : P ∣ n) (B : Finset (ZMod n)) (u : ZMod P)
    (hcard : (B.filter (fun b => ZMod.castHom hpd (ZMod P) b = u)).card = 2 * Q)
    (hper : ∀ b ∈ B.filter (fun b => ZMod.castHom hpd (ZMod P) b = u),
      ∀ s : ZMod n, Q • s = 0 → b + s ∈
        B.filter (fun b => ZMod.castHom hpd (ZMod P) b = u)) :
    ¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B := by
  subst n
  let : NeZero (P ^ 2 * Q * 2) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (pow_pos hP.pos _) hQ.pos) (by decide))⟩
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hd : P ^ 2 * Q ∣ P ^ 2 * Q * 2 := Nat.dvd_mul_right _ _
  have hcof : (P ^ 2 * Q * 2) / (P ^ 2 * Q) = 2 := by
    rw [mul_comm (P ^ 2 * Q) 2, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hP.pos _) hQ.pos)]
  have ho : addOrderOf (2 : ZMod (P ^ 2 * Q * 2)) = P ^ 2 * Q := by
    simpa only [hcof, Nat.cast_ofNat] using addOrderOf_cast_cofactor hd
  exact nonzero_mode_of_two_periodic_cycles_in_prime_residue hP hpd B u _ hodd ho
    (Nat.dvd_mul_right _ _) hcard hper

/-- The balanced mixed crossed signature forces the P²Q mode of B to be
nonzero. A is assumed mixed under the parity flip and B only needs an
unpaired point. The pure order-two Fourier zeros are not needed. -/
theorem balanced_crossed_PsquareQ_nonzero {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * P * Q)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hpairedA : ∃ a ∈ A, a + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∈ A)
    (hunpairedA : ∃ a ∈ A, a + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∉ A)
    (hunpairedB : ∃ b ∈ B, b + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∉ B) :
    ¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B := by
  classical
  let n := P ^ 2 * Q ^ 2 * 2
  let si := P * Q ^ 2 * 2
  let ti := P ^ 2 * Q * 2
  let wi := P ^ 2 * Q ^ 2
  let s : ZMod n := si
  let t : ZMod n := ti
  let w : ZMod n := wi
  have heP : n = si * P := by dsimp [n, si]; ring
  have heQ : n = ti * Q := by dsimp [n, ti]; ring
  have he2 : n = wi * 2 := rfl
  have hPd : P ∣ n := ⟨si, heP.trans (mul_comm _ _)⟩
  have h2d : 2 ∣ n := Nat.dvd_mul_left _ _
  let f := ZMod.castHom hPd (ZMod P)
  let g := ZMod.castHom h2d (ZMod 2)
  have hs : addOrderOf s = P := by
    have hp' : n / P = si := (congrArg (fun n => n / P) heP).trans
      (Nat.mul_div_cancel _ hP.pos)
    simpa only [hp', s] using addOrderOf_cast_cofactor hPd
  have ht0 : Q • t = 0 := by
    rw [nsmul_eq_mul]
    change (Q : ZMod n) * (ti : ZMod n) = 0
    rw [← Nat.cast_mul, mul_comm Q ti, ← heQ, ZMod.natCast_self]
  have hw0 : 2 • w = 0 := by
    rw [nsmul_eq_mul]
    change ((2 : ℕ) : ZMod n) * (wi : ZMod n) = 0
    rw [← Nat.cast_mul, mul_comm 2 wi, ← he2, ZMod.natCast_self]
  have hft : f t = 0 := by
    change f (ti : ZMod n) = 0
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) (Nat.dvd_mul_right _ _))
      (Nat.dvd_mul_right _ _)
  have hfw : f w = 0 := by
    change f (wi : ZMod n) = 0
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) (Nat.dvd_mul_right _ _)
  have hgt : g t = 0 := by
    change g (ti : ZMod n) = 0
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_mul_left _ _
  have hdiff := mixed_difference_zero_of_missing_prime hP hQ Nat.prime_two hPodd
    B A h hTopB hPA s t w hs ht0 hw0
  obtain ⟨b, hb, hb'⟩ := hunpairedB
  let u := f b
  let C := B.filter (fun x => f x = u)
  let D := C.filter (fun x => x + w ∉ B)
  let E := C \ D
  let C0 := C.filter (fun x => g x = 0)
  let D0 := D.filter (fun x => g x = 0)
  let E0 := E.filter (fun x => g x = 0)
  have hs' : B.card = 2 * Q * P := by rw [h.1,hsize]; ac_rfl
  have hna : n / 2 = wi := Nat.mul_div_cancel _ (by decide)
  obtain ⟨hPB,hC0⟩ := partner_crossed_slice_card (show n = Q ^ 2 * P ^ 2 * 2 by
    dsimp [n]; ring) hP hQ hPodd hQodd A B h hs' hTopA hQB
    (by simpa only [hna] using hpairedA) (by simpa only [hna] using hunpairedA)
      hPd h2d u 0
  have hC0eq : C0 = B.filter (fun b => f b = u ∧ g b = 0) := by
    ext x
    simp only [C0, C, Finset.mem_filter]
    tauto
  have hC0d : Q ∣ C0.card := by
    rw [hC0eq]
    exact hC0
  let : NeZero P := ⟨hP.ne_zero⟩
  have hCcard : C.card = 2 * Q := by
    have hh := card_eq_prime_mul_residueCount hP B hPd hPB u
    change B.card = P * C.card at hh
    rw [hs', show 2 * Q * P = P * (2 * Q) by ac_rfl] at hh
    exact (Nat.eq_of_mul_eq_mul_left hP.pos hh).symm
  have hDclose (x) (hx : x ∈ D) : x + t ∈ D := by
    obtain ⟨hxC,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxB,hfx⟩ := Finset.mem_filter.mp hxC
    have he := hdiff x
    have hmem : x + t ∈ B ∧ x + t + w ∉ B := by
      by_cases ht' : x + t ∈ B <;> by_cases hw' : x + t + w ∈ B
      · norm_num [indicator_apply, hxB, hx', ht', hw'] at he
      · exact ⟨ht',hw'⟩
      · norm_num [indicator_apply, hxB, hx', ht', hw'] at he
      · norm_num [indicator_apply, hxB, hx', ht', hw'] at he
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem.1, ?_⟩,hmem.2⟩
    rw [map_add, hft, add_zero, hfx]
  have hD0close (x) (hx : x ∈ D0) : x + t ∈ D0 := by
    obtain ⟨hxD,hgx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hDclose x hxD, by rw [map_add, hgt, add_zero, hgx]⟩
  have hEclose (x) (hx : x ∈ E) : x + w ∈ E := by
    have hsimp : x + w + w = x := by rw [add_assoc, ← two_nsmul, hw0, add_zero]
    simp only [E, D, C, Finset.mem_sdiff, Finset.mem_filter, map_add, hfw, add_zero, hsimp] at hx ⊢
    tauto
  have hpOdd := hP.odd_of_ne_two (by omega)
  have hqOdd := hQ.odd_of_ne_two (by omega)
  have hwn : ¬ 2 ∣ wi := fun hd =>
    (Nat.not_even_iff_odd.mpr (hpOdd.pow.mul hqOdd.pow)) (even_iff_two_dvd.mpr hd)
  have hEmode := mode_two_of_period_at_odd_half he2 hwn E hEclose
  have hEven : E.card = 2 * E0.card :=
    card_eq_prime_mul_residueCount Nat.prime_two E h2d hEmode (0 : ZMod 2)
  have hD0d : Q ∣ D0.card := period_by_cofactor_dvd_card heQ D0 hD0close
  have hD0sub : D0 ⊆ C0 := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
      (Finset.mem_filter.mp hx).2⟩
  have hE0eq : E0 = C0 \ D0 := by
    ext x
    simp only [E0, D0, C0, E, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hE0d : Q ∣ E0.card := by
    rw [hE0eq, Finset.card_sdiff_of_subset hD0sub]
    exact Nat.dvd_sub hC0d hD0d
  have hDpos : 0 < D.card := Finset.card_pos.mpr
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb,rfl⟩,hb'⟩⟩
  have hDE := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => x + w ∉ B) C)
  change E.card + D.card = C.card at hDE
  have hE0lt : E0.card < Q := by omega
  have hE0zero := Nat.eq_zero_of_dvd_of_lt hE0d hE0lt
  have hEzero : E.card = 0 := by rw [hEven, hE0zero, mul_zero]
  have hDCeq : D.card = C.card := by simpa only [hEzero, zero_add] using hDE
  have hCD : C = D := (Finset.eq_of_subset_of_card_le
    (show D ⊆ C from Finset.filter_subset _ _) (Nat.le_of_eq hDCeq.symm)).symm
  have hCclose (x) (hx : x ∈ C) : x + t ∈ C := by
    rw [hCD] at hx ⊢
    exact hDclose x hx
  exact mixed_mode_of_segregated_residue heQ hP hQ (hpOdd.pow.mul hqOdd) hPd B u hCcard
    (period_by_cofactor_to_torsion heQ C hCclose)

private theorem balanced_crossed_PsquareQ_transport {P Q n : ℕ} [NeZero n]
    (he : n = P ^ 2 * Q ^ 2 * 2) (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B) (hsize : A.card = 2 * P * Q)
    (hTopA : cyclotomic n ℤ ∣ maskPolynomial A) (hTopB : cyclotomic n ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hpa : ∃ a ∈ A, a + (↑(n / 2 : ℕ) : ZMod n) ∈ A)
    (hua : ∃ a ∈ A, a + (↑(n / 2 : ℕ) : ZMod n) ∉ A)
    (hub : ∃ b ∈ B, b + (↑(n / 2 : ℕ) : ZMod n) ∉ B) :
    ¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B := by
  subst n
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at hpa hua hub
  exact balanced_crossed_PsquareQ_nonzero hP hQ hPodd hQodd
    A B h hsize hTopA hTopB hPA hQB hpa hua hub

/-- The two reciprocal mixed modes of the genuine crossed signature. -/
theorem balanced_crossed_mixed_modes_nonzero {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * P * Q)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hpairedA : ∃ a ∈ A, a + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∈ A)
    (hunpairedA : ∃ a ∈ A, a + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∉ A)
    (hpairedB : ∃ b ∈ B, b + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∈ B)
    (hunpairedB : ∃ b ∈ B, b + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∉ B) :
    (¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B) ∧
      (¬ cyclotomic (Q ^ 2 * P) ℤ ∣ maskPolynomial A) := by
  constructor
  · exact balanced_crossed_PsquareQ_nonzero hP hQ hPodd hQodd A B h hsize
      hTopA hTopB hPA hQB hpairedA hunpairedA hunpairedB
  · refine balanced_crossed_PsquareQ_transport (show P ^ 2 * Q ^ 2 * 2 = Q ^ 2 * P ^ 2 * 2 by ring)
      hQ hP hQodd hPodd B A (isSpectrum_swap h) (by rw [h.1,hsize]; ac_rfl)
      hTopB hTopA hQB hPA ?_ ?_ ?_ <;>
      rw [Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · exact hpairedB
    · exact hunpairedB
    · exact hunpairedA

end FugledeP2Q2R

#print axioms FugledeP2Q2R.masked_mode_zero_on_prime_residue
#print axioms FugledeP2Q2R.nonzero_mode_of_two_periodic_cycles_in_prime_residue

#print axioms FugledeP2Q2R.balanced_crossed_PsquareQ_nonzero

#print axioms FugledeP2Q2R.balanced_crossed_mixed_modes_nonzero
