module

public import MalikiosisTwoSquaresGeometry
public import MalikiosisTwoSquaresSaturation
public import LowerPrimeSquareSingleton
public import CosetTilingBoth
public import SingletonTwoSingleSquareTrace

/-! Cyclic two-square spectral-to-tiling, adapting the primitive reduction
of Kiss–Malikiosis–Somlai–Vizer (arXiv:1807.02844, Theorem 2.5) and the
cyclic positive result cited by Malikiosis (arXiv:2005.05800, Theorem 1.4).
The double non-saturated branch is discharged by a disjoint-cycle row count. -/

public section

open Polynomial

namespace FugledeP2Q2R

private theorem torsion_part_forces_prime_mode {n r : ℕ} [NeZero n]
    (hr : r.Prime) (hrn : r ∣ n) (A B D : Finset (ZMod n))
    (hAB : IsSpectrum n A B) (hD : D.Nonempty) (hDB : D ⊆ B)
    (hper : ∀ b ∈ D, ∀ s : ZMod n, r • s = 0 → b+s ∈ D) :
    cyclotomic r ℤ ∣ maskPolynomial A := by
  let t : ZMod n := ((n/r : ℕ) : ZMod n)
  have horder : addOrderOf t = r := addOrderOf_cast_cofactor hrn
  have ht : r • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [horder])
  have htn : t ≠ 0 := by
    rintro hh
    rw [hh,addOrderOf_zero] at horder
    exact hr.ne_one horder.symm
  obtain ⟨b,hb⟩ := hD
  have hne : b+t ≠ b := by
    intro he
    exact htn (add_left_cancel (he.trans (add_zero b).symm))
  have hc := isSpectrum_difference_forces_cyclotomic A B hAB _ (hDB (hper b hb t ht)) _ (hDB hb) hne
  rw [add_comm b t,add_sub_cancel_right,horder] at hc
  exact hc

private theorem no_prime_cycle_part_if_narrow_row {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpp : p^2 ∣ n) (hqq : q^2 ∣ n)
    (A Ap Aq : Finset (ZMod n)) (hd : Disjoint Ap Aq) (hu : Ap ∪ Aq = A)
    (hpC : ∀ a ∈ Ap, ∀ s : ZMod n, p • s = 0 → a+s ∈ Ap)
    (hqC : ∀ a ∈ Aq, ∀ s : ZMod n, q • s = 0 → a+s ∈ Aq)
    (hp0 : cyclotomic p ℤ ∣ maskPolynomial A) (hq0 : cyclotomic q ℤ ∣ maskPolynomial A)
    (hcard : A.card < p*p*q) : Ap = ∅ := by
  classical
  let pD : p ∣ n := (dvd_pow_self p (by decide)).trans hpp
  let qD : q ∣ n := (dvd_pow_self q (by decide)).trans hqq
  let f := ZMod.castHom pD (ZMod p)
  by_contra hne
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let Rp := Ap.filter (fun b => f b = f a)
  let Rq := Aq.filter (fun b => f b = f a)
  have hRp : Rp.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have htotal : A.card = p*(Rp.card+Rq.card) := by
    have hr := card_eq_prime_mul_residueCount hp A pD hp0 (f a)
    have he : residueCount pD A (f a) = Rp.card+Rq.card := by
      change (A.filter (fun b => f b = f a)).card = _
      rw [← hu,Finset.filter_union, Finset.card_union_of_disjoint]
      exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rwa [he] at hr
  have hrowDiv : q ∣ Rp.card+Rq.card := by
    have hh : q ∣ A.card := prime_dvd_card_of_pure_cyclotomic_mode (j := 0) hq A (by simpa using hq0)
    rw [htotal] at hh
    exact (hq.dvd_mul.mp hh).resolve_left
      (hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr hpq.symm))
  have hpRc : p ∣ Rp.card := by
    apply dvd_card_of_torsion_closed_cyclic (Nat.div_mul_cancel pD).symm hp.pos
    intro x hx s hs
    obtain ⟨hxp,hxa⟩ := Finset.mem_filter.mp hx
    have hz := (single_square_torsion_preserves_low hq hp hpq.symm qD pD hpp s hs).2
    exact Finset.mem_filter.mpr ⟨hpC x hxp s hs,by rw [map_add,hxa,hz,add_zero]⟩
  have hqRc : q ∣ Rq.card := by
    apply dvd_card_of_torsion_closed_cyclic (Nat.div_mul_cancel qD).symm hq.pos
    intro x hx s hs
    obtain ⟨hxq,hxa⟩ := Finset.mem_filter.mp hx
    have hz := (single_square_torsion_preserves_low hp hq hpq pD qD hqq s hs).1
    exact Finset.mem_filter.mpr ⟨hqC x hxq s hs,by rw [map_add,hxa,hz,add_zero]⟩
  have hqRp : q ∣ Rp.card := (Nat.dvd_add_iff_left hqRc).mpr hrowDiv
  have hpqRp := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpRc hqRp
  have hRle := Nat.le_of_dvd (Finset.card_pos.mpr hRp) hpqRp
  have hbig : p*(p*q) ≤ A.card := htotal ▸ Nat.mul_le_mul_left p (hRle.trans (Nat.le_add_right _ _))
  rw [← mul_assoc] at hbig
  exact (not_lt_of_ge hbig) hcard

private theorem two_square_narrow_of_no_squares {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∀ (A B : Finset (ZMod (p^2*q^2))), IsSpectrum _ A B →
      ¬ p^2 ∣ A.card → ¬ q^2 ∣ A.card → A.card < p*p*q := by
  let F : ℕ → Prop := fun n => ∀ A B : Finset (ZMod n), IsSpectrum _ A B →
    ¬ p^2 ∣ A.card → ¬ q^2 ∣ A.card → A.card < p*p*q
  have hF : F ((q*q)*(p^2)) := by
    let : NeZero q := ⟨hq.ne_zero⟩
    let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
    let : NeZero ((q*q)*p^2) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    intro A B hAB hnp hnq
    have hh := spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hq A B hAB hnq
    have hh' : A.card ≤ p*p*q := hh.trans (congrArg (· * q) (pow_two p)).le
    refine lt_of_le_of_ne hh' (fun he => hnp ?_)
    rw [he, pow_two]
    exact Nat.dvd_mul_right _ _
  exact (show (q*q)*p^2 = p^2*q^2 by rw [pow_two q,mul_comm]) ▸ hF

private theorem two_square_tiles_of_prime_period {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A B : Finset (ZMod (p^2*q^2))) (hAB : IsSpectrum _ A B) (hA : A.Nonempty)
    (hPeriod : ∀ x ∈ A, ∀ s : ZMod (p^2*q^2), p • s = 0 → x+s ∈ A) :
    Tiles (p^2*q^2) A ∧ Tiles (p^2*q^2) B := by
  let L := lower_prime_square_singleton_periodic_descent_inputs hq hp hpq.symm
  exact tiles_both_of_torsion_closure_of_eq hp.pos (show p^2*q^2=(q^2*p)*p by ring)
    A B hA hAB hPeriod L.spectralTile L.commonComplement

private theorem two_square_tiles_of_other_prime_period {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    ∀ (A B : Finset (ZMod (p^2*q^2))), IsSpectrum _ A B → A.Nonempty →
      (∀ x ∈ A, ∀ s : ZMod (p^2*q^2), q • s = 0 → x+s ∈ A) →
      Tiles (p^2*q^2) A ∧ Tiles (p^2*q^2) B := by
  let F : ℕ → Prop := fun n => ∀ A B : Finset (ZMod n), IsSpectrum _ A B → A.Nonempty →
    (∀ x ∈ A, ∀ s : ZMod n, q • s = 0 → x+s ∈ A) → Tiles n A ∧ Tiles n B
  let : NeZero (q^2*p^2) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hp.ne_zero)⟩
  exact (show q^2*p^2=p^2*q^2 by rw [mul_comm]) ▸
    (show F (q^2*p^2) from two_square_tiles_of_prime_period hq hp hpq.symm)

private theorem tiles_both_of_const_reduction_of_size {n m k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = m*k)
    (A B : Finset (ZMod n)) (hAB : IsSpectrum _ A B) (hA : A.Nonempty)
    (hkd : k ∣ n) (t : ZMod k)
    (hB : ∀ b ∈ B, ZMod.castHom hkd (ZMod k) b = t)
    (hLower : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C → Tiles m C) :
    Tiles n A ∧ Tiles n B := by
  subst n
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero m := ⟨fun hm => (NeZero.ne (m*k)) (by simp [hm])⟩
  exact tiles_both_of_const_spectrum_reduction A B hA hAB t hB hLower

private theorem two_square_tiles_of_missing_top {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A B : Finset (ZMod (p^2*q^2))) (hAB : IsSpectrum _ A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hTop : ¬cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial A) :
    Tiles (p^2*q^2) A ∧ Tiles (p^2*q^2) B := by
  have hpD : p ∣ p^2*q^2 := (dvd_pow_self p (by decide)).trans (Nat.dvd_mul_right _ _)
  have hqD : q ∣ p^2*q^2 := (dvd_pow_self q (by decide)).trans (Nat.dvd_mul_left _ _)
  rcases two_square_missing_top_forces_coset hp hq A B hAB hB hTop hpD hqD with
    ⟨t,ht⟩ | ⟨t,ht⟩
  · exact tiles_both_of_const_reduction_of_size hp.pos (show p^2*q^2=(q^2*p)*p by ring)
      A B hAB hA hpD t ht (tiles_of_spectral_prime_square_singleton hq hp hpq.symm)
  · exact tiles_both_of_const_reduction_of_size hq.pos (show p^2*q^2=(p^2*q)*q by ring)
      A B hAB hA hqD t ht (tiles_of_spectral_prime_square_singleton hp hq hpq)

private theorem tiles_both_two_square_small_both_top {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A B : Finset (ZMod (p^2*q^2))) (hAB : IsSpectrum _ A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAT : cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial A)
    (hBT : cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial B)
    (hcard : A.card < p*p*q) :
    Tiles (p^2*q^2) A ∧ Tiles (p^2*q^2) B := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨Ap,Aq,hAd,hAu,hAp,hAq⟩ := two_square_actual_periodic_split hp hq A hAT
  obtain ⟨Bp,Bq,hBd,hBu,hBp,hBq⟩ := two_square_actual_periodic_split hp hq B hBT
  by_cases hpB : Bp.Nonempty
  · by_cases hqB : Bq.Nonempty
    · have hpD : p ∣ p^2*q^2 := (dvd_pow_self p (by decide)).trans (Nat.dvd_mul_right _ _)
      have hqD : q ∣ p^2*q^2 := (dvd_pow_self q (by decide)).trans (Nat.dvd_mul_left _ _)
      have hp0 := torsion_part_forces_prime_mode hp hpD A B Bp hAB hpB
        (fun _ h => hBu ▸ Finset.mem_union.mpr (.inl h)) hBp
      have hq0 := torsion_part_forces_prime_mode hq hqD A B Bq hAB hqB
        (fun _ h => hBu ▸ Finset.mem_union.mpr (.inr h)) hBq
      have hAp0 := no_prime_cycle_part_if_narrow_row hp hq hpq
        (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _) A Ap Aq hAd hAu hAp hAq hp0 hq0 hcard
      have he : Aq = A := by simpa [hAp0] using hAu
      exact two_square_tiles_of_other_prime_period hp hq hpq A B hAB hA (he ▸ hAq)
    · have hQe := Finset.not_nonempty_iff_eq_empty.mp hqB
      have he : Bp = B := by simpa [hQe] using hBu
      exact (two_square_tiles_of_prime_period hp hq hpq B A (isSpectrum_swap hAB) hB (he ▸ hBp)).symm
  · have hPe := Finset.not_nonempty_iff_eq_empty.mp hpB
    have he : Bq = B := by simpa [hPe] using hBu
    exact (two_square_tiles_of_other_prime_period hp hq hpq B A (isSpectrum_swap hAB) hB (he ▸ hBq)).symm

/-- Both members of any nonempty spectrum pair tile the cyclic p²q² group.
This proof does not assume T2, mixed-mode closure, or a lower theorem as an input. -/
theorem tiles_both_of_spectrum_cyclic_two_squares {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (A B : Finset (ZMod (p^2*q^2))) (hA : A.Nonempty)
    (hAB : IsSpectrum _ A B) :
    Tiles (p^2*q^2) A ∧ Tiles (p^2*q^2) B := by
  classical
  let : NeZero (p^2*q^2) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have hB : B.Nonempty := Finset.card_pos.mp (hAB.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hd : p^2 ∣ A.card ∨ q^2 ∣ A.card
  · exact ⟨tiles_of_spectral_two_squares_square_dvd hp hq hpq A B hAB hA hd,
      tiles_of_spectral_two_squares_square_dvd hp hq hpq B A (isSpectrum_swap hAB) hB (hAB.1.symm ▸ hd)⟩
  by_cases hAt : cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial A
  · by_cases hBt : cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial B
    · exact tiles_both_two_square_small_both_top hp hq hpq A B hAB hA hB hAt hBt
        (two_square_narrow_of_no_squares hp hq A B hAB (fun h => hd (.inl h)) (fun h => hd (.inr h)))
    · exact (two_square_tiles_of_missing_top hp hq hpq B A (isSpectrum_swap hAB) hB hA hBt).symm
  · exact two_square_tiles_of_missing_top hp hq hpq A B hAB hA hB hAt

/-- The exact unconditional nonempty lower forward theorem used by the
three-prime proof. -/
theorem tiles_of_spectral_cyclic_two_squares {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (A : Finset (ZMod (p^2*q^2))) (hA : A.Nonempty)
    (h : Spectral _ A) : Tiles _ A := by
  obtain ⟨B,hB⟩ := h
  exact (tiles_both_of_spectrum_cyclic_two_squares hp hq hpq A B hA hB).1

#print axioms tiles_both_of_spectrum_cyclic_two_squares
#print axioms tiles_of_spectral_cyclic_two_squares

end FugledeP2Q2R
