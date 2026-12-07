module

public import SingletonTwoCoprimeDispatch

/-! Coprime excess when neither singleton mode vanishes, including even size. -/

public section

open Polynomial

namespace FugledeP2Q2R

private theorem spectral_square_cap {n p m : ℕ} [NeZero n] [NeZero p] [NeZero m]
    (hp : Nat.Prime p) (he : n = (p*p)*m) (A B : Finset (ZMod n))
    (h : IsSpectrum n A B) (hn : ¬p^2 ∣ A.card) :
    A.card ≤ m*p := by
  subst n
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  exact spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hp A B h hn

/-- For size PQ*k with k > 2 and k coprime to P and Q,
the large-prime packing bound and the genuine double-square zero follow
before using the rank or the local cell classification. -/
theorem singleton_two_coprime_excess_pack_and_mode {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)] (hp : Nat.Prime P) (hq : Nat.Prime Q)
    (hpq : P < Q) (hp2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k)
    (hk : 2 < k) (hpk : P.Coprime k) (hqk : Q.Coprime k) :
    k ≤ 2*P ∧ cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
  let : NeZero Q := ⟨hq.ne_zero⟩
  let : NeZero (P^2*2) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by decide)⟩
  have hcpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hpval : ¬P^2 ∣ A.card := by
    intro hd
    rw [hs,pow_two,mul_assoc] at hd
    exact hp.coprime_iff_not_dvd.mp (hcpq.mul_right hpk)
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
  have hqval : ¬Q^2 ∣ A.card := by
    intro hd
    rw [hs,pow_two,show P * Q * k = Q * (P*k) by ac_rfl] at hd
    exact hq.coprime_iff_not_dvd.mp (hcpq.symm.mul_right hqk)
      (Nat.dvd_of_mul_dvd_mul_left hq.pos hd)
  have hcap := spectral_square_cap hq (m := P^2*2)
    (show P^2*Q^2*2 = Q*Q*(P^2*2) by ring) A B h hqval
  have hkle : k ≤ 2*P := Nat.le_of_mul_le_mul_left (by
    rw [← hs]
    convert hcap using 1 <;> ring) (Nat.mul_pos hp.pos hq.pos)
  have hlarge : P*Q*2 < A.card := by
    rw [hs]
    exact Nat.mul_lt_mul_of_pos_left hk (Nat.mul_pos hp.pos hq.pos)
  have hQ2 : 2 < Q := hp2.trans hpq
  exact ⟨hkle,(both_double_square_modes_of_large_card hp hq Nat.prime_two hpq.ne
    hp2.ne' hQ2.ne' A B h hpval hqval hlarge).1⟩

/-- Coprime excess k>2 is incompatible with divisibility by P²Q²·2. -/
theorem singleton_two_coprime_excess_not_dvd {P Q k a : ℕ}
    (hs : a = (P*Q)*k) (hk : 2 < k)
    (hpk : P.Coprime k) (hqk : Q.Coprime k) :
    ¬a ∣ P^2*Q^2*2 := by
  intro hd
  have hkd : k ∣ P^2*Q^2*2 := (show k ∣ a by rw [hs]; exact Nat.dvd_mul_left _ _).trans hd
  have hc : k.Coprime (P^2*Q^2) :=
    (hpk.symm.pow_right 2).mul_right (hqk.symm.pow_right 2)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hk) (hc.dvd_of_dvd_mul_left hkd)

/-- Top-zero branch with both actual singleton pure modes nonzero. The
periodic cases use only the two stated lower spectral-to-tiling inputs. -/
theorem no_singleton_two_coprime_excess_at_top_zero_of_nonzero_two_modes {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k) (hk : 2 < k) (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (hTop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hB2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial B)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    False := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let n := P^2*Q^2*2
  have hQ2 := hP2.trans hPQ
  have enP : n = (P*Q^2*2)*P := by dsimp [n]; ring
  have enQ : n = (P^2*Q*2)*Q := by dsimp [n]; ring
  have hPn : P ∣ n := ⟨P*Q^2*2,by rw [enP,mul_comm]⟩
  have hQn : Q ∣ n := ⟨P^2*Q*2,by rw [enQ,mul_comm]⟩
  have hB : B.Nonempty := Finset.card_pos.mp (by
    rw [h.1,hs]; exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) (Nat.zero_lt_two.trans hk))
  have hnd := singleton_two_coprime_excess_not_dvd hs hk hkP hkQ
  obtain ⟨D,E,hDE,hu,hDp,hEq⟩ :=
    singleton_two_top_zero_periodic_split hP hQ hP2 hQ2 A B h hTop hA2
  have step (p : ℕ) (hp : p ∣ n) : p • ((n / p : ℕ) : ZMod n) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm p, Nat.div_mul_cancel hp, ZMod.natCast_self]
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · obtain ⟨hkcap,hm⟩ := singleton_two_coprime_excess_pack_and_mode hP hQ hPQ hP2
        A B h hs hk hkP hkQ
      apply no_nontrivial_prime_part_split_of_coprime_size hP hQ hPQ hPn hQn hkcap hkP hkQ
        A B D E h hs hd he hDE hu hDp hEq
      intro x y
      exact singleton_two_joint_cell_mass_dvd hP hQ hPQ.ne hP2.ne' hQ2.ne' hPn hQn A B h hm hB2 x y
    · have hb : D = B := by
        rwa [Finset.not_nonempty_iff_eq_empty.mp he, Finset.union_empty] at hu
      apply hnd
      rw [← h.1]
      exact card_dvd_of_periodic_spectrum enP hP.pos B A hB (isSpectrum_swap h)
        (fun b hb' => hb ▸ hDp b (hb.symm ▸ hb') _ (step P hPn)) hPlower
  · have hb : E = B := by
      rwa [Finset.not_nonempty_iff_eq_empty.mp hd, Finset.empty_union] at hu
    apply hnd
    rw [← h.1]
    exact card_dvd_of_periodic_spectrum enQ hQ.pos B A hB (isSpectrum_swap h)
      (fun b hb' => hb ▸ hEq b (hb.symm ▸ hb') _ (step Q hQn)) hQlower

/-- When both order-two modes are nonzero, no spectral pair has size PQ*k
where k>2 is coprime to P and Q. This excludes the even coprime-excess
branch relative to the three stated lower spectral-to-tiling conclusions. -/
theorem no_singleton_two_coprime_excess_of_nonzero_two_modes {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k) (hk : 2 < k) (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hB2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial B)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    False := by
  have ha : A.Nonempty := Finset.card_pos.mp (by
    rw [hs]; exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) (Nat.zero_lt_two.trans hk))
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  have hnd := singleton_two_coprime_excess_not_dvd hs hk hkP hkQ
  have hQ2 := hP2.trans hPQ
  rcases full_mode_or_low_plane hP hQ Nat.prime_two hPQ.ne hP2.ne' hQ2.ne'
    A B h ha with ht | ht | hplane | hplane
  · exact no_singleton_two_coprime_excess_at_top_zero_of_nonzero_two_modes hP hQ hPQ hP2 B A
      (isSpectrum_swap h) (h.1.symm ▸ hs) hk hkP hkQ ht hB2 hA2 hPlower hQlower
  · exact no_singleton_two_coprime_excess_at_top_zero_of_nonzero_two_modes hP hQ hPQ hP2 A B
      h hs hk hkP hkQ ht hA2 hB2 hPlower hQlower
  · exact hnd (tiles_card_dvd A (tiles_both_of_one_low_plane hP hQ Nat.prime_two
      B A hb (isSpectrum_swap h) hplane hPlower hQlower hRlower).2)
  · exact hnd (tiles_card_dvd A (tiles_both_of_one_low_plane hP hQ Nat.prime_two
      A B ha h hplane hPlower hQlower hRlower).1)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_coprime_excess_pack_and_mode
#print axioms FugledeP2Q2R.singleton_two_coprime_excess_not_dvd
#print axioms FugledeP2Q2R.no_singleton_two_coprime_excess_at_top_zero_of_nonzero_two_modes
#print axioms FugledeP2Q2R.no_singleton_two_coprime_excess_of_nonzero_two_modes
