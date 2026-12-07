module

public import SingletonTwoCoprimeDispatch
public import SmallCardinalities
public import LoneTopPeriodicClosure
public import OddCoordinatesDispatch
public import SingletonTwoPrimePeriodic

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

private theorem odd_multiple_eq_of_le_double {p k : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hd : p ∣ k) (hbound : k ≤ 2*p)
    (ho : ¬ 2 ∣ k) : k = p := by
  obtain ⟨j,rfl⟩ := hd
  have hj : j ≤ 2 := Nat.le_of_mul_le_mul_left (by simpa only [mul_comm 2 p] using hbound) hp
  have hj0 : j ≠ 0 := by intro he; simp [he] at hk
  have hj2 : j ≠ 2 := fun he => ho (by rw [he]; exact Nat.dvd_mul_left _ _)
  have hj1 : j = 1 := by omega
  rw [hj1,mul_one]

private theorem square_size_bound {n p m : ℕ} [NeZero n] [NeZero p] [NeZero m]
    (hp : Nat.Prime p) (he : n = (p*p)*m) (A B : Finset (ZMod n))
    (h : IsSpectrum n A B) (hn : ¬p^2 ∣ A.card) : A.card ≤ m*p := by
  subst n
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  exact spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hp A B h hn

/-- Only the four divisor cardinalities survive for odd R=2 spectra
whose cardinality is divisible by both squared-coordinate primes. -/
theorem singleton_two_odd_radical_size_candidates {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (ho : ¬2 ∣ A.card) (hp : P ∣ A.card) (hq : Q ∣ A.card)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    A.card = P*Q ∨ A.card = P^2*Q ∨ A.card = P*Q^2 ∨ A.card = P^2*Q^2 := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P^2*2) := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (by decide)⟩
  let : NeZero (Q^2*2) := ⟨mul_ne_zero (pow_ne_zero _ hQ.ne_zero) (by decide)⟩
  let : NeZero (P^2*Q^2) := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)⟩
  have hc := (Nat.coprime_primes hP hQ).mpr hPQ.ne
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd hp hq
  have hk0 : 0 < k := by
    by_contra! hle
    have hz := Nat.eq_zero_of_le_zero hle
    exact (Finset.card_pos.mpr hA).ne' (by rw [hk,hz,mul_zero])
  have hko : ¬2 ∣ k := fun he => ho (hk.symm ▸ dvd_mul_of_dvd_right he (P*Q))
  by_cases hpk : P ∣ k
  · by_cases hqk : Q ∣ k
    · right; right; right
      have hdiv := hc.mul_dvd_of_dvd_of_dvd hpk hqk
      have hle : A.card ≤ P^2*Q^2 := by
        let f := ZMod.castHom (Nat.dvd_mul_right (P^2*Q^2) 2) (ZMod (P^2*Q^2))
        have hi : Set.InjOn f (↑A : Set _) :=
          (spectralPair_cast_primePower_injective (e := 1) Nat.prime_two A B h ho).1
        rw [← Finset.card_image_of_injOn hi]
        exact (Finset.card_le_univ _).trans (ZMod.card _).le
      apply le_antisymm hle
      apply Nat.le_of_dvd (Finset.card_pos.mpr hA)
      rw [hk,show P^2*Q^2 = (P*Q)*(P*Q) by ring]
      exact Nat.mul_dvd_mul_left _ hdiv
    · have hn : ¬ Q^2 ∣ A.card := by
        rw [hk,pow_two,show P*Q*k = Q*(P*k) by ring]
        intro hd
        exact hqk ((hQ.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hQ.pos hd)).resolve_left
          (hQ.coprime_iff_not_dvd.mp hc.symm))
      have hcap := square_size_bound hQ (m := P^2*2) (by ring) A B h hn
      have hkl : k ≤ 2*P := Nat.le_of_mul_le_mul_left (by
        rw [← hk]
        convert hcap using 1 <;> ring) (Nat.mul_pos hP.pos hQ.pos)
      exact Or.inr (Or.inl (by rw [hk,odd_multiple_eq_of_le_double hP.pos hk0 hpk hkl hko]; ring))
  · by_cases hqk : Q ∣ k
    · have hn : ¬ P^2 ∣ A.card := by
        rw [hk,pow_two,mul_assoc]
        intro hd
        exact hpk ((hP.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hP.pos hd)).resolve_left
          (hP.coprime_iff_not_dvd.mp hc))
      have hcap := square_size_bound hP (m := Q^2*2) (by ring) A B h hn
      have hkl : k ≤ 2*Q := Nat.le_of_mul_le_mul_left (by
        rw [← hk]
        convert hcap using 1 <;> ring) (Nat.mul_pos hP.pos hQ.pos)
      exact Or.inr (Or.inr (Or.inl (by
        rw [hk,odd_multiple_eq_of_le_double hQ.pos hk0 hqk hkl hko]; ring)))
    · by_cases hk1 : k = 1
      · exact Or.inl (by rw [hk,hk1,mul_one])
      · exact (no_singleton_two_odd_coprime_excess hP hQ hPQ hP2 A B h hk ho
          (by omega) (hP.coprime_iff_not_dvd.mpr hpk) (hQ.coprime_iff_not_dvd.mpr hqk)
          hPlower hQlower hRlower).elim

/-- The largest odd size saturates the cofactor projection on each
member. The same order-two difference subgroup complements both. -/
theorem tiles_both_singleton_two_odd_saturated {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P^2*Q^2) (ho : ¬2 ∣ A.card) :
    Tiles _ A ∧ Tiles _ B := by
  let m := P^2*Q^2
  let : NeZero m := ⟨fun hm => (NeZero.ne (P^2*Q^2*2)) (by change m*2 = 0; simp [hm])⟩
  have hB : B.card = m := h.1.trans hs
  have hBo : ¬2 ∣ B.card := fun hd => ho (h.1 ▸ hd)
  obtain ⟨T,hT⟩ := common_complement_saturated_primePower_projection
    (e := 1) Nat.prime_two B hB hBo
  obtain ⟨U,hU⟩ := common_complement_saturated_primePower_projection
    (e := 1) Nat.prime_two A hs ho
  exact ⟨⟨T,hT A h⟩,⟨U,hU B (isSpectrum_swap h)⟩⟩

/-- The smallest odd radical size tiles on both sides relative to
the three lower spectral-to-tiling implications and the two exact
common-complement properties for a periodic quotient. -/
theorem tiles_both_singleton_two_odd_balanced {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : 2 < P) (hQ2 : 2 < Q)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q) (ho : Odd A.card)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPcommon : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (P*Q^2*2)), ∀ S : Finset (ZMod (P*Q^2*2)), IsSpectrum _ S C →
        ∀ x : ZMod (P*Q^2*2), ∃! p : ZMod (P*Q^2*2) × ZMod (P*Q^2*2),
          p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x)
    (hQcommon : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (P^2*Q*2)), ∀ S : Finset (ZMod (P^2*Q*2)), IsSpectrum _ S C →
        ∀ x : ZMod (P^2*Q*2), ∃! p : ZMod (P^2*Q*2) × ZMod (P^2*Q*2),
          p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles _ A ∧ Tiles _ B := by
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos hP.pos hQ.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have go (C D : Finset (ZMod (P^2*Q^2*2))) (hC : C.Nonempty) (hCD : IsSpectrum _ C D)
      (hc : D.card = P*Q) (ho' : Odd D.card)
      (ht : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial C) : Tiles _ C ∧ Tiles _ D := by
    rcases odd_balanced_singleton_two_top_zero_is_periodic hP hQ hPQ hP2 hQ2 D C
      (isSpectrum_swap hCD) hc ho' ht with hp | hq
    · exact tiles_both_of_torsion_closure_of_eq hP.pos
        (show P^2*Q^2*2 = (P*Q^2*2)*P by ring) C D hC hCD hp hPlower hPcommon
    · exact tiles_both_of_torsion_closure_of_eq hQ.pos
        (show P^2*Q^2*2 = (P^2*Q*2)*Q by ring) C D hC hCD hq hQlower hQcommon
  rcases full_mode_or_low_plane hP hQ Nat.prime_two hPQ hP2.ne' hQ2.ne' A B h hA with
    ht | ht | hplane | hplane
  · exact go A B hA h (h.1.symm ▸ hs) (h.1.symm ▸ ho) ht
  · exact (go B A hB (isSpectrum_swap h) hs ho ht).symm
  · exact (tiles_both_of_one_low_plane hP hQ Nat.prime_two B A hB (isSpectrum_swap h)
      hplane hPlower hQlower hRlower).symm
  · exact tiles_both_of_one_low_plane hP hQ Nat.prime_two A B hA h hplane hPlower hQlower hRlower

/-- For singleton two and odd size, the forward direction reduces to
just the two single-square sizes, relative to stated lower inputs. -/
theorem singleton_two_odd_tiles_or_single_square_size {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (ho : ¬2 ∣ A.card)
    (hPmiss : ∀ C : Finset (ZMod (Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQmiss : ∀ C : Finset (ZMod (P^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    (Tiles _ A ∧ Tiles _ B) ∨ A.card = P^2*Q ∨ A.card = P*Q^2 := by
  have hQ2 := hP2.trans hPQ
  by_cases hp : P ∣ A.card
  · by_cases hq : Q ∣ A.card
    · rcases singleton_two_odd_radical_size_candidates hP hQ hPQ hP2 A B hA h
        ho hp hq hPlower hQlower hRlower with hs | hs | hs | hs
      · have ho' := Nat.not_even_iff_odd.mp (fun he => ho (even_iff_two_dvd.mp he))
        exact Or.inl (tiles_both_singleton_two_balanced_without_common_package hP hQ hPQ.ne hP2 hQ2
          A B h hs ho' hPlower hQlower hRlower)
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hs)
      · exact Or.inl (tiles_both_singleton_two_odd_saturated A B h hs ho)
    · have hc : (Q*Q).Coprime (P^2*2) := by
        rw [← pow_two]
        exact (Nat.coprime_pow_primes 2 2 hQ hP hPQ.ne.symm).mul_right
          (by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hQ Nat.prime_two hQ2.ne')
      exact Or.inl (tiles_both_of_missing_odd_square_of_eq hQ hQ2 hc
        (by ring) A B hA h hq hQmiss)
  · have hc : (P*P).Coprime (Q^2*2) := by
      rw [← pow_two]
      exact (Nat.coprime_pow_primes 2 2 hP hQ hPQ.ne).mul_right
        (by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hP Nat.prime_two hP2.ne')
    exact Or.inl (tiles_both_of_missing_odd_square_of_eq hP hP2 hc
      (by ring) A B hA h hp hPmiss)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_odd_radical_size_candidates
#print axioms FugledeP2Q2R.tiles_both_singleton_two_odd_saturated
#print axioms FugledeP2Q2R.tiles_both_singleton_two_odd_balanced
#print axioms FugledeP2Q2R.singleton_two_odd_tiles_or_single_square_size
