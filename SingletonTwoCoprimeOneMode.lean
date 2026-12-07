module
public import SingletonTwoEvenCoprime
public import SingletonTwoBothPrimitiveAndDoubleZeroSplit
public import SingletonTwoTopNonzeroPlaneEven

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- At coprime excess, nonzero order two on just one member suffices.
Both primitive zeros ensure a paritywise separation of the lines on
that member; only the partner's cells need native parity-free injection. -/
theorem no_singleton_two_coprime_excess_of_one_nonzero_two_mode {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k) (hk : 2 < k) (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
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
  have hA : A.Nonempty := Finset.card_pos.mp (by
    rw [hs]; exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) (Nat.zero_lt_two.trans hk))
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have hnd := singleton_two_coprime_excess_not_dvd hs hk hkP hkQ
  by_cases hAp : NoCoordPlane (lowTriple P Q 2 '' (↑A : Set _))
  · by_cases hBp : NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _))
    · obtain ⟨hAt,hBt⟩ := singleton_two_both_top_zero_of_nonplanar hP hQ hP2.ne' hQ2.ne'
        A B h hAp hBp
      obtain ⟨hkcap,hAs⟩ := singleton_two_coprime_excess_pack_and_mode hP hQ hPQ hP2 A B h hs hk hkP hkQ
      have hsB : B.card = (P*Q)*k := h.1.trans hs
      have hsw := isSpectrum_swap h
      obtain ⟨_,hBs⟩ := singleton_two_coprime_excess_pack_and_mode hP hQ hPQ hP2 B A hsw hsB hk hkP hkQ
      obtain ⟨D,E,hDE,hu,hDp,hEq⟩ :=
        singleton_two_periodic_split_of_top_and_double_square_zero hP hQ A hAs hAt
      have step (p : ℕ) (hp : p ∣ n) : p • ((n / p : ℕ) : ZMod n) = 0 := by
        rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm p, Nat.div_mul_cancel hp, ZMod.natCast_self]
      by_cases hd : D.Nonempty
      · by_cases he : E.Nonempty
        · exact no_nontrivial_prime_part_split_of_coprime_size hP hQ hPQ hPn hQn hkcap hkP hkQ
            B A D E hsw hsB hd he hDE hu hDp hEq
            (singleton_two_joint_cell_mass_dvd hP hQ hPQ.ne hP2.ne' hQ2.ne' hPn hQn B A hsw hBs hA2)
        · have he : D = A := by rwa [Finset.not_nonempty_iff_eq_empty.mp he,Finset.union_empty] at hu
          exact hnd (card_dvd_of_periodic_spectrum enP hP.pos A B hA h
            (fun a ha => he ▸ hDp a (he.symm ▸ ha) _ (step P hPn)) hPlower)
      · have he : E = A := by rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hu
        exact hnd (card_dvd_of_periodic_spectrum enQ hQ.pos A B hA h
          (fun a ha => he ▸ hEq a (he.symm ▸ ha) _ (step Q hQn)) hQlower)
    · exact hnd (tiles_card_dvd A (tiles_both_of_one_low_plane hP hQ Nat.prime_two
        A B hA h hBp hPlower hQlower hRlower).1)
  · exact hnd (tiles_card_dvd A (tiles_both_of_one_low_plane hP hQ Nat.prime_two
      B A hB (isSpectrum_swap h) hAp hPlower hQlower hRlower).2)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_singleton_two_coprime_excess_of_one_nonzero_two_mode
