module

public import SingletonTwoActualBranch
public import LowPlaneClosure

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- With R=2, all odd coprime excess sizes PQk (k>1) are excluded
by the three explicit lower-group spectral-to-tiling implications. -/
theorem no_singleton_two_odd_coprime_excess {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k) (ho : ¬2 ∣ A.card)
    (hk : 1 < k) (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    False := by
  have ha : A.Nonempty := Finset.card_pos.mp (by
    rw [hs]; exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) (Nat.zero_lt_one.trans hk))
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  have hnd := singleton_two_odd_coprime_size_not_dvd hs ho hk hkP hkQ
  have hQ2 := hP2.trans hPQ
  rcases full_mode_or_low_plane hP hQ Nat.prime_two hPQ.ne hP2.ne' hQ2.ne'
    A B h ha with ht | ht | hplane | hplane
  · exact no_odd_coprime_excess_at_singleton_two_top_zero hP hQ hPQ hP2 B A
      (isSpectrum_swap h) (h.1.symm ▸ hs) (h.1.symm ▸ ho) hk hkP hkQ ht hPlower hQlower
  · exact no_odd_coprime_excess_at_singleton_two_top_zero hP hQ hPQ hP2 A B
      h hs ho hk hkP hkQ ht hPlower hQlower
  · exact hnd (tiles_card_dvd A (tiles_both_of_one_low_plane hP hQ Nat.prime_two
      B A hb (isSpectrum_swap h) hplane hPlower hQlower hRlower).2)
  · exact hnd (tiles_card_dvd A (tiles_both_of_one_low_plane hP hQ Nat.prime_two
      A B ha h hplane hPlower hQlower hRlower).1)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_singleton_two_odd_coprime_excess
