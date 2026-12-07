module
public import OddCoordinatesDispatch
public import EvenSquaredOddNondivisorBothTop
public import LowPlaneClosure
public import SwappedPrimeCoordinates

public section
open Polynomial
namespace FugledeP2Q2R

/-- Only the two balanced sizes survive when 2 is a squared prime,
after the actual odd-coordinate and proper-coset reductions. -/
theorem even_squared_tiles_or_odd_even_balanced {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hQmiss : ∀ C : Finset (ZMod (2^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (h2lower : ∀ C : Finset (ZMod (2*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (2^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (2^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∨ A.card = Q*R ∨ A.card = 2*Q*R := by
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hq : Q ∣ A.card
  · by_cases hr : R ∣ A.card
    · by_cases hev : 2 ∣ A.card
      · rcases small_cardinality_reduction Nat.prime_two hQ hR hQ2 hR2.ne hQR A B hA h
          hev hq hr with hT | ⟨k,hk,hk2,hcard⟩
        · exact Or.inl hT
        · have he : k = 1 := by omega
          exact Or.inr (Or.inr (by simpa only [he,mul_one] using hcard))
      · let e : 2^2*Q^2*R = Q^2*R*2^2 := by ring
        let A' := transportCyclicSet e A
        let B' := transportCyclicSet e B
        have ha' : A'.card = A.card := transportCyclicSet_card e A
        have hA' : A'.Nonempty := Finset.card_pos.mp (ha'.symm ▸ Finset.card_pos.mpr hA)
        have hB' : IsSpectrum _ A' B' := (transportCyclicSet_spectrum e A B).mpr h
        rcases even_square_odd_cardinality_reduction hQ hR hQR A' B' hA' hB'
          (ha'.symm ▸ hev) (ha'.symm ▸ hq) (ha'.symm ▸ hr) with hT | ⟨k,hk,hkQ,hko,hcard⟩
        · have transport (n m : ℕ) (he : n = m) (C : Finset (ZMod n)) :
              Tiles m (transportCyclicSet he C) → Tiles n C := by subst m; exact id
          exact Or.inl (transport _ _ e A hT)
        · rw [ha'] at hcard
          by_cases hk1 : k = 1
          · exact Or.inr (Or.inl (by simpa only [hk1,mul_one] using hcard))
          · have hk3 : 2 < k := by
              have hk2 : k ≠ 2 := fun hh => hko (hh ▸ dvd_rfl)
              omega
            have hodd : Odd A.card := Nat.not_even_iff_odd.mp
              (fun hh => hev (even_iff_two_dvd.mp hh))
            have ⟨hAt,hBt⟩ := even_square_odd_nondivisor_modes_nonzero_of_lower hQ hR hQ2.ne hR2.ne
              hQR A B h hev (hcard.trans (by ring)) hk3 hkQ hQlower
            rcases full_mode_or_low_plane Nat.prime_two hQ hR hQ2.ne hR2.ne hQR A B h hA with
              ha | hb | ha | hb
            · exact (hAt ha).elim
            · exact (hBt hb).elim
            · exact Or.inl (tiles_both_of_one_low_plane Nat.prime_two hQ hR B A hB
                (isSpectrum_swap h) ha h2lower hQlower hRlower).2
            · exact Or.inl (tiles_both_of_one_low_plane Nat.prime_two hQ hR A B hA h
                hb h2lower hQlower hRlower).1
    · exact Or.inl (tiles_of_missing_odd_R Nat.prime_two hQ hR hR2.ne hQR hR2
        A B hA h hr hRlower)
  · have hc : (Q*Q).Coprime (2^2*R) := by
      rw [← pow_two]
      exact (Nat.coprime_pow_primes 2 2 hQ Nat.prime_two hQ2.ne').mul_right
        (by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hQ hR hQR)
    exact Or.inl ((tiles_both_of_missing_odd_square_of_eq hQ hQ2 hc (by ring)
      A B hA h hq hQmiss).1)
end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_squared_tiles_or_odd_even_balanced
