module
public import SingletonTwoOddSizes
public import SingletonTwoSingleSquareMixed
public import SingletonTwoTopNonzeroPlane
public import SwappedPrimeCoordinates

public section
open Polynomial
namespace FugledeP2Q2R

abbrev SingletonTwoLowerSpectralToTiles (n : ℕ) : Prop :=
  ∀ C : Finset (ZMod n), C.Nonempty → Spectral n C → Tiles n C

abbrev SingletonTwoLowerCommonComplement (n : ℕ) : Prop :=
  ∀ C : Finset (ZMod n), C.Nonempty → Spectral n C →
    ∃ T : Finset (ZMod n), ∀ S : Finset (ZMod n), IsSpectrum n S C →
      ∀ x : ZMod n, ∃! p : ZMod n × ZMod n, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2=x

theorem tiles_both_singleton_two_single_square {s t : ℕ}
    [NeZero (s^2*t^2*2)]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hs2 : 2 < s) (ht2 : 2 < t) (hst : s ≠ t)
    (A B : Finset (ZMod (s^2*t^2*2))) (h : IsSpectrum _ A B)
    (ha : A.card = s^2*t) (ho : ¬2 ∣ A.card)
    (hsl : SingletonTwoLowerSpectralToTiles (s*t^2*2)) (htl : SingletonTwoLowerSpectralToTiles (s^2*t*2))
    (h2l : SingletonTwoLowerSpectralToTiles (s^2*t^2))
    (hsc : SingletonTwoLowerCommonComplement (s*t^2*2)) :
    Tiles _ A ∧ Tiles _ B := by
  have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ Nat.mul_pos (pow_pos hs.pos 2) ht.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases htA : cyclotomic (s^2*t^2*2) ℤ ∣ maskPolynomial A
  · by_cases htB : cyclotomic (s^2*t^2*2) ℤ ∣ maskPolynomial B
    · have ho' := Nat.not_even_iff_odd.mp (fun he => ho (even_iff_two_dvd.mp he))
      exact tiles_both_singleton_two_single_square_both_tops hs ht hs2 ht2 hst A B h ha ho'
        htA htB hsl hsc
    · have hplane := singleton_two_odd_primitive_nonzero_forces_plane hs ht hs2.ne' ht2.ne'
        B A (isSpectrum_swap h) (h.1.symm ▸ ho) htB
      exact (tiles_both_of_one_low_plane hs ht Nat.prime_two B A hB
        (isSpectrum_swap h) hplane hsl htl h2l).symm
  · have hplane := singleton_two_odd_primitive_nonzero_forces_plane hs ht hs2.ne' ht2.ne'
      A B h ho htA
    exact tiles_both_of_one_low_plane hs ht Nat.prime_two A B hA h hplane hsl htl h2l

private theorem transport_tiles_iff {m n : ℕ} (e : m = n) (A : Finset (ZMod m)) :
    Tiles n (transportCyclicSet e A) ↔ Tiles m A := by
  subst n
  rfl

/-- Full odd-cardinality branch for singleton two, with only the five
specified smaller spectral-to-tiling results and the two prime-period
common-complement results actually consumed in the single-square cases. -/
theorem tiles_both_singleton_two_odd_size {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (ho : ¬2 ∣ A.card)
    (hPmiss : SingletonTwoLowerSpectralToTiles (Q^2*2)) (hQmiss : SingletonTwoLowerSpectralToTiles (P^2*2))
    (hPlow : SingletonTwoLowerSpectralToTiles (P*Q^2*2)) (hQlow : SingletonTwoLowerSpectralToTiles (P^2*Q*2))
    (hRlow : SingletonTwoLowerSpectralToTiles (P^2*Q^2))
    (hPc : SingletonTwoLowerCommonComplement (P*Q^2*2)) (hQc : SingletonTwoLowerCommonComplement (P^2*Q*2)) :
    Tiles _ A ∧ Tiles _ B := by
  have hQ2 := hP2.trans hPQ
  rcases singleton_two_odd_tiles_or_single_square_size hP hQ hPQ hP2
    A B hA h ho hPmiss hQmiss hPlow hQlow hRlow with hT | hPsize | hQsize
  · exact hT
  · exact tiles_both_singleton_two_single_square hP hQ hP2 hQ2 hPQ.ne A B h hPsize ho
      hPlow hQlow hRlow hPc
  · let e : P^2*Q^2*2 = Q^2*P^2*2 := by ring
    let A' := transportCyclicSet e A
    let B' := transportCyclicSet e B
    let : NeZero (Q^2*P^2*2) := ⟨fun hn => NeZero.ne (P^2*Q^2*2) (e.trans hn)⟩
    have h' : IsSpectrum _ A' B' := (transportCyclicSet_spectrum e A B).mpr h
    have hs' : A'.card = Q^2*P := by rw [show A'.card = A.card from transportCyclicSet_card e A,hQsize,mul_comm]
    have ho' : ¬2 ∣ A'.card := by rwa [show A'.card = A.card from transportCyclicSet_card e A]
    have hsl : SingletonTwoLowerSpectralToTiles (Q*P^2*2) := by
      rw [show Q*P^2*2 = P^2*Q*2 by ring]; exact hQlow
    have htl : SingletonTwoLowerSpectralToTiles (Q^2*P*2) := by
      rw [show Q^2*P*2 = P*Q^2*2 by ring]; exact hPlow
    have hrl : SingletonTwoLowerSpectralToTiles (Q^2*P^2) := by rw [mul_comm]; exact hRlow
    have hsc : SingletonTwoLowerCommonComplement (Q*P^2*2) := by
      rw [show Q*P^2*2 = P^2*Q*2 by ring]; exact hQc
    obtain ⟨hAt,hBt⟩ := tiles_both_singleton_two_single_square hQ hP hQ2 hP2 hPQ.ne.symm
      A' B' h' hs' ho' hsl htl hrl hsc
    exact ⟨(transport_tiles_iff e A).mp hAt,(transport_tiles_iff e B).mp hBt⟩
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_singleton_two_single_square
#print axioms FugledeP2Q2R.tiles_both_singleton_two_odd_size
