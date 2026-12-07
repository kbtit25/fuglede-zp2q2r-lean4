module

public import SwappedPrimeCoordinates
public import LoneTopLargeMissingPrime
public import LargeNondivisorDispatch
public import LowPlaneClosure
public import OddSingletonRadicalDispatch

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- Mirror of the large missing-P exclusion; the underlying modulus
and integral mask are unchanged by exchanging the squared primes. -/
theorem not_large_lone_top_of_missing_Q {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ3 : 3 ≤ Q) (hR3 : 3 ≤ R) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hvP : ¬P^2 ∣ A.card)
    (hcard : 2*(P*Q*R) ≤ A.card)
    (hAtop : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hmissQ : ¬cyclotomic Q ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) : False := by
  have he : P^2*Q^2*R = Q^2*P^2*R := by ring
  let : NeZero (Q^2*P^2*R) := ⟨fun hz => (NeZero.ne (P^2*Q^2*R)) (he.trans hz)⟩
  refine not_large_lone_top_of_missing_P hQ hP hR hQ3 hR3 hPQ.symm hQR hPR
    (transportCyclicSet he A) (transportCyclicSet he B)
    ((transportCyclicSet_spectrum he A B).mpr h) ?_ ?_ ?_ ?_ ?_
    (noPlane_swap_squared_primes B he hplane)
  · simpa only [transportCyclicSet_card] using hvP
  · simpa only [transportCyclicSet_card, mul_comm Q P] using hcard
  · simpa only [transportCyclicSet_mask, ← he] using hAtop
  · simpa only [transportCyclicSet_mask, ← he] using hBtop
  · simpa only [transportCyclicSet_mask] using hmissQ

/-- No proper-coset-free spectral pair exists at the large all-odd
radical multiples without a squared cardinal factor. The two
smaller-group spectral tiling implications are the only external
inputs to this branch; no common-complement theorem is assumed. -/
theorem no_plane_free_odd_large_nondivisor {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hQ3 : 3 ≤ Q) (hR3 : 3 ≤ R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hPval : ¬P^2 ∣ A.card) (hQval : ¬Q^2 ∣ A.card)
    (hlarge : P*Q*R < A.card) (hm : P*Q*R ∣ A.card)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C) : False := by
  have hcard : 2*(P*Q*R) ≤ A.card := by
    obtain ⟨k,hk⟩ := hm
    have hk2 : 2 ≤ k := by
      by_contra! hn
      interval_cases k <;> simp [hk] at hlarge
    rw [hk, mul_comm 2]
    exact Nat.mul_le_mul_left _ hk2
  rcases lone_top_signature_of_large_multiple_without_squared_factors hP hQ hR hR3 hPQ hPR hQR
    A B h hPval hQval hlarge hm hNoA hNoB hPlower hQlower with
      ⟨ha,hb,hp | hq⟩ | ⟨hb,ha,hp | hq⟩
  · exact not_large_lone_top_of_missing_P hP hQ hR hP3 hR3 hPQ hPR hQR A B h
      hQval hcard ha hb hp hNoB
  · exact not_large_lone_top_of_missing_Q hP hQ hR hQ3 hR3 hPQ hPR hQR A B h
      hPval hcard ha hb hq hNoB
  · exact not_large_lone_top_of_missing_P hP hQ hR hP3 hR3 hPQ hPR hQR B A (isSpectrum_swap h)
      (h.1.symm ▸ hQval) (h.1.symm ▸ hcard) hb ha hp hNoA
  · exact not_large_lone_top_of_missing_Q hP hQ hR hQ3 hR3 hPQ hPR hQR B A (isSpectrum_swap h)
      (h.1.symm ▸ hPval) (h.1.symm ▸ hcard) hb ha hq hNoA

/-- For all-odd radical-divisible spectral pairs, the remaining
cardinality with no established tiling must be exactly the radical,
relative to the named lower spectral-to-tiling implications. -/
theorem odd_radical_divisible_tiles_or_balanced {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hR3 : 3 ≤ R) (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hp : P ∣ A.card) (hq : Q ∣ A.card) (hr : R ∣ A.card)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles (P^2*Q^2*R) A ∨ A.card = P*Q*R := by
  rcases odd_singleton_radical_size_dispatch hP hQ hR hPQ hPR hQR hR3
    A B hA h hp hq hr hPlower hQlower hRlower with hT | hbalanced |
      ⟨k,hk,_,hm,hpv,hqv,hnoA,hnoB,_⟩
  · exact Or.inl hT
  · exact Or.inr hbalanced
  · have hlarge : P*Q*R < A.card := by
      rw [hm]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < k by omega)
        (Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
    exact (no_plane_free_odd_large_nondivisor hP hQ hR hP3 (hP3.trans hPQ.le) hR3
      hPQ.ne hPR hQR A B h hpv hqv hlarge ⟨k,hm⟩ hnoA hnoB hPlower hQlower).elim

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_plane_free_odd_large_nondivisor

#print axioms FugledeP2Q2R.odd_radical_divisible_tiles_or_balanced
