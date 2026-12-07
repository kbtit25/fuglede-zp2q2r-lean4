module
public import OddSmallSingletonForward
public import OddLargestSingletonForwardDispatch
public import OddBalancedCrossedLargeClosure
public import SwappedPrimeCoordinates

public section
namespace FugledeP2Q2R

/-- Exact lower inputs for the all-odd forward direction. -/
structure OddForwardInputs (P Q R : ℕ) : Prop where
  omitP : ∀ C : Finset (ZMod (Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C
  omitQ : ∀ C : Finset (ZMod (P^2*R)), C.Nonempty → Spectral _ C → Tiles _ C
  periodP : PeriodicDescentInputs (P*Q^2*R)
  periodQ : PeriodicDescentInputs (P^2*Q*R)
  periodR : PeriodicDescentInputs (P^2*Q^2)

/-- All-odd forward proof, with the names of the two squared primes
ordered but no restriction on the singleton's position. -/
theorem tiles_of_odd_spectrum_forward_ordered {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hR3 : 3 ≤ R)
    (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (lower : OddForwardInputs P Q R) :
    Tiles _ A := by
  rcases hQR.lt_or_gt with hQr | hRq
  · rcases odd_largest_singleton_tiles_or_balanced_crossed hP hQ hR hP3 hPQ hQr A B hA h
      lower.omitP lower.omitQ lower.periodP lower.periodQ lower.periodR with hT | hres
    · exact hT
    obtain ⟨hs,ha,hb,har,hbr,hcross⟩ := hres
    rcases hcross with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact (tiles_both_odd_crossed_balanced_large_singleton hP hQ hR hP3 (hP3.trans hPQ.le)
        hPQ.ne (hPQ.trans hQr) hQr A B h hs ha hb hp hq har hbr
        lower.periodP lower.periodQ lower.periodR).1
    · exact (tiles_both_odd_crossed_balanced_large_singleton hP hQ hR hP3 (hP3.trans hPQ.le)
        hPQ.ne (hPQ.trans hQr) hQr B A (isSpectrum_swap h) (h.1.trans hs)
        hb ha hp hq hbr har lower.periodP lower.periodQ lower.periodR).2
  · exact tiles_of_spectrum_odd_small_singleton hP hQ hR hPQ hPR hRq hP3 hR3 A B hA h
      lower.omitP lower.omitQ lower.periodP lower.periodQ lower.periodR

/-- Every all-odd prime placement, with only the lower inputs above.
In particular no cardinality, Fourier-signature, or ordering hypothesis
is placed on the actual spectral set. -/
theorem tiles_of_odd_spectrum_forward {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hQ3 : 3 ≤ Q) (hR3 : 3 ≤ R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : Spectral _ A)
    (lower : OddForwardInputs P Q R) : Tiles _ A := by
  let : NeZero (P^2*Q^2*R) := ⟨mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)) hR.ne_zero⟩
  obtain ⟨B,h⟩ := h
  rcases hPQ.lt_or_gt with hlu | hlu
  · exact tiles_of_odd_spectrum_forward_ordered hP hQ hR hP3 hR3 hlu hPR hQR A B hA h lower
  · let e : P^2*Q^2*R = Q^2*P^2*R := by ring
    let A' := transportCyclicSet e A
    let B' := transportCyclicSet e B
    let : NeZero (Q^2*P^2*R) := ⟨fun hz => NeZero.ne (P^2*Q^2*R) (e.trans hz)⟩
    have hA' : A'.Nonempty := Finset.card_pos.mp ((transportCyclicSet_card e A).symm ▸ Finset.card_pos.mpr hA)
    have h' : IsSpectrum _ A' B' := (transportCyclicSet_spectrum e A B).mpr h
    have lP : PeriodicDescentInputs (Q*P^2*R) := by
      rw [show Q*P^2*R = P^2*Q*R by ring]; exact lower.periodQ
    have lQ : PeriodicDescentInputs (Q^2*P*R) := by
      rw [show Q^2*P*R = P*Q^2*R by ring]; exact lower.periodP
    have lR : PeriodicDescentInputs (Q^2*P^2) := by rw [mul_comm]; exact lower.periodR
    have ht := tiles_of_odd_spectrum_forward_ordered hQ hP hR hQ3 hR3 hlu hQR hPR A' B' hA' h'
      ⟨lower.omitQ,lower.omitP,lP,lQ,lR⟩
    have tr (m n : ℕ) (ee : m = n) (C : Finset (ZMod m)) :
        Tiles n (transportCyclicSet ee C) → Tiles m C := by subst n; exact id
    exact tr _ _ e A ht
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_of_odd_spectrum_forward
