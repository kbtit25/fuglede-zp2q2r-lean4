module
public import SingletonTwoForward
public import SubgroupMixedModes

public section
namespace FugledeP2Q2R

/-- Explicit smaller inputs for the singleton-two forward implication. -/
structure SingletonTwoForwardInputs (P Q : ℕ) : Prop where
  omitP : SingletonTwoLowerSpectralToTiles (Q^2*2)
  omitQ : SingletonTwoLowerSpectralToTiles (P^2*2)
  periodP : PeriodicDescentInputs (P*Q^2*2)
  periodQ : PeriodicDescentInputs (P^2*Q*2)
  periodTwo : PeriodicDescentInputs (P^2*Q^2)

theorem tiles_of_spectral_singleton_two {P Q : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty) (h : Spectral _ A)
    (lower : SingletonTwoForwardInputs P Q) : Tiles _ A := by
  let : NeZero (P^2*Q^2*2) :=
    ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)) (by decide)⟩
  have hp : 2 < P := lt_of_le_of_ne hP.two_le hP2.symm
  have hq : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
  obtain ⟨B,hB⟩ := h
  rcases hPQ.lt_or_gt with hlt | hlt
  · exact (tiles_both_singleton_two_forward hP hQ hlt hp A B hA hB
      lower.omitP lower.omitQ lower.periodP lower.periodQ lower.periodTwo).1
  · let e : P^2*Q^2*2 = Q^2*P^2*2 := by ring
    let A' := transportCyclicSet e A
    let B' := transportCyclicSet e B
    let : NeZero (Q^2*P^2*2) := ⟨fun hn => NeZero.ne (P^2*Q^2*2) (e.trans hn)⟩
    have hA' : A'.Nonempty := Finset.card_pos.mp ((transportCyclicSet_card e A).symm ▸
      Finset.card_pos.mpr hA)
    have hB' : IsSpectrum _ A' B' := (transportCyclicSet_spectrum e A B).mpr hB
    have hpkg : PeriodicDescentInputs (Q*P^2*2) := by
      rw [show Q*P^2*2 = P^2*Q*2 by ring]; exact lower.periodQ
    have hqpkg : PeriodicDescentInputs (Q^2*P*2) := by
      rw [show Q^2*P*2 = P*Q^2*2 by ring]; exact lower.periodP
    have h2pkg : PeriodicDescentInputs (Q^2*P^2) := by rw [mul_comm]; exact lower.periodTwo
    have ht := (tiles_both_singleton_two_forward hQ hP hlt hq A' B' hA' hB'
      lower.omitQ lower.omitP hpkg hqpkg h2pkg).1
    have trans (m n : ℕ) (he : m = n) (C : Finset (ZMod m)) :
        Tiles n (transportCyclicSet he C) → Tiles m C := by
      subst n
      exact id
    exact trans _ _ e A ht

/-- Both directions for the singleton-two modulus, explicitly relative to
the smaller forward inputs and the bounded two-prime T2 necessity input. -/
theorem spectral_iff_tiles_singleton_two_with_lower {P Q : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A : Finset (ZMod (P^2*Q^2*2))) (hA : A.Nonempty)
    (lower : SingletonTwoForwardInputs P Q)
    (hT2 : ∀ C : Finset (ZMod (P^2*Q^2)), Tiles _ C → MixedModesClosed C) :
    Spectral _ A ↔ Tiles _ A := by
  exact ⟨fun h => tiles_of_spectral_singleton_two hP hQ hPQ hP2 hQ2 A hA h lower,
    fun h => spectral_of_tile_of_twoPrime_T2 hP hQ Nat.prime_two hPQ hP2 hQ2 A h hT2⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_of_spectral_singleton_two
#print axioms FugledeP2Q2R.spectral_iff_tiles_singleton_two_with_lower
