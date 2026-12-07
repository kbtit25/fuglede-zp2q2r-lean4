module
public import OddAllForward
public import SingletonTwoAPI
public import EvenSquaredBalancedFinish
public import SubgroupMixedModes
public import LowerPrimeSquareSingleton
public import ReverseCommonSpectrumBridge
public import LowerOneSquareThreePrimesComplements

public section
namespace FugledeP2Q2R

/-- The proper moduli used by the forward proof alone.
This is an explicit interface, not an assertion that the inputs hold. -/
structure ProperForwardInputs : Prop where
  oneSquareThreePrimes : ∀ (P Q R : ℕ), Nat.Prime P → Nat.Prime Q → Nat.Prime R →
    P ≠ Q → P ≠ R → Q ≠ R →
    ∀ A : Finset (ZMod (P^2*Q*R)), A.Nonempty → Spectral _ A → Tiles _ A
  twoSquares : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
    PeriodicDescentInputs (P^2*Q^2)

/-- The common complement on a one-square three-prime group is now
proved from its bare lower spectral-to-tiling input. -/
theorem ProperForwardInputs.oneSquarePeriodic
    (lower : ProperForwardInputs) (P Q R : ℕ)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) : PeriodicDescentInputs (P^2*Q*R) :=
  lower_one_square_three_primes_periodic_descent_inputs hP hQ hR hPQ hPR hQR
    (lower.oneSquareThreePrimes P Q R hP hQ hR hPQ hPR hQR)

/-- The independent reverse proof needs only the indicated bounded mixed closure. -/
structure ProperModulusInputs : Prop extends ProperForwardInputs where
  twoSquaresMixed : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
    ∀ C : Finset (ZMod (P^2*Q^2)), Tiles _ C → MixedModesClosed C

/-- Assemble the parity placements in the forward direction, relative
only to the stated proper modulus inputs. No local parity, order, size or mode cases remain. -/
theorem conditional_full_forward
    (lower : ProperForwardInputs)
    {P Q R : ℕ} (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A : Finset (ZMod (P^2*Q^2*R))) (hn : A.Nonempty) (hs : Spectral _ A) : Tiles _ A := by
  have input (q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (hq2 : 2 < q) (hr2 : 2 < r)
      (hqr : q ≠ r) : EvenSquaredForwardInputs q r := by
    refine ⟨(lower_prime_square_singleton_periodic_descent_inputs Nat.prime_two hr hr2.ne).spectralTile,
      ?_, lower.oneSquarePeriodic 2 q r Nat.prime_two hq hr hq2.ne hr2.ne hqr,
      lower.twoSquares 2 q Nat.prime_two hq hq2.ne⟩
    rw [mul_comm 2 (q^2)]
    exact lower.oneSquarePeriodic q 2 r hq Nat.prime_two hr hq2.ne' hqr hr2.ne
  by_cases hP2 : P = 2
  · subst P
    have hq := lt_of_le_of_ne hQ.two_le hPQ
    have hr := lt_of_le_of_ne hR.two_le hPR
    exact tiles_of_even_squared_spectrum_forward hQ hR hq hr hQR A hn hs
      (input Q R hQ hR hq hr hQR)
  · by_cases hQ2 : Q = 2
    · subst Q
      have hp := lt_of_le_of_ne hP.two_le (fun he => hP2 he.symm)
      have hr := lt_of_le_of_ne hR.two_le hQR
      let e : P^2*2^2*R = 2^2*P^2*R := by ring
      let A' := transportCyclicSet e A
      have hA' : A'.Nonempty := Finset.card_pos.mp ((transportCyclicSet_card e A).symm ▸
        Finset.card_pos.mpr hn)
      obtain ⟨B,hB⟩ := hs
      have hs' : Spectral _ A' := ⟨transportCyclicSet e B, (transportCyclicSet_spectrum e A B).mpr hB⟩
      have hT := tiles_of_even_squared_spectrum_forward hP hR hp hr hPR A' hA' hs'
        (input P R hP hR hp hr hPR)
      have tr (m n : ℕ) (he : m = n) (C : Finset (ZMod m)) :
          Tiles n (transportCyclicSet he C) → Tiles m C := by subst n; exact id
      exact tr _ _ e A hT
    · have hleft : PeriodicDescentInputs (P*Q^2*R) := by
        rw [mul_comm P (Q^2)]
        exact lower.oneSquarePeriodic Q P R hQ hP hR hPQ.symm hQR hPR
      have hright := lower.oneSquarePeriodic P Q R hP hQ hR hPQ hPR hQR
      have hTwo := lower.twoSquares P Q hP hQ hPQ
      have omP := (lower_prime_square_singleton_periodic_descent_inputs hQ hR hQR).spectralTile
      have omQ := (lower_prime_square_singleton_periodic_descent_inputs hP hR hPR).spectralTile
      by_cases hR2 : R = 2
      · subst R
        exact tiles_of_spectral_singleton_two hP hQ hPQ hP2 hQ2 A hn hs ⟨omP,omQ,hleft,hright,hTwo⟩
      · exact tiles_of_odd_spectrum_forward hP hQ hR
          (lt_of_le_of_ne hP.two_le (fun he => hP2 he.symm)) (lt_of_le_of_ne hQ.two_le (fun he => hQ2 he.symm))
          (lt_of_le_of_ne hR.two_le (fun he => hR2 he.symm)) hPQ hPR hQR A hn hs ⟨omP,omQ,hleft,hright,hTwo⟩

/-- Conditional assembly at the exact original Fourier statement.
The proper modulus package is an explicit input, not an axiom.
In particular this declaration is not a proof of FullClaim alone. -/
theorem full_claim_of_explicit_pending_inputs
    (lower : ProperModulusInputs) : FullClaim := by
  intro P Q R hP hQ hR hPQ hPR hQR A hA
  exact ⟨conditional_full_forward lower.toProperForwardInputs hP hQ hR hPQ hPR hQR A hA,
    fun h => spectral_of_tile_of_twoPrime_T2 hP hQ hR hPQ hPR hQR A h
      (lower.twoSquaresMixed P Q hP hQ hPQ)⟩


/-- The exact Fourier claim can also be assembled from a common-spectrum
theorem for two-square tilings. This is an alternative explicit
obligation, not a claim that a common-spectrum provider is installed. -/
theorem full_claim_of_proper_forward_and_common_spectra
    (lower : ProperForwardInputs)
    (common : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
      CommonSpectrumForTilePartners (P^2*Q^2)) : FullClaim := by
  intro P Q R hP hQ hR hPQ hPR hQR A hA
  refine ⟨conditional_full_forward lower hP hQ hR hPQ hPR hQR A hA, ?_⟩
  intro ht
  let M := P^2*Q^2
  let : NeZero M := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (M*R) := ⟨mul_ne_zero (NeZero.ne M) hR.ne_zero⟩
  have hc : M.Coprime R := by
    simpa only [M,pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  exact spectral_of_tile_from_common_spectra hR hc A ht (common P Q hP hQ hPQ)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.conditional_full_forward
#print axioms FugledeP2Q2R.full_claim_of_explicit_pending_inputs

#print axioms FugledeP2Q2R.full_claim_of_proper_forward_and_common_spectra
