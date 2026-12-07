module
public import LowerTwoSquaresCanonicalComplement
public import BoundedTwoSquareMixedInterface
public import LowerTwoSquaresCommonSpectrumSignature
public import LowerTwoSquaresPartnersCommonSpectrum

public section
namespace FugledeP2Q2R

/-- Equality of the pure signatures of two actual tiles with a common
spectrum, phrased as a separately checkable local statement. -/
def TwoSquareCommonSpectrumSignature (m p q : ℕ) : Prop :=
  ∀ (A B C : Finset (ZMod m)), Tiles m A → Tiles m B →
    IsSpectrum m A C → IsSpectrum m B C →
    primaryLevels p A = primaryLevels p B ∧ primaryLevels q A = primaryLevels q B

private theorem two_square_periodic_descent_of_supplied_mixed_and_signature_mul {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (lower : ∀ A : Finset (ZMod ((p*p)*(q*q))), A.Nonempty → Spectral _ A → Tiles _ A)
    (mixed : ∀ A : Finset (ZMod ((p*p)*(q*q))), Tiles _ A → MixedModesClosed A)
    (signature : TwoSquareCommonSpectrumSignature ((p*p)*(q*q)) p q) :
    PeriodicDescentInputs ((p*p)*(q*q)) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let : NeZero ((p*p)*(q*q)) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨lower,?_⟩
  intro C hC hspec
  obtain ⟨A,hCA⟩ := hspec
  have hAC := isSpectrum_swap hCA
  have hA : A.Nonempty := Finset.card_pos.mp (hCA.1.symm ▸ Finset.card_pos.mpr hC)
  have htA := lower A hA ⟨C,hAC⟩
  refine ⟨twoSquareCanonicalComplement p q hp hq (primaryLevels p A) (primaryLevels q A),?_⟩
  intro B hBC
  have hB : B.Nonempty := Finset.card_pos.mp (hBC.1 ▸ Finset.card_pos.mpr hC)
  have htB := lower B hB ⟨C,hBC⟩
  obtain ⟨hP,hQ⟩ := signature A B C htA htB hAC hBC
  rw [hP,hQ]
  exact two_square_canonical_complement_exact hp hq hpq B htB (mixed B htB)

/-- The shared-complement part of the proper two-square input follows
from the explicitly identified lower theorem and signature facts. -/
theorem two_square_periodic_descent_of_supplied_mixed_and_signature {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (lower : ∀ A : Finset (ZMod (p^2*q^2)), A.Nonempty → Spectral _ A → Tiles _ A)
    (mixed : ∀ A : Finset (ZMod (p^2*q^2)), Tiles _ A → MixedModesClosed A)
    (signature : TwoSquareCommonSpectrumSignature (p^2*q^2) p q) :
    PeriodicDescentInputs (p^2*q^2) := by
  let P (m : ℕ) := (∀ A : Finset (ZMod m), A.Nonempty → Spectral _ A → Tiles _ A) →
    (∀ A : Finset (ZMod m), Tiles _ A → MixedModesClosed A) →
    TwoSquareCommonSpectrumSignature m p q → PeriodicDescentInputs m
  have h : P (p^2*q^2) :=
    (show (p*p)*(q*q)=p^2*q^2 by ring) ▸
      (show P ((p*p)*(q*q)) from two_square_periodic_descent_of_supplied_mixed_and_signature_mul hp hq hpq)
  exact h lower mixed signature

/-- Conditions on the proper moduli, separated from the original-group
proof. No periodic-common-complement provider is assumed here. -/
structure ProperBareInputs : Prop where
  oneSquareThreePrimes : ∀ (P Q R : ℕ), Nat.Prime P → Nat.Prime Q → Nat.Prime R →
    P ≠ Q → P ≠ R → Q ≠ R →
    ∀ A : Finset (ZMod (P^2*Q*R)), A.Nonempty → Spectral _ A → Tiles _ A
  twoSquares : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
    ∀ A : Finset (ZMod (P^2*Q^2)), A.Nonempty → Spectral _ A → Tiles _ A
  twoSquaresMixed : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
    ∀ A : Finset (ZMod (P^2*Q^2)), Tiles _ A → TwoSquareMixedFlags P Q A

theorem full_claim_of_proper_bare_inputs (h : ProperBareInputs) : FullClaim := by
  have hMix (P Q : ℕ) (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
      (A : Finset (ZMod (P^2*Q^2))) (hA : Tiles _ A) : MixedModesClosed A :=
    (mixedModesClosed_iff_twoSquareMixedFlags hP hQ hPQ A).mpr (h.twoSquaresMixed P Q hP hQ hPQ A hA)
  exact full_claim_of_explicit_pending_inputs
    ⟨⟨h.oneSquareThreePrimes,
        fun P Q hP hQ hPQ => two_square_periodic_descent_of_supplied_mixed_and_signature hP hQ hPQ
          (h.twoSquares P Q hP hQ hPQ) (hMix P Q hP hQ hPQ) (by
            intro A B C htA htB hAC hBC
            let : NeZero (P^2*Q^2) := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)⟩
            exact twoSquares_tiles_commonSpectrum_primaryLevels_unordered hP hQ hPQ A B C hAC hBC htA htB)⟩,
      hMix⟩

/-- The alternate reverse route through common spectra is also obtained
from the bounded mixed-order input, without any new external premise. -/
theorem proper_common_spectra_of_two_square_flags
    (h : ProperBareInputs) {P Q : ℕ} (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hPQ : P ≠ Q) : CommonSpectrumForTilePartners (P^2*Q^2) :=
  common_spectrum_for_two_square_tile_partners_of_mixed_modes hP hQ hPQ
    (fun A hA => (mixedModesClosed_iff_twoSquareMixedFlags hP hQ hPQ A).mpr
      (h.twoSquaresMixed P Q hP hQ hPQ A hA))

/-- The only unprovided inputs are now the two genuine forward
implications on the proper smaller moduli. -/
structure ProperForwardBareInputs : Prop where
  oneSquareThreePrimes : ∀ (P Q R : ℕ), Nat.Prime P → Nat.Prime Q → Nat.Prime R →
    P ≠ Q → P ≠ R → Q ≠ R →
    ∀ A : Finset (ZMod (P^2*Q*R)), A.Nonempty → Spectral _ A → Tiles _ A
  twoSquares : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
    ∀ A : Finset (ZMod (P^2*Q^2)), A.Nonempty → Spectral _ A → Tiles _ A

theorem full_claim_of_proper_forward_bare_inputs (h : ProperForwardBareInputs) : FullClaim :=
  full_claim_of_proper_bare_inputs
    ⟨h.oneSquareThreePrimes, h.twoSquares, fun P Q hP hQ hPQ A hA => twoSquareMixedFlags_of_tiles (P := P) (Q := Q) hP hQ hPQ A hA⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.two_square_periodic_descent_of_supplied_mixed_and_signature
#print axioms FugledeP2Q2R.full_claim_of_proper_bare_inputs

#print axioms FugledeP2Q2R.proper_common_spectra_of_two_square_flags

#print axioms FugledeP2Q2R.full_claim_of_proper_forward_bare_inputs
