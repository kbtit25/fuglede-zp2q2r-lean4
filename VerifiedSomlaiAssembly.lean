module

public import SomlaiOneSquareEvenFinal
public import ProperSubmodulusNecessity

public section

namespace FugledeP2Q2R

/-- Only the bare cyclic two-square implication remains to be supplied at this interface. -/
@[expose] def TwoSquareForwardClaim : Prop :=
  ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
    ∀ A : Finset (ZMod (P^2*Q^2)), A.Nonempty → Spectral _ A → Tiles _ A

theorem full_claim_of_two_square_forward (h : TwoSquareForwardClaim) : FullClaim :=
  full_claim_of_proper_forward_bare_inputs
    ⟨fun _ _ _ hP hQ hR hPQ hPR hQR A hA hS =>
      tiles_of_spectral_one_square_three_primes hP hQ hR hPQ hPR hQR A hA hS, h⟩

theorem full_claim_iff_two_square_forward : FullClaim ↔ TwoSquareForwardClaim :=
  ⟨fun h => (full_claim_iff_proper_forward_bare_inputs.mp h).twoSquares,
    full_claim_of_two_square_forward⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.full_claim_of_two_square_forward
#print axioms FugledeP2Q2R.full_claim_iff_two_square_forward
