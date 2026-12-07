module
public import ConditionalFullAssembly
public import BoundedTwoSquareNecessity

public section
open Polynomial
open scoped BigOperators
namespace FugledeP2Q2R

/-- Integration using the exact four potential mixed-order implications
of tiles in the proper two-square subgroup. This does not provide those implications. -/
theorem full_claim_of_proper_forward_and_two_square_flags
    (lower : ProperForwardInputs)
    (mixed : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → P ≠ Q →
      ∀ A : Finset (ZMod (P^2*Q^2)), Tiles _ A → TwoSquareMixedFlags P Q A) : FullClaim :=
  full_claim_of_explicit_pending_inputs
    ⟨lower,fun P Q hP hQ hPQ C hc =>
      (mixedModesClosed_iff_twoSquareMixedFlags hP hQ hPQ C).mpr (mixed P Q hP hQ hPQ C hc)⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.full_claim_of_proper_forward_and_two_square_flags
