module

public import VerifiedSomlaiAssembly
public import MalikiosisTwoSquaresForward

public section

namespace FugledeP2Q2R

/-- The exact, unconditional finite cyclic Fuglede result at modulus P²Q²R. -/
theorem fuglede_p2q2r : FullClaim :=
  full_claim_of_two_square_forward
    (fun _ _ hP hQ hPQ A hA hS => tiles_of_spectral_cyclic_two_squares hP hQ hPQ A hA hS)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.fuglede_p2q2r
