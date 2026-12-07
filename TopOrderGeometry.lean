module

public import TopOrderReduction
public import Fuglede.Zp2q2r.Combinatorics

/-! Reuse of the original three-line/cube dichotomy for the actual spectral predicate. -/

public section

namespace FugledeP2Q2R

open Fuglede.Zp2q2r Polynomial

theorem lowTriple_geometry_of_missing_top {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (h : IsSpectrum (P ^ 2 * Q ^ 2 * R) A B)
    (hTop : ¬ cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hB : B.Nonempty) :
    let S := lowTriple P Q R '' (↑B : Set (ZMod (P ^ 2 * Q ^ 2 * R)))
    (¬ NoCoordPlane S) ∨ IsType1Cross S ∨ IsType2Tetrahedron S := by
  dsimp
  by_cases hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))
  · right
    apply hilton_milner_dichotomy (Set.image_nonempty.mpr (Finset.coe_nonempty.mpr hB)) _ hplane
    rintro x ⟨b, hb, rfl⟩ y ⟨c, hc, rfl⟩
    exact lowTriple_agree_of_missing_top hP hQ hR A B h hTop b hb c hc
  · exact Or.inl hplane

end FugledeP2Q2R
