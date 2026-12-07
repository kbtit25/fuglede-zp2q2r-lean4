module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Statement-only staging for the full finite cyclic Fuglede result

This module does not prove the main proposition. The definitions mention neither
certificate data nor conditions on allowable cardinalities or Fourier zeros.
-/

@[expose] public section

open scoped BigOperators

namespace FugledeP2Q2R

/-- The standard cyclic character kernel. The proposition considered below
only uses this definition at strictly positive moduli. -/
noncomputable def character (n : ℕ) (x b : ZMod n) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x * b).val : ℂ) / (n : ℂ))

/-- An orthogonal family of distinct characters of size exactly that of the set. -/
def Spectral (n : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∃ B : Finset (ZMod n), B.card = A.card ∧
    ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (∑ x ∈ A, character n x (b - b')) = 0

/-- Translational tiling with a unique representation for every point. -/
def Tiles (n : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∃ T : Finset (ZMod n), ∀ x : ZMod n,
    ∃! p : ZMod n × ZMod n, p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x

/-- The exact target statement, intentionally declared as a proposition,
not as an assertion or as an admitted theorem. -/
def FullClaim : Prop :=
  ∀ P Q R : ℕ, Nat.Prime P → Nat.Prime Q → Nat.Prime R →
    P ≠ Q → P ≠ R → Q ≠ R →
    ∀ A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)), A.Nonempty →
      (Spectral (P ^ 2 * Q ^ 2 * R) A ↔ Tiles (P ^ 2 * Q ^ 2 * R) A)

/-- The canonical, self-contained finite cyclic Fuglede challenge. -/
theorem fuglede_p2q2r : FullClaim := by
  sorry

end FugledeP2Q2R
