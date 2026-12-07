module
public import TilingSubgroup
public import CosetTilingBoth
public import ProperTwoSquareClosureAssembly
public import Mathlib.Data.Nat.Prime.Infinite

public section
namespace FugledeP2Q2R

/-- Lifting a spectrum whose spatial set is placed in a subgroup.
The frequency representatives need not themselves form a subgroup. -/
theorem spectral_scaledPoint_image {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)] (A : Finset (ZMod m))
    (hs : Spectral m A) : Spectral (m*k) (A.image (scaledPoint m k)) := by
  classical
  let f (b : ZMod m) : ZMod (m*k) := (b.val : ℕ)
  let g := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  have hg (b : ZMod m) : g (f b) = b := by
    change g (b.val : ℕ) = b
    rw [map_natCast,ZMod.natCast_zmod_val]
  have hf : Function.Injective f := fun x y h => (hg x).symm.trans ((congrArg g h).trans (hg y))
  obtain ⟨B,hB⟩ := hs
  refine ⟨B.image f, ⟨?_,?_⟩⟩
  · rw [Finset.card_image_of_injOn hf.injOn, Finset.card_image_of_injOn scaledPoint_injective.injOn]
    exact hB.1
  · intro b hb c hc hbc
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.sum_image scaledPoint_injective.injOn]
    have hchar (a : ZMod m) : character (m*k) (scaledPoint m k a) (f b'-f c') =
        character m a (b'-c') := by
      rw [character_scaledPoint]
      change character m a (g (f b'-f c')) = _
      rw [map_sub,hg,hg]
    simp_rw [hchar]
    exact hB.2 b' hb' c' hc' (fun he => hbc (congrArg f he))

/-- The full finite cyclic equivalence at a modulus implies the same
bare equivalence at each nonzero divisor, irrespective of coprimality. -/
theorem fourier_fuglede_in_submodulus {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m*k)]
    (hlarge : ∀ A : Finset (ZMod (m*k)), A.Nonempty →
      (Spectral _ A ↔ Tiles _ A)) (A : Finset (ZMod m)) (hA : A.Nonempty) :
    Spectral m A ↔ Tiles m A := by
  classical
  have him : (A.image (scaledPoint m k)).Nonempty := hA.image _
  constructor
  · intro hs
    obtain ⟨T,hT⟩ := (hlarge _ him).mp (spectral_scaledPoint_image A hs)
    exact ⟨actualSlice T 0,tiling_slices_of_scaled_tile A T hT 0⟩
  · intro ht
    obtain ⟨B,hB⟩ := (hlarge _ him).mpr (tiles_scaledPoint_image A ht)
    exact ⟨B.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)),
      isSpectrum_image_of_scaledPoint A B hB⟩

/-- The bare one-square/three-prime theorem is a consequence of the
target, not just a convenience of the chosen forward proof. -/
theorem one_square_three_prime_fuglede_of_full_claim
    (hFull : FullClaim) {P Q R : ℕ} (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A : Finset (ZMod (P^2*Q*R))) (hA : A.Nonempty) :
    Spectral _ A ↔ Tiles _ A := by
  let m := P^2*Q*R
  let : NeZero m := ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP.ne_zero) hQ.ne_zero) hR.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (m*Q) := ⟨mul_ne_zero (NeZero.ne m) hQ.ne_zero⟩
  apply fourier_fuglede_in_submodulus (k := Q) _ A hA
  rw [show m*Q = P^2*Q^2*R by dsimp [m]; ring]
  exact hFull P Q R hP hQ hR hPQ hPR hQR

/-- The original claim implies the entire bare two-square equivalence
upon using any distinct singleton prime. In particular an alternate
reverse route must still establish this smaller reverse implication. -/
theorem two_square_fuglede_of_full_claim
    (hFull : FullClaim) {P Q R : ℕ} (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A : Finset (ZMod (P^2*Q^2))) (hA : A.Nonempty) :
    Spectral _ A ↔ Tiles _ A := by
  let m := P^2*Q^2
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (m*R) := ⟨mul_ne_zero (NeZero.ne m) hR.ne_zero⟩
  exact fourier_fuglede_in_submodulus (k := R) (hFull P Q R hP hQ hR hPQ hPR hQR) A hA

/-- The two remaining lower forward inputs are exactly equivalent to
the original claim, given the proved bounded T2 and the assembly in this
development. This is a characterization of the gap, not a proof of either side. -/
theorem full_claim_iff_proper_forward_bare_inputs :
    FullClaim ↔ ProperForwardBareInputs := by
  refine ⟨?_, full_claim_of_proper_forward_bare_inputs⟩
  intro hFull
  constructor
  · intro P Q R hP hQ hR hPQ hPR hQR A hA hs
    exact (one_square_three_prime_fuglede_of_full_claim hFull hP hQ hR hPQ hPR hQR A hA).mp hs
  · intro P Q hP hQ hPQ A hA hs
    obtain ⟨R, hRlt, hR⟩ := Nat.exists_infinite_primes (P + Q + 1)
    have hPR : P ≠ R := by omega
    have hQR : Q ≠ R := by omega
    exact (two_square_fuglede_of_full_claim hFull hP hQ hR hPQ hPR hQR A hA).mp hs

end FugledeP2Q2R

#print axioms FugledeP2Q2R.fourier_fuglede_in_submodulus
#print axioms FugledeP2Q2R.one_square_three_prime_fuglede_of_full_claim
#print axioms FugledeP2Q2R.two_square_fuglede_of_full_claim

#print axioms FugledeP2Q2R.full_claim_iff_proper_forward_bare_inputs
