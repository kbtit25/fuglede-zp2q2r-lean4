module
public import EvenSquaredOddLoneTopNoRLine
public import EvenSquaredBalancedCap
public import LoneTopPeriodicClosure
public import LowPlaneClosure
import all EvenSquaredCheckerboard

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- The coordinate planes seen in the explicit CRT model are precisely
the native low planes consumed by the exact coset reduction. -/
theorem even_square_lowTriple_crt {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (b : ZMod (2^2*Q^2*R)) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    lowTriple 2 Q R b = (evenParity (e b).1.1,qLow Q (e b).1.2,(e b).2) := by
  have hc : (2^2).Coprime (Q*Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have hd : (2^2*(Q*Q)).Coprime R := by
    simpa only [pow_two] using
      (((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2).mul_left
        (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2)
  let E := (ZMod.ringEquivCongr (show 2^2*Q^2*R = 4*(Q*Q)*R by ring)).trans
    ((ZMod.chineseRemainder hd).trans ((ZMod.chineseRemainder hc).prodCongr (RingEquiv.refl (ZMod R))))
  change lowTriple 2 Q R b = (evenParity (E b).1.1,qLow Q (E b).1.2,(E b).2)
  rw [← ZMod.natCast_zmod_val b,map_natCast]
  apply Prod.ext
  · change ZMod.castHom _ (ZMod 2) (b.val : ZMod (2^2*Q^2*R)) =
      ZMod.castHom _ (ZMod 2) (b.val : ZMod 4)
    rw [map_natCast,map_natCast]
  · apply Prod.ext
    · change ZMod.castHom _ (ZMod Q) (b.val : ZMod (2^2*Q^2*R)) =
        ZMod.castHom _ (ZMod Q) (b.val : ZMod (Q*Q))
      rw [map_natCast,map_natCast]
    · change ZMod.castHom _ (ZMod R) (b.val : ZMod (2^2*Q^2*R)) = (b.val : ZMod R)
      rw [map_natCast]

private theorem even_square_nonplane_excludes_CRT_planes {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (B : Finset (ZMod (2^2*Q^2*R)))
    (hplane : NoCoordPlane (lowTriple 2 Q R '' (↑B : Set _))) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    (∀ u : ZMod 2, ¬ ∀ x y z, e.symm ((x,y),z) ∈ B → evenParity x = u) ∧
    (∀ v : ZMod Q, ¬ ∀ x y z, e.symm ((x,y),z) ∈ B → qLow Q y = v) := by
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  have hs (b) := even_square_lowTriple_crt hQ hR hQ2 hR2 hQR b
  constructor
  · intro u hp
    obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hplane.1 u
    rw [hs] at hne
    exact hne (hp _ _ _ (by change e.symm (e b) ∈ B; simpa only [e.symm_apply_apply] using (show b ∈ B from hb)))
  · intro v hq
    obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hplane.2.1 v
    rw [hs] at hne
    exact hne (hq _ _ _ (by change e.symm (e b) ∈ B; simpa only [e.symm_apply_apply] using (show b ∈ B from hb)))

/-- Odd lone-top, even squared prime: lower proper-coset and Q-period
inputs suffice for the entire case; no bound on size is assumed. -/
theorem tiles_both_even_square_odd_lone_top {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hodd : Odd A.card)
    (hAt : ¬cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (h2low : ∀ C : Finset (ZMod (2*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlow : PeriodicDescentInputs (2^2*Q*R))
    (hRlow : ∀ C : Finset (ZMod (2^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hp : NoCoordPlane (lowTriple 2 Q R '' (↑B : Set _))
  · have hex := even_square_nonplane_excludes_CRT_planes hQ hR hQ2 hR2 hQR B hp
    rcases even_square_odd_lone_top_plane_or_Q_period hQ hR hQ2 hR2 hQR A B h hodd hAt hBt with
      ⟨u,hu⟩ | ⟨v,hv⟩ | hq
    · exact (hex.1 u hu).elim
    · exact (hex.2 v hv).elim
    · exact (tiles_both_of_torsion_closure_of_eq hQ.pos
        (show 2^2*Q^2*R = (2^2*Q*R)*Q by ring) B A hB (isSpectrum_swap h) hq
        hQlow.spectralTile hQlow.commonComplement).symm
  · exact tiles_both_of_one_low_plane Nat.prime_two hQ hR A B hA h hp h2low hQlow.spectralTile hRlow

/-- The balanced lone-top case when the nonzero primitive side also
has nonzero low order two; the same lower inputs as for the odd case. -/
theorem tiles_both_even_square_balanced_lone_top_nonzero_two {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hAt : ¬cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (h2low : ∀ C : Finset (ZMod (2*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlow : PeriodicDescentInputs (2^2*Q*R))
    (hRlow : ∀ C : Finset (ZMod (2^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hQ.pos) hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hp : NoCoordPlane (lowTriple 2 Q R '' (↑B : Set _))
  · have hex := even_square_nonplane_excludes_CRT_planes hQ hR hQ2 hR2 hQR B hp
    have hq := even_square_balanced_lone_top_Q_period hQ hR hQ2 hR2 hQR A B h hs hAt hBt hA2
      (fun a => hex.1 (evenParity a)) hex.2
    exact (tiles_both_of_torsion_closure_of_eq hQ.pos
      (show 2^2*Q^2*R = (2^2*Q*R)*Q by ring) B A hB (isSpectrum_swap h) hq
      hQlow.spectralTile hQlow.commonComplement).symm
  · exact tiles_both_of_one_low_plane Nat.prime_two hQ hR A B hA h hp h2low hQlow.spectralTile hRlow

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_even_square_odd_lone_top
#print axioms FugledeP2Q2R.tiles_both_even_square_balanced_lone_top_nonzero_two
