module
public import OddSingletonActualSplit
public import OddSingletonCellMass
public import SingletonTwoPartSizes
public import BothFullSingletonClosure
public import LoneTopCenter
import all LoneTopCenter

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- For ordered odd balanced size, the nonzero singleton mode on the
side with nonzero primitive mode forces the top-zero side to be
periodic outside proper low planes. A mixed split would give two low
zeros on the opposite side, and hence an oversized central column
incompatible with the singleton-free injection. -/
theorem tiles_both_odd_largest_singleton_lone_top_nonzero_singleton
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAt : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : ¬cyclotomic R ℤ ∣ maskPolynomial A)
    (hBp : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hPlow : PeriodicDescentInputs (P*Q^2*R)) (hQlow : PeriodicDescentInputs (P^2*Q*R)) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hR3 := hP3.trans (hPQ.trans hQR).le
  have hPR := (hPQ.trans hQR).ne
  have hPn : P ∣ n := ⟨P*Q^2*R,by dsimp [n]; ring⟩
  have hQn : Q ∣ n := ⟨P^2*Q*R,by dsimp [n]; ring⟩
  have hB : B.Nonempty := Finset.card_pos.mp
    ((h.1.trans hs).symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    periodic_parts_of_primitive_zero_and_missing_odd_singleton hP hQ hR A B h hR3 hAR hBt
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · exfalso
      have hp := opposite_pure_mode_of_nonempty_prime_part hP hPn A B D h
        (hu ▸ Finset.subset_union_left) hd hD
      have hq := opposite_pure_mode_of_nonempty_prime_part hQ hQn A B E h
        (hu ▸ Finset.subset_union_right) he hE
      obtain ⟨⟨c,hcross⟩,_⟩ := balanced_missing_top_no_plane_forces_mixed_low_modes hP hQ hR
        hP3 hPQ hQR A B h hs hp hq hAt hBp
      have hlo := spectral_cross_center_lower_bound hP hQ hR hPQ.ne hPR hQR.ne
        A B h hs hp hq c (fun b hb => hcross _ ⟨b,hb,rfl⟩)
      have hcap : (crossCenterColumn B c).card ≤ P*Q :=
        joint_square_low_cell_cap_of_singleton_nonzero hP hQ hR hPQ.ne hPR hQR.ne
          hPn hQn A B h hAR c.1 c.2.1
      have hR4 : 4 ≤ R := by omega
      have hstrict : P*Q < (R-2)*(P*Q) := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
          (show 1 < R-2 by omega) (Nat.mul_pos hP.pos hQ.pos)
      exact hstrict.not_ge (hlo.trans hcap)
    · have he : D = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp he,Finset.union_empty] at hu
      exact (tiles_both_of_torsion_closure_of_eq hP.pos
        (show n = (P*Q^2*R)*P by dsimp [n]; ring) B A hB (isSpectrum_swap h) (he ▸ hD)
        hPlow.spectralTile hPlow.commonComplement).symm
  · have he : E = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hu
    exact (tiles_both_of_torsion_closure_of_eq hQ.pos
      (show n = (P^2*Q*R)*Q by dsimp [n]; ring) B A hB (isSpectrum_swap h) (he ▸ hE)
      hQlow.spectralTile hQlow.commonComplement).symm
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_odd_largest_singleton_lone_top_nonzero_singleton
