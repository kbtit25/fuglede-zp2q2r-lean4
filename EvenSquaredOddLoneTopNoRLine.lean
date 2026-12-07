module
public import EvenSquaredOddBalancedClosure
import all EvenSquaredOddBalancedClosure
import all EvenSquaredCheckerboard

public section
open Polynomial
namespace FugledeP2Q2R

/-- In the odd lone-top even-square case, a board or a full R-line
forces a low plane. Otherwise the opposite member is globally Q-periodic.
No balanced-size hypothesis is needed. -/
theorem even_square_odd_lone_top_plane_or_Q_period {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hodd : Odd A.card)
    (hAt : ¬cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    (∃ u : ZMod 2, ∀ x y z, e.symm ((x,y),z) ∈ B → evenParity x = u) ∨
    (∃ v : ZMod Q, ∀ x y z, e.symm ((x,y),z) ∈ B → qLow Q y = v) ∨
    (∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → b+t ∈ B) := by
  classical
  let n := 2^2*Q^2*R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let Plane1 := ∃ u : ZMod 2, ∀ x y z, e.symm ((x,y),z) ∈ B → evenParity x = u
  let Plane2 := ∃ v : ZMod Q, ∀ x y z, e.symm ((x,y),z) ∈ B → qLow Q y = v
  change Plane1 ∨ Plane2 ∨ _
  by_cases hPl1 : Plane1
  · exact Or.inl hPl1
  by_cases hPl2 : Plane2
  · exact Or.inr (Or.inl hPl2)
  right; right
  have hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A := by
    intro hz
    apply Nat.not_even_iff_odd.mpr hodd
    exact even_iff_two_dvd.mpr (prime_dvd_card_of_pure_cyclotomic_mode (j := 0)
      Nat.prime_two A (by simpa using hz))
  have hno : ¬ EvenSquaredBoard e B := by
    intro hB
    unfold EvenSquaredBoard at hB
    obtain ⟨a,v,Y,Z,hY,hYc,hb⟩ := hB
    have hBox (y) (hy : y ∈ Y) (z : ZMod R) (hz : z ∈ (Z : Set (ZMod R)))
        (hyv : qLow Q y = v) : e.symm ((a,y),z) ∈ B :=
      (hb a y z rfl hyv).mpr (Or.inl ⟨rfl,hy,hz⟩)
    have hBoxc (y) (hy : y ∉ Y) (z : ZMod R) (hz : z ∉ (Z : Set (ZMod R)))
        (hyv : qLow Q y = v) : e.symm ((a+2,y),z) ∈ B :=
      (hb (a+2) y z (parity_add_two a) hyv).mpr (Or.inr ⟨rfl,hy,hz⟩)
    rcases lone_top_even_square_checkerboard_odd hQ hR hQ2 hR2 hQR A B h hodd hAt hBt
      a v Y (↑Z : Set (ZMod R)) hY hYc hBox hBoxc with hp | hq
    · exact hPl1 ⟨evenParity a,hp⟩
    · exact hPl2 ⟨v,hq⟩
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    even_square_no_board_periodic_split hQ hR hQ2 hR2 hQR A B h hBt hA2 hno
  have hEmpty : E = ∅ := by
    by_contra! hnez
    obtain ⟨b,hb⟩ := hnez
    let u := evenParity (e b).1.1
    let v := qLow Q (e b).1.2
    have hEB : E ⊆ B := hu ▸ Finset.subset_union_right
    have hCover : ∀ z : ZMod R, ∃ (x : ZMod 4) (y : ZMod (Q*Q)),
        evenParity x = u ∧ qLow Q y = v ∧ e.symm ((x,y),z) ∈ B := by
      intro z
      let t := e.symm ((0,0),z-(e b).2)
      have ht : R • t = 0 := by
        apply e.injective
        rw [map_nsmul,map_zero,show e t = ((0,0),z-(e b).2) from e.apply_symm_apply _]
        change ((R • (0 : ZMod 4), R • (0 : ZMod (Q*Q))), R • (z-(e b).2)) = ((0,0),0)
        rw [nsmul_zero,nsmul_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
      have he : e (b+t) = ((e b).1,z) := by
        rw [map_add,show e t = ((0,0),z-(e b).2) from e.apply_symm_apply _]
        apply Prod.ext (add_zero _)
        change (e b).2 + (z-(e b).2) = z
        abel
      refine ⟨(e b).1.1,(e b).1.2,rfl,rfl,?_⟩
      rw [← he,e.symm_apply_apply]
      exact hEB (hE b hb t ht)
    rcases lone_top_even_square_no_full_singleton_cell_odd hQ hR hQ2 hR2 hQR
      e A B h hodd hAt hBt u v hCover with hp | hq
    · exact hPl1 ⟨u,hp⟩
    · exact hPl2 ⟨v,hq⟩
  have heq : D = B := by rwa [hEmpty,Finset.union_empty] at hu
  exact heq ▸ hD
end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_square_odd_lone_top_plane_or_Q_period
