module

public import SpectralCellRectangles
public import PrimeProjection
public import TopMixedOrder
public import TilingModes

public section

open scoped BigOperators
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- A binary rectangle has a mass divisible by a full side length. -/
theorem binary_rectangle_mass_dvd {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (F : I → J → ℕ)
    (h01 : ∀ i j, F i j ≤ 1)
    (hrect : ∀ i i' j j', F i j + F i' j' = F i j' + F i' j) :
    Fintype.card I ∣ ∑ i, ∑ j, F i j ∨
      Fintype.card J ∣ ∑ i, ∑ j, F i j := by
  classical
  rcases binary_rectangle_decompose F h01 hrect with ⟨g,hg⟩ | ⟨g,hg⟩
  · right
    simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    exact dvd_mul_right _ _
  · left
    simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact dvd_mul_right _ _

/-- A missing prime cyclotomic zero in an actual spectrum gives
injectivity of spatial reduction across the prime-order kernel. -/
theorem cast_injOn_of_spectrum_missing_prime {m p : ℕ}
    [NeZero (m*p)] (hp : Nat.Prime p)
    (A B : Finset (ZMod (m*p))) (h : IsSpectrum _ B A)
    (hz : ¬cyclotomic p ℤ ∣ maskPolynomial B) :
    Set.InjOn (ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)) (↑A : Set _) := by
  intro x hx y hy hxy
  by_contra hne
  have hker : ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m) (x-y) = 0 := by
    rw [map_sub,hxy,sub_self]
  have ho := addOrderOf_dvd_right_factor_of_cast_eq_zero (x-y) hker
  rcases (Nat.dvd_prime hp).mp ho with ho | ho
  · exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp ho))
  · exact hz (by simpa only [ho] using isSpectrum_difference_forces_cyclotomic B A h x hx y hy hne)

/-- The singleton-prime orbit counts of a high-digit grid have mass
divisible by one side length if the marginal is a rectangle and the
actual paired spectrum forbids the singleton-prime difference. -/
theorem balanced_grid_orbit_mass_dvd_of_modes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ B A)
    (hmix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hforbid : ¬cyclotomic R ℤ ∣ maskPolynomial B)
    (x : ZMod (P^2*Q^2*R)) (u : I → ZMod (P^2*Q^2*R)) (v : J → ZMod (P^2*Q^2*R))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0) :
    let w : ZMod (P^2*Q^2*R) := (P^2*Q^2 : ℕ)
    let M := ∑ i : I, ∑ j : J,
      ((Finset.univ : Finset (Fin R)).filter
        (fun k => x + u i + v j + k.val • w ∈ A)).card
    Fintype.card I ∣ M ∨ Fintype.card J ∣ M := by
  classical
  let n := P^2*Q^2*R
  let w : ZMod n := (P^2*Q^2 : ℕ)
  let f := ZMod.castHom (Nat.dvd_mul_right (P^2*Q^2) R) (ZMod (P^2*Q^2))
  have hw : addOrderOf w = R := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left R (P^2*Q^2))
    rw [Nat.mul_div_cancel _ hR.pos] at he
    exact he
  have hfw : f w = 0 := by
    change f (↑(P^2*Q^2 : ℕ)) = 0
    rw [map_natCast, ZMod.natCast_self]
  have hi := cast_injOn_of_spectrum_missing_prime hR A B h hforbid
  let C (y : ZMod n) := (Finset.univ : Finset (Fin R)).filter (fun k => y + k.val • w ∈ A)
  have h01 (y : ZMod n) : (C y).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hp' : y + a.val • w = y + b.val • w := hi ha' hb' (by
      change f _ = f _
      simp only [map_add, map_nsmul, hfw, nsmul_zero])
    apply Fin.ext
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ (add_left_cancel hp')
    · simp [Set.mem_Iio, hw]
    · simp [Set.mem_Iio, hw]
  have hcast (y : ZMod n) : ((C y).card : ℂ) = alongOrbit R (indicator A) w y := by
    simp [C, alongOrbit, indicator_apply, ← Finset.sum_boole]
  change Fintype.card I ∣ ∑ i, ∑ j, (C (x + u i + v j)).card ∨
    Fintype.card J ∣ ∑ i, ∑ j, (C (x + u i + v j)).card
  apply binary_rectangle_mass_dvd (fun i j => (C (x + u i + v j)).card)
    (fun i j => h01 _)
  intro i i' j j'
  have hsu : P • (u i - u i') = 0 := by rw [nsmul_sub, hu, hu, sub_self]
  have hsv : Q • (v j - v j') = 0 := by rw [nsmul_sub, hv, hv, sub_self]
  have he := square_square_mode_implies_marginal_rectangle hP hQ hR A hmix
    w (u i - u i') (v j - v j') hw hsu hsv (x + u i' + v j')
  rw [show x + u i' + v j' + (u i - u i') + (v j - v j') = x + u i + v j by abel,
    show x + u i' + v j' + (u i - u i') = x + u i + v j' by abel,
    show x + u i' + v j' + (v j - v j') = x + u i' + v j by abel] at he
  exact_mod_cast (by simpa only [hcast] using he :
    ((C (x + u i + v j)).card : ℂ) + (C (x + u i' + v j')).card =
      (C (x + u i + v j')).card + (C (x + u i' + v j)).card)

/-- The direct contradiction needs only one complete low-cell grid
whose singleton direction has total mass exactly R. -/
theorem incompatible_with_balanced_grid_mass {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hB : B.Nonempty)
    (hTop : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hNoPlane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hSingle : ¬cyclotomic R ℤ ∣ maskPolynomial B)
    (x : ZMod (P^2*Q^2*R))
    (u : Fin P → ZMod (P^2*Q^2*R)) (v : Fin Q → ZMod (P^2*Q^2*R))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0)
    (hMass : (∑ i : Fin P, ∑ j : Fin Q, ((Finset.univ : Finset (Fin R)).filter
      (fun k => x + u i + v j + k.val • ((P^2*Q^2 : ℕ) : ZMod (P^2*Q^2*R)) ∈ A)).card) = R) :
    False := by
  classical
  let : Nonempty (Fin P) := ⟨⟨0,hP.pos⟩⟩
  let : Nonempty (Fin Q) := ⟨⟨0,hQ.pos⟩⟩
  have hmix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
    rcases double_square_mode_or_low_coordinate_plane hP hQ hR A B h hB hTop with hz | ⟨i,hi⟩ | ⟨j,hj⟩
    · exact hz
    · obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hNoPlane.1 i
      exact (hne (hi b hb)).elim
    · obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hNoPlane.2.1 j
      exact (hne (hj b hb)).elim
  have hdiv := balanced_grid_orbit_mass_dvd_of_modes hP hQ hR A B (isSpectrum_swap h)
    hmix hSingle x u v hu hv
  dsimp only at hdiv
  rw [Fintype.card_fin, Fintype.card_fin, hMass] at hdiv
  rcases hdiv with hd | hd
  · exact hPR (((Nat.dvd_prime hR).mp hd).resolve_left hP.ne_one)
  · exact hQR (((Nat.dvd_prime hR).mp hd).resolve_left hQ.ne_one)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.binary_rectangle_mass_dvd
#print axioms FugledeP2Q2R.cast_injOn_of_spectrum_missing_prime

#print axioms FugledeP2Q2R.balanced_grid_orbit_mass_dvd_of_modes

#print axioms FugledeP2Q2R.incompatible_with_balanced_grid_mass
