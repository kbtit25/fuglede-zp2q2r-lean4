module

public import SpectralCellRectangles
public import TopCellCoverage
public import TilingModes

/-! Lines in a unique singleton slice force an actual pure low zero in
the other member. The proof uses only a single rectangle, rather than
recomputing a decomposition of the whole cell. -/

public section

open scoped BigOperators
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

theorem lowTriple_add {P Q R : ℕ} (a b : ZMod (P ^ 2 * Q ^ 2 * R)) :
    lowTriple P Q R (a + b) = lowTriple P Q R a + lowTriple P Q R b := by
  simp [lowTriple, map_add]

theorem lowTriple_nsmul {P Q R k : ℕ} (a : ZMod (P ^ 2 * Q ^ 2 * R)) :
    lowTriple P Q R (k • a) = k • lowTriple P Q R a := by
  exact Prod.ext (map_nsmul _ _ _) (Prod.ext (map_nsmul _ _ _) (map_nsmul _ _ _))

private theorem finite_orbit_eq_indicator_of_unique_singleton {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] [NeZero R] (hR : Nat.Prime R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (w a x : ZMod (P ^ 2 * Q ^ 2 * R))
    (hwP : (lowTriple P Q R w).1 = 0) (hwQ : (lowTriple P Q R w).2.1 = 0)
    (hwR : (lowTriple P Q R w).2.2 ≠ 0)
    (hUnique : ∀ b ∈ A, (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2)
    (hx : lowTriple P Q R x = lowTriple P Q R a) :
    alongOrbit R (indicator A) w x = indicator A x := by
  classical
  let : Fact (Nat.Prime R) := ⟨hR⟩
  unfold alongOrbit
  have he : (∑ i : Fin R, indicator A (x + i.val • w)) =
      indicator A (x + (0 : Fin R).val • w) := by
    apply Finset.sum_eq_single 0
    · intro i _ hi
      rw [indicator_apply, if_neg]
      intro hm
      have hh := hUnique (x + i.val • w) hm
      have eh := lowTriple_nsmul (k := i.val) w
      have e₁ : (lowTriple P Q R (i.val • w)).1 = i.val • (lowTriple P Q R w).1 :=
        congrArg (fun z : ZMod P × ZMod Q × ZMod R => z.1) eh
      have e₂ : (lowTriple P Q R (i.val • w)).2.1 = i.val • (lowTriple P Q R w).2.1 :=
        congrArg (fun z : ZMod P × ZMod Q × ZMod R => z.2.1) eh
      have e₃ : (lowTriple P Q R (i.val • w)).2.2 = i.val • (lowTriple P Q R w).2.2 :=
        congrArg (fun z : ZMod P × ZMod Q × ZMod R => z.2.2) eh
      simp only [lowTriple_add, Prod.fst_add, Prod.snd_add,
        e₁, e₂, e₃, hx, hwP, hwQ, nsmul_zero, add_zero] at hh
      specialize hh (by trivial) (by trivial)
      have hz : i.val • (lowTriple P Q R w).2.2 = 0 := by
        simpa only [add_eq_left] using hh
      rw [nsmul_eq_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · apply hi
        apply Fin.ext
        simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_zero, Fin.val_zero] using congrArg ZMod.val hz
      · exact hwR hz
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [he]
  simp

theorem one_low_prime_mode_of_unique_singleton_fiber {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hz : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (a : ZMod (P ^ 2 * Q ^ 2 * R)) (ha : a ∈ A)
    (hUnique : ∀ b ∈ A, (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2) :
    (cyclotomic P ℤ ∣ maskPolynomial B) ∨ (cyclotomic Q ℤ ∣ maskPolynomial B) := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  let s : ZMod n := (P * Q ^ 2 * R : ℕ)
  let t : ZMod n := (P ^ 2 * Q * R : ℕ)
  let w : ZMod n := (P ^ 2 * Q ^ 2 : ℕ)
  let : NeZero R := ⟨hR.ne_zero⟩
  have hsOrder : addOrderOf s = P := by
    have hn : n = (P * Q ^ 2 * R) * P := by dsimp [n]; ring
    have he : n / P = P * Q ^ 2 * R :=
      (congrArg (fun v => v / P) hn).trans (Nat.mul_div_cancel _ hP.pos)
    have hd : P ∣ n := ⟨_, hn.trans (mul_comm _ _)⟩
    simpa only [he, s] using addOrderOf_cast_cofactor hd
  have htOrder : addOrderOf t = Q := by
    have hn : n = (P ^ 2 * Q * R) * Q := by dsimp [n]; ring
    have he : n / Q = P ^ 2 * Q * R :=
      (congrArg (fun v => v / Q) hn).trans (Nat.mul_div_cancel _ hQ.pos)
    have hd : Q ∣ n := ⟨_, hn.trans (mul_comm _ _)⟩
    simpa only [he, t] using addOrderOf_cast_cofactor hd
  have hwOrder : addOrderOf w = R := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left R (P ^ 2 * Q ^ 2))
    rw [Nat.mul_div_cancel _ hR.pos] at he
    exact he
  have hs : P • s = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hsOrder])
  have ht : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [htOrder])
  have hsTriple : lowTriple P Q R s = 0 := by
    simp only [lowTriple, s, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero, ZMod.natCast_self, zero_mul, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), and_self]
  have htTriple : lowTriple P Q R t = 0 := by
    simp only [lowTriple, t, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero, ZMod.natCast_self, zero_mul, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), and_self]
  have hwP : (lowTriple P Q R w).1 = 0 := by
    simp only [lowTriple, w, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_mul, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hwQ : (lowTriple P Q R w).2.1 = 0 := by
    simp only [lowTriple, w, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_mul, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hwR : (lowTriple P Q R w).2.2 ≠ 0 := by
    have hdiv : ¬ R ∣ P ^ 2 * Q ^ 2 := by
      intro hr
      rcases hR.dvd_mul.mp hr with hRP | hRQ
      · exact hPR (((Nat.dvd_prime hP).mp (hR.dvd_of_dvd_pow hRP)).resolve_left hR.ne_one).symm
      · exact hQR (((Nat.dvd_prime hQ).mp (hR.dvd_of_dvd_pow hRQ)).resolve_left hR.ne_one).symm
    intro hzero
    exact hdiv ((ZMod.natCast_eq_zero_iff _ R).mp (by
      simpa only [lowTriple, w, map_natCast] using hzero))
  have hmarg (x : ZMod n) (hx : lowTriple P Q R x = lowTriple P Q R a) :
      alongOrbit R (indicator A) w x = indicator A x :=
    finite_orbit_eq_indicator_of_unique_singleton hR A w a x hwP hwQ hwR hUnique hx
  have hrect := square_square_mode_implies_marginal_rectangle hP hQ hR A hz w s t hwOrder hs ht a
  rw [hmarg _ (by simp only [lowTriple_add, hsTriple, htTriple, add_zero]),
    hmarg _ rfl,
    hmarg _ (by simp only [lowTriple_add, hsTriple, add_zero]),
    hmarg _ (by simp only [lowTriple_add, htTriple, add_zero])] at hrect
  have hstep : a + s ∈ A ∨ a + t ∈ A := by
    by_contra! hno
    rw [indicator_apply, indicator_apply, indicator_apply, indicator_apply,
      if_pos ha, if_neg hno.1, if_neg hno.2, add_zero] at hrect
    by_cases he : a + s + t ∈ A
    · simp [he] at hrect
    · simp [he] at hrect
  rcases hstep with hleft | hright
  · left
    have hne : a + s ≠ a := by
      intro he
      have hs0 : s = 0 := (add_left_cancel (show a + s = a + 0 by simpa only [add_zero] using he))
      rw [hs0, addOrderOf_zero] at hsOrder
      exact hP.ne_one hsOrder.symm
    simpa only [add_sub_cancel_left, hsOrder] using
      isSpectrum_difference_forces_cyclotomic B A h (a + s) hleft a ha hne
  · right
    have hne : a + t ≠ a := by
      intro he
      have ht0 : t = 0 := (add_left_cancel (show a + t = a + 0 by simpa only [add_zero] using he))
      rw [ht0, addOrderOf_zero] at htOrder
      exact hQ.ne_one htOrder.symm
    simpa only [add_sub_cancel_left, htOrder] using
      isSpectrum_difference_forces_cyclotomic B A h (a + t) hright a ha hne

/-- On a low-coordinate fiber with a unique occupied singleton coordinate,
the marginal identity is a rectangle identity for the true 0–1 mask. -/
theorem indicator_rectangle_of_unique_singleton {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] [NeZero R]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hz : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (a w s t : ZMod (P ^ 2 * Q ^ 2 * R))
    (hw : addOrderOf w = R)
    (hwP : (lowTriple P Q R w).1 = 0) (hwQ : (lowTriple P Q R w).2.1 = 0)
    (hwR : (lowTriple P Q R w).2.2 ≠ 0)
    (hUnique : ∀ b ∈ A, (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2)
    (hs : P • s = 0) (ht : Q • t = 0)
    (hs0 : lowTriple P Q R s = 0) (ht0 : lowTriple P Q R t = 0) :
    indicator A (a + s + t) + indicator A a =
      indicator A (a + s) + indicator A (a + t) := by
  have hmarg (x : ZMod (P ^ 2 * Q ^ 2 * R))
      (hx : lowTriple P Q R x = lowTriple P Q R a) :
      alongOrbit R (indicator A) w x = indicator A x :=
    finite_orbit_eq_indicator_of_unique_singleton hR A w a x hwP hwQ hwR hUnique hx
  have hrect := square_square_mode_implies_marginal_rectangle hP hQ hR A hz w s t hw hs ht a
  rwa [hmarg _ (by simp only [lowTriple_add, hs0, ht0, add_zero]),
    hmarg _ rfl,
    hmarg _ (by simp only [lowTriple_add, hs0, add_zero]),
    hmarg _ (by simp only [lowTriple_add, ht0, add_zero])] at hrect

/-- If the opposite prime difference is forbidden, an occupied binary
rectangle contains a neighbor in the other direction. Applied with
arbitrary torsion shifts, this saturates the allowed prime line. -/
theorem member_shift_of_binary_rectangle_forbidden_opposite {n : ℕ}
    (A : Finset (ZMod n)) (a s t : ZMod n) (ha : a ∈ A) (ht : a + t ∉ A)
    (hrect : indicator A (a + s + t) + indicator A a =
      indicator A (a + s) + indicator A (a + t)) :
    a + s ∈ A := by
  by_contra hno
  rw [indicator_apply, indicator_apply, indicator_apply, indicator_apply,
    ite_eq_left ha, ite_eq_right hno, ite_eq_right ht, add_zero] at hrect
  by_cases hm : a + s + t ∈ A
  · simp [hm] at hrect
  · simp [hm] at hrect

end FugledeP2Q2R
