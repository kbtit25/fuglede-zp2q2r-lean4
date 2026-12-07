module

public import TopOrderGeometry
public import GridRigidity

/-! The missing-top branch forces a square-square mixed zero unless the
spectral partner is confined to a proper prime coset. -/

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

theorem double_square_order_of_low_coordinates {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (x : ZMod (P ^ 2 * Q ^ 2 * R))
    (h₁ : (lowTriple P Q R x).1 ≠ 0)
    (h₂ : (lowTriple P Q R x).2.1 ≠ 0)
    (h₃ : (lowTriple P Q R x).2.2 = 0) :
    addOrderOf x = P ^ 2 * Q ^ 2 := by
  have hval {d : ℕ} (hd : d ∣ P ^ 2 * Q ^ 2 * R) :
      ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  have hP' : P.Coprime x.val :=
    hP.coprime_iff_not_dvd.mpr (fun hd => h₁ ((hval _).mpr hd))
  have hQ' : Q.Coprime x.val :=
    hQ.coprime_iff_not_dvd.mpr (fun hd => h₂ ((hval _).mpr hd))
  obtain ⟨b,hb⟩ := (hval _).mp h₃
  have hcop : (P ^ 2 * Q ^ 2).Coprime b := by
    apply (hP'.pow_left 2).mul_left (hQ'.pow_left 2) |>.coprime_dvd_right
    rw [hb]
    exact Nat.dvd_mul_left b R
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne _), hb,
    mul_comm R b, Nat.gcd_mul_right, hcop, one_mul, Nat.mul_div_cancel _ hR.pos]

theorem double_square_mode_or_low_coordinate_plane {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (h : IsSpectrum (P ^ 2 * Q ^ 2 * R) A B) (hB : B.Nonempty)
    (hTop : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A) :
    (cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A) ∨
    (∃ i : ZMod P, ∀ b ∈ B, (lowTriple P Q R b).1 = i) ∨
    (∃ j : ZMod Q, ∀ b ∈ B, (lowTriple P Q R b).2.1 = j) := by
  classical
  by_cases hz : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A
  · exact Or.inl hz
  · right
    let f := fun b : ZMod (P ^ 2 * Q ^ 2 * R) => ((lowTriple P Q R b).1, (lowTriple P Q R b).2.1)
    let S := f '' (↑B : Set (ZMod (P ^ 2 * Q ^ 2 * R)))
    have hI : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 ∨ x.2 = y.2 := by
      rintro x ⟨b, hb, rfl⟩ y ⟨c, hc, rfl⟩
      by_contra! hne
      change (lowTriple P Q R b).1 ≠ (lowTriple P Q R c).1 ∧
        (lowTriple P Q R b).2.1 ≠ (lowTriple P Q R c).2.1 at hne
      have hr := ((lowTriple_agree_of_missing_top hP hQ hR A B h hTop b hb c hc).resolve_left
        hne.1).resolve_left hne.2
      have ho := double_square_order_of_low_coordinates hP hQ hR (b - c)
        (by simpa only [lowTriple_sub, Prod.fst_sub] using sub_ne_zero.mpr hne.1)
        (by simpa only [lowTriple_sub, Prod.snd_sub, Prod.fst_sub] using sub_ne_zero.mpr hne.2)
        (by simp only [lowTriple_sub, Prod.snd_sub, hr, sub_self])
      have hbc : b ≠ c := fun he => hne.1 (congrArg (fun t => (lowTriple P Q R t).1) he)
      exact hz (by simpa only [ho] using isSpectrum_difference_forces_cyclotomic A B h b hb c hc hbc)
    rcases single_coordinate_of_intersecting S
      (Set.image_nonempty.mpr (Finset.coe_nonempty.mpr hB)) hI with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨i, fun b hb => hi (f b) ⟨b,hb,rfl⟩⟩
    · exact Or.inr ⟨j, fun b hb => hj (f b) ⟨b,hb,rfl⟩⟩

theorem both_double_square_modes_of_neither_low_plane {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (h : IsSpectrum (P ^ 2 * Q ^ 2 * R) A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hTopA : ¬ cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : ¬ cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    (cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B) := by
  classical
  have solve (C D : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hh : IsSpectrum _ C D) (hD : D.Nonempty)
      (hz : ¬ cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial C)
      (hn : NoCoordPlane (lowTriple P Q R '' (↑D : Set _))) :
      cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial C := by
    rcases double_square_mode_or_low_coordinate_plane hP hQ hR C D hh hD hz with hm | ⟨i,hi⟩ | ⟨j,hj⟩
    · exact hm
    · obtain ⟨u,⟨d,hd,rfl⟩,hne⟩ := hn.1 i
      exact (hne (hi d hd)).elim
    · obtain ⟨u,⟨d,hd,rfl⟩,hne⟩ := hn.2.1 j
      exact (hne (hj d hd)).elim
  exact ⟨solve A B h hB hTopA hNoB, solve B A (isSpectrum_swap h) hA hTopB hNoA⟩

end FugledeP2Q2R
