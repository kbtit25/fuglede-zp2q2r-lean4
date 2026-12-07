module

public import SpectralCellRectangles
public import PrimeEquidistribution

/-! Checkerboard obstruction in the squarefree two coordinate. The slices,
pure differences and marginal rectangle are all taken in the actual
cyclic spectral pair. -/

public section

open Polynomial

namespace FugledeP2Q2R

private theorem order_prime_of_killed {n p : ℕ} (hp : Nat.Prime p)
    {a : ZMod n} (hne : a ≠ 0) (hz : p • a = 0) : addOrderOf a = p :=
  ((Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)).resolve_left
    (fun h => hne (AddMonoid.addOrderOf_eq_one_iff.mp h))

private theorem same_side_pair {I : Type*} [Fintype I] (X : Set I)
    (hI : 2 < Fintype.card I) :
    ∃ i j, i ≠ j ∧ ((i ∈ X ∧ j ∈ X) ∨ (i ∉ X ∧ j ∉ X)) := by
  classical
  by_contra hn
  let S : Finset I := Finset.univ.filter (· ∈ X)
  let T : Finset I := Finset.univ.filter (· ∉ X)
  have hs : S.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    by_contra h
    exact hn ⟨i, j, h, Or.inl ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩)
  have ht : T.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    by_contra h
    exact hn ⟨i, j, h, Or.inr ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩)
  have he : S.card + T.card = Fintype.card I := by
    simpa only [Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I)) (· ∈ X))
  omega

/-- Local spectral consequences of an exact complementary two-box checkerboard
in the two layers of a low cell. The axes are injective parametrizations
of actual order-P / order-Q shifts; the parity shift has exact order 2. -/
theorem singleton_two_checkerboard_modes {P Q : ℕ} [NeZero (P ^ 2 * Q ^ 2 * 2)]
    {I J : Type*} [Fintype I] [Fintype J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hI : 2 < Fintype.card I) (hJ : 2 < Fintype.card J)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (x w : ZMod (P ^ 2 * Q ^ 2 * 2)) (hw : addOrderOf w = 2)
    (u : I ↪ ZMod (P ^ 2 * Q ^ 2 * 2)) (v : J ↪ ZMod (P ^ 2 * Q ^ 2 * 2))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0)
    (X : Set I) (Y : Set J)
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty)
    (h0 : ∀ i j, x + u i + v j ∈ B ↔ i ∈ X ∧ j ∈ Y)
    (h1 : ∀ i j, x + u i + v j + w ∈ B ↔ i ∉ X ∧ j ∉ Y) :
    (cyclotomic P ℤ ∣ maskPolynomial A) ∧ (cyclotomic Q ℤ ∣ maskPolynomial A) ∧
      ¬ cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B := by
  classical
  obtain ⟨i₀, hi₀⟩ := hX
  obtain ⟨i₁, hi₁⟩ := hXc
  obtain ⟨j₀, hj₀⟩ := hY
  obtain ⟨j₁, hj₁⟩ := hYc
  have hnxi : i₁ ∉ X := hi₁
  have hnyj : j₁ ∉ Y := hj₁
  have pure {p : ℕ} (hp : Nat.Prime p) {a b d : ZMod (P ^ 2 * Q ^ 2 * 2)}
      (ha : a ∈ B) (hb : b ∈ B) (hd : a - b = d)
      (hne : d ≠ 0) (hz : p • d = 0) : cyclotomic p ℤ ∣ maskPolynomial A := by
    have hab : a ≠ b := by
      intro he
      exact hne (hd.symm.trans (sub_eq_zero.mpr he))
    have ho : addOrderOf (a - b) = p := by
      rw [hd]
      exact order_prime_of_killed hp hne hz
    simpa only [ho] using isSpectrum_difference_forces_cyclotomic A B h a ha b hb hab
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, i', hne, hii | hii⟩ := same_side_pair X hI
    · exact pure hP ((h0 i j₀).mpr ⟨hii.1,hj₀⟩) ((h0 i' j₀).mpr ⟨hii.2,hj₀⟩)
        (show _ = u i - u i' by abel) (sub_ne_zero.mpr (fun h => hne (u.injective h)))
        (by rw [nsmul_sub, hu, hu, sub_self])
    · exact pure hP ((h1 i j₁).mpr ⟨hii.1,hnyj⟩) ((h1 i' j₁).mpr ⟨hii.2,hnyj⟩)
        (show _ = u i - u i' by abel) (sub_ne_zero.mpr (fun h => hne (u.injective h)))
        (by rw [nsmul_sub, hu, hu, sub_self])
  · obtain ⟨j, j', hne, hjj | hjj⟩ := same_side_pair Y hJ
    · exact pure hQ ((h0 i₀ j).mpr ⟨hi₀,hjj.1⟩) ((h0 i₀ j').mpr ⟨hi₀,hjj.2⟩)
        (show _ = v j - v j' by abel) (sub_ne_zero.mpr (fun h => hne (v.injective h)))
        (by rw [nsmul_sub, hv, hv, sub_self])
    · exact pure hQ ((h1 i₁ j).mpr ⟨hnxi,hjj.1⟩) ((h1 i₁ j').mpr ⟨hnxi,hjj.2⟩)
        (show _ = v j - v j' by abel) (sub_ne_zero.mpr (fun h => hne (v.injective h)))
        (by rw [nsmul_sub, hv, hv, sub_self])
  · intro hz
    let M (i : I) (j : J) := alongOrbit 2 (indicator B) w (x + u i + v j)
    have hM (i : I) (j : J) :
        M i j = indicator B (x + u i + v j) + indicator B (x + u i + v j + w) := by
      simp [M, alongOrbit, Fin.sum_univ_two]
    have hrect := square_square_mode_implies_marginal_rectangle hP hQ Nat.prime_two B hz
      w (u i₁ - u i₀) (v j₁ - v j₀) hw
      (by rw [nsmul_sub, hu, hu, sub_self]) (by rw [nsmul_sub, hv, hv, sub_self])
      (x + u i₀ + v j₀)
    rw [show x + u i₀ + v j₀ + (u i₁ - u i₀) + (v j₁ - v j₀) =
          x + u i₁ + v j₁ by abel,
        show x + u i₀ + v j₀ + (u i₁ - u i₀) = x + u i₁ + v j₀ by abel,
        show x + u i₀ + v j₀ + (v j₁ - v j₀) = x + u i₀ + v j₁ by abel] at hrect
    change M i₁ j₁ + M i₀ j₀ = M i₁ j₀ + M i₀ j₁ at hrect
    norm_num [hM, indicator_apply, h0, h1, hi₀, hj₀, hnxi, hnyj] at hrect

private theorem parity_slice_cap {P Q : ℕ} [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hAP : cyclotomic P ℤ ∣ maskPolynomial A) (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hB : ¬ cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B)
    (z : ZMod 2) :
    3 * (A.filter (fun a => (lowTriple P Q 2 a).2.2 = z)).card ≤ A.card := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let L := A.filter (fun a => (lowTriple P Q 2 a).2.2 = z)
  let f := fun a : ZMod (P ^ 2 * Q ^ 2 * 2) => ((lowTriple P Q 2 a).1, (lowTriple P Q 2 a).2.1)
  let S := f '' (↑L : Set (ZMod (P ^ 2 * Q ^ 2 * 2)))
  by_cases hne : L.Nonempty
  · have hpairs : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 ∨ a.2 = b.2 := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨haA, hza⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA, hzb⟩ := Finset.mem_filter.mp hb
      change (lowTriple P Q 2 a).1 = (lowTriple P Q 2 b).1 ∨
        (lowTriple P Q 2 a).2.1 = (lowTriple P Q 2 b).2.1
      by_contra! hn
      have ho := double_square_order_of_low_coordinates hP hQ Nat.prime_two (a - b)
        (by simpa only [lowTriple_sub, Prod.fst_sub] using sub_ne_zero.mpr hn.1)
        (by simpa only [lowTriple_sub, Prod.snd_sub, Prod.fst_sub] using sub_ne_zero.mpr hn.2)
        (by simp only [lowTriple_sub, Prod.snd_sub, hza, hzb, sub_self])
      have hab : a ≠ b := fun he => hn.1 (congrArg (fun t => (lowTriple P Q 2 t).1) he)
      exact hB (by simpa only [ho] using
        isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) a haA b hbA hab)
    rcases single_coordinate_of_intersecting S
      (Set.image_nonempty.mpr (Finset.coe_nonempty.mpr hne)) hpairs with ⟨i, hi⟩ | ⟨j, hj⟩
    · let hd : P ∣ P ^ 2 * Q ^ 2 * 2 :=
        dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
          (Nat.dvd_mul_right _ _)
      have hs : L ⊆ A.filter (fun a => ZMod.castHom hd (ZMod P) a = i) := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hi (f a) ⟨a, ha, rfl⟩⟩
      have hc := Finset.card_le_card hs
      change L.card ≤ residueCount hd A i at hc
      change 3 * L.card ≤ A.card
      rw [card_eq_prime_mul_residueCount hP A hd hAP i]
      exact Nat.mul_le_mul (by omega) hc
    · let hd : Q ∣ P ^ 2 * Q ^ 2 * 2 :=
        dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
          (Nat.dvd_mul_right _ _)
      have hs : L ⊆ A.filter (fun a => ZMod.castHom hd (ZMod Q) a = j) := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hj (f a) ⟨a, ha, rfl⟩⟩
      have hc := Finset.card_le_card hs
      change L.card ≤ residueCount hd A j at hc
      change 3 * L.card ≤ A.card
      rw [card_eq_prime_mul_residueCount hQ A hd hAQ j]
      exact Nat.mul_le_mul (by omega) hc
  · rw [show A.filter (fun a => (lowTriple P Q 2 a).2.2 = z) = ∅ from
      Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- With both low prime zeros, the square-square mode of the spectrum
cannot be nonzero when the singleton prime is two and the set is nonempty.
Each of the two actual parity slices has at most one third of the mass. -/
theorem singleton_two_square_square_zero_of_low_zeros {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty)
    (hAP : cyclotomic P ℤ ∣ maskPolynomial A) (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A) :
    cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B := by
  classical
  by_contra hn
  have h0 := parity_slice_cap hP hQ hP3 hQ3 A B h hAP hAQ hn 0
  have h1 := parity_slice_cap hP hQ hP3 hQ3 A B h hAP hAQ hn 1
  have hnot (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by decide +revert
  have hsum : (A.filter (fun a => (lowTriple P Q 2 a).2.2 = 0)).card +
      (A.filter (fun a => (lowTriple P Q 2 a).2.2 = 1)).card = A.card := by
    simpa only [hnot] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun a => (lowTriple P Q 2 a).2.2 = 0))
  have hpos := Finset.card_pos.mpr hA
  omega

/-- No exact complementary parity checkerboard occurs, of any cardinality.
Neither top vanishing nor odd cardinality is needed once the exact board
is given. -/
theorem singleton_two_no_checkerboard {P Q : ℕ} [NeZero (P ^ 2 * Q ^ 2 * 2)]
    {I J : Type*} [Fintype I] [Fintype J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (hI : 2 < Fintype.card I) (hJ : 2 < Fintype.card J)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (x w : ZMod (P ^ 2 * Q ^ 2 * 2)) (hw : addOrderOf w = 2)
    (u : I ↪ ZMod (P ^ 2 * Q ^ 2 * 2)) (v : J ↪ ZMod (P ^ 2 * Q ^ 2 * 2))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0)
    (X : Set I) (Y : Set J)
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty)
    (h0 : ∀ i j, x + u i + v j ∈ B ↔ i ∈ X ∧ j ∈ Y)
    (h1 : ∀ i j, x + u i + v j + w ∈ B ↔ i ∉ X ∧ j ∉ Y) : False := by
  obtain ⟨hp, hq, hB⟩ := singleton_two_checkerboard_modes hP hQ hI hJ A B h
    x w hw u v hu hv X Y hX hXc hY hYc h0 h1
  obtain ⟨i, hi⟩ := hX
  obtain ⟨j, hj⟩ := hY
  have hBne : B.Nonempty := ⟨_, (h0 i j).mpr ⟨hi, hj⟩⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by simpa only [← h.1] using Finset.card_pos.mpr hBne)
  exact hB (singleton_two_square_square_zero_of_low_zeros hP hQ hP3 hQ3 A B h hAne hp hq)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_checkerboard_modes
#print axioms FugledeP2Q2R.singleton_two_square_square_zero_of_low_zeros
#print axioms FugledeP2Q2R.singleton_two_no_checkerboard
