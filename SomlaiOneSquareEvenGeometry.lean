module

public import SingletonTwoTopNonzeroPlane
import all EvenDivisor
import all SpectralCellRectangles
import all SingletonTwoOddCheckerboard
import all SingletonTwoLocalLines
import all SingletonTwoTopNonzeroPlane

/-! Odd parity cell geometry for the one-square case in Somlai's theorem.
The Fourier and binary geometry arguments are the one-square specializations
of our in-project two-square arguments. -/

@[expose] public section
open scoped BigOperators ZMod
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

def somlaiLowTriple (P Q R : ℕ) (x : ZMod (P ^ 2 * Q * R)) :
    ZMod P × ZMod Q × ZMod R :=
  (ZMod.castHom (dvd_trans (dvd_trans (dvd_pow_self P (by decide))
      (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)) (ZMod P) x,
    ZMod.castHom (dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)) (ZMod Q) x,
    ZMod.castHom (Nat.dvd_mul_left _ _) (ZMod R) x)

theorem somlai_full_order_of_nonzero_lowTriple {P Q R : ℕ}
    [NeZero (P ^ 2 * Q * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (x : ZMod (P ^ 2 * Q * R))
    (h₁ : (somlaiLowTriple P Q R x).1 ≠ 0)
    (h₂ : (somlaiLowTriple P Q R x).2.1 ≠ 0)
    (h₃ : (somlaiLowTriple P Q R x).2.2 ≠ 0) :
    addOrderOf x = P ^ 2 * Q * R := by
  have natCast_val_zero {d : ℕ} (hd : d ∣ P ^ 2 * Q * R) :
      ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  have hP' : P.Coprime x.val :=
    hP.coprime_iff_not_dvd.mpr (fun hd => h₁ ((natCast_val_zero _).mpr hd))
  have hQ' : Q.Coprime x.val :=
    hQ.coprime_iff_not_dvd.mpr (fun hd => h₂ ((natCast_val_zero _).mpr hd))
  have hR' : R.Coprime x.val :=
    hR.coprime_iff_not_dvd.mpr (fun hd => h₃ ((natCast_val_zero _).mpr hd))
  have hcop := ((hP'.pow_left 2).mul_left hQ').mul_left hR'
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne _), hcop, Nat.div_one]

theorem somlaiLowTriple_sub {P Q R : ℕ} (a b : ZMod (P ^ 2 * Q * R)) :
    somlaiLowTriple P Q R (a - b) =
      somlaiLowTriple P Q R a - somlaiLowTriple P Q R b := by
  simp [somlaiLowTriple, map_sub]

theorem somlai_low_agree_of_missing_top {P Q R : ℕ}
    [NeZero (P ^ 2 * Q * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q * R)))
    (h : IsSpectrum (P ^ 2 * Q * R) A B)
    (hTop : ¬ cyclotomic (P ^ 2 * Q * R) ℤ ∣ maskPolynomial A)
    (b : ZMod (P ^ 2 * Q * R)) (hb : b ∈ B)
    (c : ZMod (P ^ 2 * Q * R)) (hc : c ∈ B) :
    (somlaiLowTriple P Q R b).1 = (somlaiLowTriple P Q R c).1 ∨
    (somlaiLowTriple P Q R b).2.1 = (somlaiLowTriple P Q R c).2.1 ∨
    (somlaiLowTriple P Q R b).2.2 = (somlaiLowTriple P Q R c).2.2 := by
  by_contra! hdiff
  have horder := somlai_full_order_of_nonzero_lowTriple hP hQ hR (b - c)
    (by simpa only [somlaiLowTriple_sub, Prod.fst_sub, sub_eq_zero] using sub_ne_zero.mpr hdiff.1)
    (by simpa only [somlaiLowTriple_sub, Prod.snd_sub, Prod.fst_sub, sub_eq_zero] using sub_ne_zero.mpr hdiff.2.1)
    (by simpa only [somlaiLowTriple_sub, Prod.snd_sub, sub_eq_zero] using sub_ne_zero.mpr hdiff.2.2)
  have hne : b ≠ c := fun he => hdiff.1 (congrArg (fun x => (somlaiLowTriple P Q R x).1) he)
  apply hTop
  simpa only [horder] using isSpectrum_difference_forces_cyclotomic A B h b hb c hc hne

theorem somlai_core_order_of_low_coordinates {P Q R : ℕ}
    [NeZero (P ^ 2 * Q * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (x : ZMod (P ^ 2 * Q * R))
    (h₁ : (somlaiLowTriple P Q R x).1 ≠ 0)
    (h₂ : (somlaiLowTriple P Q R x).2.1 ≠ 0)
    (h₃ : (somlaiLowTriple P Q R x).2.2 = 0) :
    addOrderOf x = P ^ 2 * Q := by
  have hval {d : ℕ} (hd : d ∣ P ^ 2 * Q * R) :
      ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  have hP' : P.Coprime x.val :=
    hP.coprime_iff_not_dvd.mpr (fun hd => h₁ ((hval _).mpr hd))
  have hQ' : Q.Coprime x.val :=
    hQ.coprime_iff_not_dvd.mpr (fun hd => h₂ ((hval _).mpr hd))
  obtain ⟨b,hb⟩ := (hval _).mp h₃
  have hcop : (P ^ 2 * Q).Coprime b := by
    apply (hP'.pow_left 2).mul_left hQ' |>.coprime_dvd_right
    rw [hb]
    exact Nat.dvd_mul_left b R
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne _), hb,
    mul_comm R b, Nat.gcd_mul_right, hcop, one_mul, Nat.mul_div_cancel _ hR.pos]

theorem somlai_core_mode_or_low_coordinate_plane {P Q R : ℕ}
    [NeZero (P ^ 2 * Q * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q * R)))
    (h : IsSpectrum (P ^ 2 * Q * R) A B) (hB : B.Nonempty)
    (hTop : ¬cyclotomic (P ^ 2 * Q * R) ℤ ∣ maskPolynomial A) :
    (cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial A) ∨
    (∃ i : ZMod P, ∀ b ∈ B, (somlaiLowTriple P Q R b).1 = i) ∨
    (∃ j : ZMod Q, ∀ b ∈ B, (somlaiLowTriple P Q R b).2.1 = j) := by
  classical
  by_cases hz : cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial A
  · exact Or.inl hz
  · right
    let f := fun b : ZMod (P ^ 2 * Q * R) => ((somlaiLowTriple P Q R b).1, (somlaiLowTriple P Q R b).2.1)
    let S := f '' (↑B : Set (ZMod (P ^ 2 * Q * R)))
    have hI : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 ∨ x.2 = y.2 := by
      rintro x ⟨b, hb, rfl⟩ y ⟨c, hc, rfl⟩
      by_contra! hne
      change (somlaiLowTriple P Q R b).1 ≠ (somlaiLowTriple P Q R c).1 ∧
        (somlaiLowTriple P Q R b).2.1 ≠ (somlaiLowTriple P Q R c).2.1 at hne
      have hr := ((somlai_low_agree_of_missing_top hP hQ hR A B h hTop b hb c hc).resolve_left
        hne.1).resolve_left hne.2
      have ho := somlai_core_order_of_low_coordinates hP hQ hR (b - c)
        (by simpa only [somlaiLowTriple_sub, Prod.fst_sub] using sub_ne_zero.mpr hne.1)
        (by simpa only [somlaiLowTriple_sub, Prod.snd_sub, Prod.fst_sub] using sub_ne_zero.mpr hne.2)
        (by simp only [somlaiLowTriple_sub, Prod.snd_sub, hr, sub_self])
      have hbc : b ≠ c := fun he => hne.1 (congrArg (fun t => (somlaiLowTriple P Q R t).1) he)
      exact hz (by simpa only [ho] using isSpectrum_difference_forces_cyclotomic A B h b hb c hc hbc)
    rcases single_coordinate_of_intersecting S
      (Set.image_nonempty.mpr (Finset.coe_nonempty.mpr hB)) hI with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨i, fun b hb => hi (f b) ⟨b,hb,rfl⟩⟩
    · exact Or.inr ⟨j, fun b hb => hj (f b) ⟨b,hb,rfl⟩⟩

theorem somlai_full_mode_mixed_difference_periodic {P Q R : ℕ}
    [NeZero (P ^ 2 * Q * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (A : Finset (ZMod (P ^ 2 * Q * R)))
    (hTop : cyclotomic (P ^ 2 * Q * R) ℤ ∣ maskPolynomial A)
    (s t w : ZMod (P ^ 2 * Q * R)) (hs : P • s = 0)
    (ht : Q • t = 0) (hw : R • w = 0) :
    ∀ x, (indicator A (x + s + t + w) - indicator A (x + s + t)) -
             (indicator A (x + s + w) - indicator A (x + s)) =
          (indicator A (x + t + w) - indicator A (x + t)) -
             (indicator A (x + w) - indicator A x) := by
  let f := parityDifference A w
  let g := fun x => f (x + t) - f x
  change ∀ x, g (x + s) = g x
  apply (periodic_iff_fourier_support g s).mpr
  intro b hb
  change 𝓕 (fun x => f (x + t) - f x) b ≠ 0 at hb
  rw [dft_difference] at hb
  have ht' := (mul_ne_zero_iff.mp hb).1
  have hf := (mul_ne_zero_iff.mp hb).2
  change 𝓕 (fun x => indicator A (x + w) - indicator A x) b ≠ 0 at hf
  rw [dft_difference] at hf
  have hw' := (mul_ne_zero_iff.mp hf).1
  have hA' := (mul_ne_zero_iff.mp hf).2
  by_cases hp : P ∣ b.val
  · exact character_one_if_dvd s b hs hp
  have hq : ¬ Q ∣ b.val := fun hd => ht' (sub_eq_zero.mpr (character_one_if_dvd t b ht hd))
  have hr : ¬ R ∣ b.val := fun hd => hw' (sub_eq_zero.mpr (character_one_if_dvd w b hw hd))
  have hval {d : ℕ} (hd : d ∣ P ^ 2 * Q * R) :
      ZMod.castHom hd (ZMod d) b = 0 ↔ d ∣ b.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
  have hx : (somlaiLowTriple P Q R b).1 ≠ 0 := fun h => hp ((hval _).mp h)
  have hy : (somlaiLowTriple P Q R b).2.1 ≠ 0 := fun h => hq ((hval _).mp h)
  have hz : (somlaiLowTriple P Q R b).2.2 ≠ 0 := fun h => hr ((hval _).mp h)
  have ho := somlai_full_order_of_nonzero_lowTriple hP hQ hR b hx hy hz
  exfalso
  apply hA'
  rw [dft_indicator]
  apply (spectral_sum_zero_iff_cyclotomic_order A (-b)).mpr
  simpa only [addOrderOf_neg, ho] using hTop

theorem somlai_core_mode_implies_marginal_rectangle {P Q R : ℕ}
    [NeZero (P ^ 2 * Q * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P ^ 2 * Q * R)))
    (hz : cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial A)
    (w s t : ZMod (P ^ 2 * Q * R)) (hw : addOrderOf w = R)
    (hs : P • s = 0) (ht : Q • t = 0) :
    ∀ x, alongOrbit R (indicator A) w (x + s + t) + alongOrbit R (indicator A) w x =
      alongOrbit R (indicator A) w (x + s) + alongOrbit R (indicator A) w (x + t) := by
  apply rectangle_identity_of_separated_support
  intro b hb
  by_cases hP' : P ∣ b.val
  · exact Or.inl (character_eq_one_of_nsmul_zero_and_dvd s b hs hP')
  by_cases hQ' : Q ∣ b.val
  · exact Or.inr (character_eq_one_of_nsmul_zero_and_dvd t b ht hQ')
  exfalso
  have hr := alongOrbit_support_divisibility (indicator A) w b hw hb
  have hval {d : ℕ} (hd : d ∣ P ^ 2 * Q * R) :
      ZMod.castHom hd (ZMod d) b = 0 ↔ d ∣ b.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
  have hx : (somlaiLowTriple P Q R b).1 ≠ 0 := fun h => hP' ((hval _).mp h)
  have hy : (somlaiLowTriple P Q R b).2.1 ≠ 0 := fun h => hQ' ((hval _).mp h)
  have hh : (somlaiLowTriple P Q R b).2.2 = 0 := (hval _).mpr hr
  have ho := somlai_core_order_of_low_coordinates hP hQ hR b hx hy hh
  have ht' : 𝓕 (indicator A) b = 0 := by
    rw [dft_indicator]
    apply (spectral_sum_zero_iff_cyclotomic_order A (-b)).mpr
    simpa only [addOrderOf_neg, ho] using hz
  exact hb (by rw [dft_alongOrbit, ht', mul_zero])

theorem somlai_checkerboard_modes {P Q : ℕ} [NeZero (P ^ 2 * Q * 2)]
    {I J : Type*} [Fintype I] [Fintype J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hI : 2 < Fintype.card I) (hJ : 2 < Fintype.card J)
    (A B : Finset (ZMod (P ^ 2 * Q * 2))) (h : IsSpectrum _ A B)
    (x w : ZMod (P ^ 2 * Q * 2)) (hw : addOrderOf w = 2)
    (u : I ↪ ZMod (P ^ 2 * Q * 2)) (v : J ↪ ZMod (P ^ 2 * Q * 2))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0)
    (X : Set I) (Y : Set J)
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty)
    (h0 : ∀ i j, x + u i + v j ∈ B ↔ i ∈ X ∧ j ∈ Y)
    (h1 : ∀ i j, x + u i + v j + w ∈ B ↔ i ∉ X ∧ j ∉ Y) :
    (cyclotomic P ℤ ∣ maskPolynomial A) ∧ (cyclotomic Q ℤ ∣ maskPolynomial A) ∧
      ¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B := by
  classical
  obtain ⟨i₀, hi₀⟩ := hX
  obtain ⟨i₁, hi₁⟩ := hXc
  obtain ⟨j₀, hj₀⟩ := hY
  obtain ⟨j₁, hj₁⟩ := hYc
  have hnxi : i₁ ∉ X := hi₁
  have hnyj : j₁ ∉ Y := hj₁
  have pure {p : ℕ} (hp : Nat.Prime p) {a b d : ZMod (P ^ 2 * Q * 2)}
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
    have hrect := somlai_core_mode_implies_marginal_rectangle hP hQ Nat.prime_two B hz
      w (u i₁ - u i₀) (v j₁ - v j₀) hw
      (by rw [nsmul_sub, hu, hu, sub_self]) (by rw [nsmul_sub, hv, hv, sub_self])
      (x + u i₀ + v j₀)
    rw [show x + u i₀ + v j₀ + (u i₁ - u i₀) + (v j₁ - v j₀) =
          x + u i₁ + v j₁ by abel,
        show x + u i₀ + v j₀ + (u i₁ - u i₀) = x + u i₁ + v j₀ by abel,
        show x + u i₀ + v j₀ + (v j₁ - v j₀) = x + u i₀ + v j₁ by abel] at hrect
    change M i₁ j₁ + M i₀ j₀ = M i₁ j₀ + M i₀ j₁ at hrect
    norm_num [hM, indicator_apply, h0, h1, hi₀, hj₀, hnxi, hnyj] at hrect

private theorem somlai_parity_slice_cap {P Q : ℕ} [NeZero (P ^ 2 * Q * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q * 2))) (h : IsSpectrum _ A B)
    (hAP : cyclotomic P ℤ ∣ maskPolynomial A) (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hB : ¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B)
    (z : ZMod 2) :
    3 * (A.filter (fun a => (somlaiLowTriple P Q 2 a).2.2 = z)).card ≤ A.card := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let L := A.filter (fun a => (somlaiLowTriple P Q 2 a).2.2 = z)
  let f := fun a : ZMod (P ^ 2 * Q * 2) => ((somlaiLowTriple P Q 2 a).1, (somlaiLowTriple P Q 2 a).2.1)
  let S := f '' (↑L : Set (ZMod (P ^ 2 * Q * 2)))
  by_cases hne : L.Nonempty
  · have hpairs : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 ∨ a.2 = b.2 := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨haA, hza⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA, hzb⟩ := Finset.mem_filter.mp hb
      change (somlaiLowTriple P Q 2 a).1 = (somlaiLowTriple P Q 2 b).1 ∨
        (somlaiLowTriple P Q 2 a).2.1 = (somlaiLowTriple P Q 2 b).2.1
      by_contra! hn
      have ho := somlai_core_order_of_low_coordinates hP hQ Nat.prime_two (a - b)
        (by simpa only [somlaiLowTriple_sub, Prod.fst_sub] using sub_ne_zero.mpr hn.1)
        (by simpa only [somlaiLowTriple_sub, Prod.snd_sub, Prod.fst_sub] using sub_ne_zero.mpr hn.2)
        (by simp only [somlaiLowTriple_sub, Prod.snd_sub, hza, hzb, sub_self])
      have hab : a ≠ b := fun he => hn.1 (congrArg (fun t => (somlaiLowTriple P Q 2 t).1) he)
      exact hB (by simpa only [ho] using
        isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) a haA b hbA hab)
    rcases single_coordinate_of_intersecting S
      (Set.image_nonempty.mpr (Finset.coe_nonempty.mpr hne)) hpairs with ⟨i, hi⟩ | ⟨j, hj⟩
    · let hd : P ∣ P ^ 2 * Q * 2 :=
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
    · let hd : Q ∣ P ^ 2 * Q * 2 :=
        dvd_trans (Nat.dvd_mul_left _ _)
          (Nat.dvd_mul_right _ _)
      have hs : L ⊆ A.filter (fun a => ZMod.castHom hd (ZMod Q) a = j) := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hj (f a) ⟨a, ha, rfl⟩⟩
      have hc := Finset.card_le_card hs
      change L.card ≤ residueCount hd A j at hc
      change 3 * L.card ≤ A.card
      rw [card_eq_prime_mul_residueCount hQ A hd hAQ j]
      exact Nat.mul_le_mul (by omega) hc
  · rw [show A.filter (fun a => (somlaiLowTriple P Q 2 a).2.2 = z) = ∅ from
      Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- With both low prime zeros, the square-square mode of the spectrum
cannot be nonzero when the singleton prime is two and the set is nonempty.
Each of the two actual parity slices has at most one third of the mass. -/
theorem somlai_core_zero_of_low_zeros {P Q : ℕ}
    [NeZero (P ^ 2 * Q * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q * 2))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty)
    (hAP : cyclotomic P ℤ ∣ maskPolynomial A) (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A) :
    cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B := by
  classical
  by_contra hn
  have h0 := somlai_parity_slice_cap hP hQ hP3 hQ3 A B h hAP hAQ hn 0
  have h1 := somlai_parity_slice_cap hP hQ hP3 hQ3 A B h hAP hAQ hn 1
  have hnot (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by decide +revert
  have hsum : (A.filter (fun a => (somlaiLowTriple P Q 2 a).2.2 = 0)).card +
      (A.filter (fun a => (somlaiLowTriple P Q 2 a).2.2 = 1)).card = A.card := by
    simpa only [hnot] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun a => (somlaiLowTriple P Q 2 a).2.2 = 0))
  have hpos := Finset.card_pos.mpr hA
  omega

/-- No exact complementary parity checkerboard occurs, of any cardinality.
Neither top vanishing nor odd cardinality is needed once the exact board
is given. -/
theorem somlai_no_checkerboard {P Q : ℕ} [NeZero (P ^ 2 * Q * 2)]
    {I J : Type*} [Fintype I] [Fintype J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (hI : 2 < Fintype.card I) (hJ : 2 < Fintype.card J)
    (A B : Finset (ZMod (P ^ 2 * Q * 2))) (h : IsSpectrum _ A B)
    (x w : ZMod (P ^ 2 * Q * 2)) (hw : addOrderOf w = 2)
    (u : I ↪ ZMod (P ^ 2 * Q * 2)) (v : J ↪ ZMod (P ^ 2 * Q * 2))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0)
    (X : Set I) (Y : Set J)
    (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty)
    (h0 : ∀ i j, x + u i + v j ∈ B ↔ i ∈ X ∧ j ∈ Y)
    (h1 : ∀ i j, x + u i + v j + w ∈ B ↔ i ∉ X ∧ j ∉ Y) : False := by
  obtain ⟨hp, hq, hB⟩ := somlai_checkerboard_modes hP hQ hI hJ A B h
    x w hw u v hu hv X Y hX hXc hY hYc h0 h1
  obtain ⟨i, hi⟩ := hX
  obtain ⟨j, hj⟩ := hY
  have hBne : B.Nonempty := ⟨_, (h0 i j).mpr ⟨hi, hj⟩⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by simpa only [← h.1] using Finset.card_pos.mpr hBne)
  exact hB (somlai_core_zero_of_low_zeros hP hQ hP3 hQ3 A B h hAne hp hq)

theorem somlai_top_zero_cell_has_parallel_lines {P Q : ℕ}
    [NeZero (P ^ 2 * Q * 2)]
    {I J : Type*} [Fintype I] [Fintype J]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (hI : 2 < Fintype.card I) (hJ : 2 < Fintype.card J)
    (A B : Finset (ZMod (P ^ 2 * Q * 2))) (h : IsSpectrum _ A B)
    (hTop : cyclotomic (P ^ 2 * Q * 2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (x w : ZMod (P ^ 2 * Q * 2)) (hw : addOrderOf w = 2)
    (u : I ↪ ZMod (P ^ 2 * Q * 2)) (v : J ↪ ZMod (P ^ 2 * Q * 2))
    (hu : ∀ i, P • u i = 0) (hv : ∀ j, Q • v j = 0) :
    (∃ (X₀ X₁ : Set I),
      (∀ i j, x + u i + v j ∈ B ↔ i ∈ X₀) ∧
      (∀ i j, x + u i + v j + w ∈ B ↔ i ∈ X₁)) ∨
    (∃ (Y₀ Y₁ : Set J),
      (∀ i j, x + u i + v j ∈ B ↔ j ∈ Y₀) ∧
      (∀ i j, x + u i + v j + w ∈ B ↔ j ∈ Y₁)) := by
  classical
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJn : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let i₀ : I := Classical.choice hIn
  let j₀ : J := Classical.choice hJn
  let p₀ (i : I) (j : J) := x + u i + v j ∈ B
  let p₁ (i : I) (j : J) := x + u i + v j + w ∈ B
  let D (i : I) (j : J) : ℤ := (if p₁ i j then 1 else 0) - (if p₀ i j then 1 else 0)
  let r (i : I) := D i j₀
  let c (j : J) := D i₀ j - D i₀ j₀
  have hw0 : 2 • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw])
  have hwn : w ≠ 0 := by
    intro he
    rw [he, addOrderOf_zero] at hw
    omega
  have hd (i : I) (j : J) : ¬ (p₀ i j ∧ p₁ i j) := by
    rintro ⟨h0,h1⟩
    apply hA2
    have hdiff : ¬ x + u i + v j + w = x + u i + v j := by
      intro he
      exact hwn (add_left_cancel (he.trans (add_zero _).symm))
    have he := isSpectrum_difference_forces_cyclotomic A B h _ h1 _ h0 hdiff
    rw [add_sub_cancel_left, hw] at he
    exact he
  have hD (i : I) (j : J) : D i j = r i + c j := by
    have he := somlai_full_mode_mixed_difference_periodic hP hQ Nat.prime_two B hTop
      (u i - u i₀) (v j - v j₀) w
      (by rw [nsmul_sub, hu, hu, sub_self]) (by rw [nsmul_sub, hv, hv, sub_self])
      hw0 (x + u i₀ + v j₀)
    rw [show x + u i₀ + v j₀ + (u i - u i₀) + (v j - v j₀) = x + u i + v j by abel,
      show x + u i₀ + v j₀ + (u i - u i₀) = x + u i + v j₀ by abel,
      show x + u i₀ + v j₀ + (v j - v j₀) = x + u i₀ + v j by abel] at he
    have hcast (i : I) (j : J) : (D i j : ℂ) =
        indicator B (x + u i + v j + w) - indicator B (x + u i + v j) := by
      simp only [D, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, p₀, p₁, indicator_apply]
    rw [← hcast, ← hcast, ← hcast, ← hcast] at he
    norm_cast at he
    dsimp only [r, c]
    omega
  rcases disjoint_two_rectangular_slices p₀ p₁ hd r c (by
    intro i j
    have hh := hD i j
    by_cases h₀ : p₀ i j <;> by_cases h₁ : p₁ i j <;>
      simpa [D, h₀, h₁] using hh) with hline | hline | hboard
  · exact Or.inl hline
  · exact Or.inr hline
  · obtain ⟨X, Y, hX, hXc, hY, hYc, h0, h1⟩ := hboard
    exact (somlai_no_checkerboard hP hQ hP3 hQ3 hI hJ A B h x w hw u v hu hv
      X Y hX hXc hY hYc h0 h1).elim

theorem somlai_top_zero_periodic_split {P Q : ℕ}
    [NeZero (P ^ 2 * Q * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q * 2))) (h : IsSpectrum _ A B)
    (hTop : cyclotomic (P ^ 2 * Q * 2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A) :
    ∃ Bp Bq : Finset (ZMod (P ^ 2 * Q * 2)),
      Disjoint Bp Bq ∧ Bp ∪ Bq = B ∧
      (∀ b ∈ Bp, ∀ s : ZMod (P ^ 2 * Q * 2), P • s = 0 → b + s ∈ Bp) ∧
      (∀ b ∈ Bq, ∀ s : ZMod (P ^ 2 * Q * 2), Q • s = 0 → b + s ∈ Bq) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let N := P ^ 2 * Q * 2
  let hdP : P ∣ N := dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
    (Nat.dvd_mul_right _ _)
  let hdQ : Q ∣ N := dvd_trans (Nat.dvd_mul_left _ _)
    (Nat.dvd_mul_right _ _)
  let hd2 : 2 ∣ N := Nat.dvd_mul_left _ _
  let u := singletonTwoAxis hdP
  let v := singletonTwoAxis hdQ
  let w := singletonTwoAxis hd2 (1 : ZMod 2)
  let Bp := singletonTwoFullLinePart P B
  let Bq := B \ Bp
  have hm (b : ZMod N) : b ∈ Bp ↔ b ∈ B ∧ ∀ s : ZMod N, P • s = 0 → b + s ∈ B :=
    mem_singletonTwoFullLinePart B b
  have hq (b : ZMod N) : b ∈ Bq ↔ b ∈ B ∧ b ∉ Bp := Finset.mem_sdiff
  have hPcard : 2 < Fintype.card (ZMod P) := by simpa only [ZMod.card] using hP3
  have hQcard : 2 < Fintype.card (ZMod Q) := by simpa only [ZMod.card] using hQ3
  have hu₀ : u 0 = 0 := singletonTwoAxis_zero hdP
  have hv₀ : v 0 = 0 := singletonTwoAxis_zero hdQ
  refine ⟨Bp, Bq, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr (fun b hb hp => ((hq b).mp hp).2 hb)
  · ext b
    constructor
    · intro hb
      rcases Finset.mem_union.mp hb with hp | hq'
      · exact ((hm b).mp hp).1
      · exact ((hq b).mp hq').1
    · intro hb
      by_cases hp : b ∈ Bp
      · exact Finset.mem_union.mpr (Or.inl hp)
      · exact Finset.mem_union.mpr (Or.inr ((hq b).mpr ⟨hb, hp⟩))
  · intro b hb s hs
    have hp := ((hm b).mp hb).2
    refine (hm _).mpr ⟨hp s hs, ?_⟩
    intro t ht
    rw [add_assoc]
    apply hp
    rw [nsmul_add, hs, ht, add_zero]
  · intro b hb s hs
    obtain ⟨hbB, hbP⟩ := (hq b).mp hb
    obtain ⟨j, rfl⟩ := (singletonTwoAxis_range_iff hdQ s).mpr hs
    rcases somlai_top_zero_cell_has_parallel_lines
      hP hQ hP3 hQ3 hPcard hQcard A B h hTop hA2 b w (singletonTwoAxis_two_order hd2)
      u v (singletonTwoAxis_nsmul hdP) (singletonTwoAxis_nsmul hdQ) with
      ⟨X₀, X₁, h0, _⟩ | ⟨Y₀, Y₁, h0, _⟩
    · have hB : b + v j ∈ B := by
        have hbX : (0 : ZMod P) ∈ X₀ := (h0 0 0).mp (by simpa only [hu₀, hv₀, add_zero] using hbB)
        simpa only [hu₀, add_zero] using (h0 0 j).mpr hbX
      refine (hq _).mpr ⟨hB, ?_⟩
      intro hPnew
      apply hbP
      refine (hm _).mpr ⟨hbB, ?_⟩
      intro t ht
      obtain ⟨i, rfl⟩ := (singletonTwoAxis_range_iff hdP t).mpr ht
      have hb' := ((hm _).mp hPnew).2 (u i) (singletonTwoAxis_nsmul hdP i)
      have hi : i ∈ X₀ := (h0 i j).mp (by simpa only [add_right_comm] using hb')
      simpa only [hv₀, add_zero] using (h0 i 0).mpr hi
    · exfalso
      apply hbP
      refine (hm _).mpr ⟨hbB, ?_⟩
      intro t ht
      obtain ⟨i, rfl⟩ := (singletonTwoAxis_range_iff hdP t).mpr ht
      have hY : (0 : ZMod Q) ∈ Y₀ := (h0 0 0).mp (by simpa only [hu₀, hv₀, add_zero] using hbB)
      simpa only [hv₀, add_zero] using (h0 i 0).mpr hY

/-- The odd-cardinality corollary of the actual periodic partition
requires no separate nonvanishing hypothesis at the singleton two. -/
theorem somlai_odd_top_zero_periodic_split {P Q : ℕ}
    [NeZero (P ^ 2 * Q * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q * 2))) (h : IsSpectrum _ A B)
    (hOdd : Odd A.card)
    (hTop : cyclotomic (P ^ 2 * Q * 2) ℤ ∣ maskPolynomial B) :
    ∃ Bp Bq : Finset (ZMod (P ^ 2 * Q * 2)),
      Disjoint Bp Bq ∧ Bp ∪ Bq = B ∧
      (∀ b ∈ Bp, ∀ s : ZMod (P ^ 2 * Q * 2), P • s = 0 → b + s ∈ Bp) ∧
      (∀ b ∈ Bq, ∀ s : ZMod (P ^ 2 * Q * 2), Q • s = 0 → b + s ∈ Bq) :=
  somlai_top_zero_periodic_split hP hQ hP3 hQ3 A B h hTop (fun hz =>
    (Nat.not_even_iff_odd.mpr hOdd)
      (even_iff_two_dvd.mpr (prime_dvd_card_of_pure_cyclotomic_mode (j := 0)
        Nat.prime_two A (by simpa using hz))))

theorem somlai_nonplanar_partner_forbids_prime_mode_pairs {P Q : ℕ}
    [NeZero (P^2*Q*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q*2))) (h : IsSpectrum _ A B)
    (hTop : ¬ cyclotomic (P^2*Q*2) ℤ ∣ maskPolynomial A)
    (hPlane : NoCoordPlane (somlaiLowTriple P Q 2 '' (↑B : Set _))) :
    (¬ (cyclotomic P ℤ ∣ maskPolynomial B ∧ cyclotomic (2*P) ℤ ∣ maskPolynomial B)) ∧
    (¬ (cyclotomic Q ℤ ∣ maskPolynomial B ∧ cyclotomic (2*Q) ℤ ∣ maskPolynomial B)) := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let z := fun (b : ZMod (P^2*Q*2)) => (somlaiLowTriple P Q 2 b).2.2
  let f := fun (b : ZMod (P^2*Q*2)) => (somlaiLowTriple P Q 2 b).1
  let g := fun (b : ZMod (P^2*Q*2)) => (somlaiLowTriple P Q 2 b).2.1
  have hcross a (ha : a ∈ (B : Set _)) b (hb : b ∈ (B : Set _)) (hneq : z a ≠ z b) :
      f a = f b ∨ g a = g b := by
    rcases somlai_low_agree_of_missing_top hP hQ Nat.prime_two A B h hTop a ha b hb with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hneq h3).elim
  have hpar a (_ : a ∈ (B : Set _)) : ∃ b ∈ (B : Set _), z a ≠ z b := by
    obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hPlane.2.2 (z a)
    exact ⟨b,hb,hne.symm⟩
  have hpD : 2*P ∣ P^2*Q*2 := by
    have he : P ∣ P^2*Q := (dvd_pow_self _ (by decide)).trans (Nat.dvd_mul_right _ _)
    simpa only [mul_comm] using (Nat.mul_dvd_mul_right he 2)
  have hqD : 2*Q ∣ P^2*Q*2 := by
    have he : Q ∣ P^2*Q := Nat.dvd_mul_left _ _
    simpa only [mul_comm] using (Nat.mul_dvd_mul_right he 2)
  obtain ⟨_,⟨b,hb,rfl⟩,_⟩ := hPlane.2.2 0
  constructor
  · rintro ⟨h₁,h₂⟩
    have hs (a) (ha : a ∈ (B : Set _)) (i : ZMod P) :
        ∃ c ∈ (B : Set _), z a = z c ∧ f c = i := by
      obtain ⟨c,hc,hz,hi⟩ := singleton_two_prime_mode_surjective_in_parity hP hP2 hpD B h₁ h₂ a ha i
      exact ⟨c,hc,hz.symm,hi⟩
    have H := singleton_two_surjective_cross_forces_plane
      (show 2 < Fintype.card (ZMod P) by rw [ZMod.card]; exact lt_of_le_of_ne hP.two_le hP2.symm)
      (B : Set _) f g z hcross hs hpar
    obtain ⟨_,⟨c,hc,rfl⟩,hne⟩ := hPlane.2.1 (g b)
    exact hne (H c hc b hb)
  · rintro ⟨h₁,h₂⟩
    have hs (a) (ha : a ∈ (B : Set _)) (i : ZMod Q) :
        ∃ c ∈ (B : Set _), z a = z c ∧ g c = i := by
      obtain ⟨c,hc,hz,hi⟩ := singleton_two_prime_mode_surjective_in_parity hQ hQ2 hqD B h₁ h₂ a ha i
      exact ⟨c,hc,hz.symm,hi⟩
    have H := singleton_two_surjective_cross_forces_plane
      (show 2 < Fintype.card (ZMod Q) by rw [ZMod.card]; exact lt_of_le_of_ne hQ.two_le hQ2.symm)
      (B : Set _) g f z (fun a ha b hb hn => (hcross a ha b hb hn).symm) hs hpar
    obtain ⟨_,⟨c,hc,rfl⟩,hne⟩ := hPlane.1 (f b)
    exact hne (H c hc b hb)

set_option maxHeartbeats 1000000 in
/-- At odd cardinality and R=2 a nonvanishing primitive mode forces
the opposite member into a low coordinate plane. The square-square
zero supplies an actual binary projected rectangle in every cell;
the parity obstruction makes each full projected line monochromatic,
and actual rectangle differences then force the primitive zero. -/
theorem somlai_odd_primitive_nonzero_forces_plane {P Q : ℕ}
    [NeZero (P^2*Q*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q*2))) (h : IsSpectrum _ A B)
    (hodd : ¬ 2 ∣ A.card)
    (hTop : ¬ cyclotomic (P^2*Q*2) ℤ ∣ maskPolynomial A) :
    ¬ NoCoordPlane (somlaiLowTriple P Q 2 '' (↑B : Set _)) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  intro hNP
  obtain ⟨_,⟨b,hb,rfl⟩,_⟩ := hNP.2.2 0
  have hm : cyclotomic (P^2*Q) ℤ ∣ maskPolynomial A := by
    rcases somlai_core_mode_or_low_coordinate_plane hP hQ Nat.prime_two A B h ⟨b,hb⟩ hTop
      with hzero | ⟨i,hi⟩ | ⟨j,hj⟩
    · exact hzero
    · obtain ⟨_,⟨d,hd,rfl⟩,hn⟩ := hNP.1 i
      exact (hn (hi d hd)).elim
    · obtain ⟨_,⟨d,hd,rfl⟩,hn⟩ := hNP.2.1 j
      exact (hn (hj d hd)).elim
  obtain ⟨hBP,hBQ⟩ := somlai_nonplanar_partner_forbids_prime_mode_pairs
    hP hQ hP2 hQ2 A B h hTop hNP
  have hB2 := (odd_cardinality_no_vertical_overlap A B h hodd).2.1
  let n := P^2*Q*2
  let hdP : P ∣ n := (dvd_pow_self P (by decide)).trans
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
  let hdQ : Q ∣ n := (Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _)
  let u := singletonTwoAxis hdP
  let v := singletonTwoAxis hdQ
  let w : ZMod n := (P^2*Q : ℕ)
  have hu (i : ZMod P) : P • u i = 0 := singletonTwoAxis_nsmul hdP i
  have hv (j : ZMod Q) : Q • v j = 0 := singletonTwoAxis_nsmul hdQ j
  have hP3 : 2 < P := lt_of_le_of_ne hP.two_le hP2.symm
  have hQ3 : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
  have hw : addOrderOf w = 2 := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left 2 (P^2*Q))
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at he
    exact he
  have hwn : w ≠ 0 := by
    intro he
    rw [he,addOrderOf_zero] at hw
    omega
  have hdis (x : ZMod n) : ¬ (x ∈ A ∧ x+w ∈ A) := by
    rintro ⟨hx,hxw⟩
    have hne : x+w ≠ x := fun he => hwn (add_left_cancel (he.trans (add_zero x).symm))
    apply hB2
    have he := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h)
      _ hxw _ hx hne
    rwa [add_sub_cancel_left,hw] at he
  have hu0 : u 0 = 0 := singletonTwoAxis_zero hdP
  have hv0 : v 0 = 0 := singletonTwoAxis_zero hdQ
  let : Fact (1 < P) := ⟨hP.one_lt⟩
  let : Fact (1 < Q) := ⟨hQ.one_lt⟩
  have hu1 : u (1 : ZMod P) ≠ 0 := fun he => (one_ne_zero : (1 : ZMod P) ≠ 0)
    (u.injective (he.trans hu0.symm))
  have hv1 : v (1 : ZMod Q) ≠ 0 := fun he => (one_ne_zero : (1 : ZMod Q) ≠ 0)
    (v.injective (he.trans hv0.symm))
  apply hTop
  apply singleton_two_primitive_zero_of_actual_rectangle A (u 1) (v 1) hu1 hv1
  intro x
  let L (i : ZMod P) (j : ZMod Q) := x + u i + v j
  let m (i : ZMod P) (j : ZMod Q) : ℕ := if L i j ∈ A ∨ L i j+w ∈ A then 1 else 0
  have hmCast i j : (m i j : ℂ) = alongOrbit 2 (indicator A) w (L i j) := by
    have hd := hdis (L i j)
    unfold alongOrbit
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, show (1 : Fin 2).val = 1 from by decide, zero_nsmul, one_nsmul, add_zero]
    by_cases h₀ : L i j ∈ A <;> by_cases h₁ : L i j+w ∈ A <;>
      simp [m,indicator_apply,h₀,h₁] at hd ⊢
  have hrect (i i' : ZMod P) (j j' : ZMod Q) : m i j + m i' j' = m i j' + m i' j := by
    have hs : P • (u i-u i') = 0 := by rw [nsmul_sub,hu,hu,sub_self]
    have ht : Q • (v j-v j') = 0 := by rw [nsmul_sub,hv,hv,sub_self]
    have he := somlai_core_mode_implies_marginal_rectangle hP hQ Nat.prime_two A hm w
      (u i-u i') (v j-v j') hw hs ht (L i' j')
    rw [show L i' j' + (u i-u i') + (v j-v j') = L i j by dsimp [L]; abel,
      show L i' j' + (u i-u i') = L i j' by dsimp [L]; abel,
      show L i' j' + (v j-v j') = L i' j by dsimp [L]; abel,
      ← hmCast,← hmCast,← hmCast,← hmCast] at he
    exact_mod_cast he
  have hmle i j : m i j ≤ 1 := by dsimp [m]; split <;> omega
  have hmn i j : m i j ≠ 0 → L i j ∈ A ∨ L i j+w ∈ A := by
    intro he
    by_contra hn
    exact he (ite_eq_right hn)
  have hmpositive i j (ha : L i j ∈ A) : m i j ≠ 0 := by simp [m,ha]
  rcases binary_rectangle_decompose m hmle hrect with ⟨f,hf⟩ | ⟨g,hg⟩
  · have hrow (i : ZMod P) (j j' : ZMod Q) (ha : L i j ∈ A) : L i j' ∈ A := by
      have hall (k : ZMod Q) : L i k ∈ A ∨ L i k+w ∈ A := hmn i k (by
        rw [hf i k,← hf i j]; exact hmpositive i j ha)
      exact singleton_two_line_unshifted_of_one hQ hQ3 A B h hBQ (x+u i) w hw
        v hv hall ⟨j,ha⟩ j'
    have heq (i : ZMod P) (j j' : ZMod Q) :
        indicator A (L i j) = indicator A (L i j') := by
      by_cases hm' : L i j ∈ A
      · simp [indicator_apply,hm',hrow i j j' hm']
      · have hn' : L i j' ∉ A := fun h' => hm' (hrow i j' j h')
        simp [indicator_apply,hm',hn']
    have h₁ := heq 1 1 0
    have h₂ := heq 0 1 0
    simp only [L,hu0,hv0,add_zero] at h₁ h₂
    rw [h₁,h₂]
  · have hcol (j : ZMod Q) (i i' : ZMod P) (ha : L i j ∈ A) : L i' j ∈ A := by
      have hperm (k : ZMod P) : L k j = (x+v j)+u k := by dsimp [L]; abel
      have hall (k : ZMod P) : (x+v j)+u k ∈ A ∨ (x+v j)+u k+w ∈ A := by
        rw [← hperm k]
        exact hmn k j (by rw [hg k j,← hg i j]; exact hmpositive i j ha)
      have hh := singleton_two_line_unshifted_of_one hP hP3 A B h hBP (x+v j) w hw
        u hu hall ⟨i,(hperm i) ▸ ha⟩ i'
      exact (hperm i').symm ▸ hh
    have heq (j : ZMod Q) (i i' : ZMod P) :
        indicator A (L i j) = indicator A (L i' j) := by
      by_cases hm' : L i j ∈ A
      · simp [indicator_apply,hm',hcol j i i' hm']
      · have hn' : L i' j ∉ A := fun h' => hm' (hcol j i' i h')
        simp [indicator_apply,hm',hn']
    have h₁ := heq 1 1 0
    have h₂ := heq 0 1 0
    simp only [L,hu0,hv0,add_zero] at h₁ h₂
    rw [h₁,h₂,add_comm]

/-- The nonplanar odd branch can enter the two-top-zero arguments with
both zeros proved on the original pair. -/
theorem somlai_odd_both_top_zero_of_nonplanar {P Q : ℕ}
    [NeZero (P^2*Q*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q*2))) (h : IsSpectrum _ A B)
    (hodd : ¬ 2 ∣ A.card)
    (hNPA : NoCoordPlane (somlaiLowTriple P Q 2 '' (↑A : Set _)))
    (hNPB : NoCoordPlane (somlaiLowTriple P Q 2 '' (↑B : Set _))) :
    (cyclotomic (P^2*Q*2) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (P^2*Q*2) ℤ ∣ maskPolynomial B) := by
  constructor
  · by_contra hz
    exact somlai_odd_primitive_nonzero_forces_plane hP hQ hP2 hQ2 A B h hodd hz hNPB
  · by_contra hz
    exact somlai_odd_primitive_nonzero_forces_plane hP hQ hP2 hQ2 B A
      (isSpectrum_swap h) (h.1.symm ▸ hodd) hz hNPA

end FugledeP2Q2R

#print axioms FugledeP2Q2R.somlai_odd_top_zero_periodic_split
#print axioms FugledeP2Q2R.somlai_odd_primitive_nonzero_forces_plane
#print axioms FugledeP2Q2R.somlai_odd_both_top_zero_of_nonplanar
