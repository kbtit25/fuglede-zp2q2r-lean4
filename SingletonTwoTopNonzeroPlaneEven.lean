module

public import SingletonTwoTopNonzeroPlane

/-! The singleton-two top nonzero reduction at arbitrary cardinality. -/

public section
open scoped BigOperators ZMod
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

private theorem singleton_two_full_line_choices_const {n s : ℕ} [NeZero n] [NeZero s]
    (hs : Nat.Prime s) (hs3 : 2 < s)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hf : ¬ (cyclotomic s ℤ ∣ maskPolynomial B ∧ cyclotomic (2*s) ℤ ∣ maskPolynomial B))
    (a w : ZMod n) (hw : addOrderOf w = 2)
    (u : ZMod s ↪ ZMod n) (hu : ∀ i, s • u i = 0)
    (p : ZMod s → ZMod 2)
    (hmem : ∀ i, a + u i + (if p i = 0 then 0 else w) ∈ A) :
    ∀ i j, p i = p j := by
  classical
  let sw (k : ZMod 2) : ZMod n := if k = 0 then 0 else w
  have hord {i j : ZMod s} (hij : i ≠ j) : addOrderOf (u i-u j) = s := by
    have h0 : s • (u i-u j) = 0 := by rw [nsmul_sub, hu, hu,sub_self]
    exact ((Nat.dvd_prime hs).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)).resolve_left
      (fun he => hij (u.injective (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp he))))
  have hforce {i j : ZMod s} {d : ℕ} (hd : d ≠ 1)
      (ho : addOrderOf (a + u i + sw (p i) - (a + u j + sw (p j))) = d) :
      cyclotomic d ℤ ∣ maskPolynomial B := by
    have hne : a + u i + sw (p i) ≠ a + u j + sw (p j) := by
      intro he
      rw [he,sub_self,addOrderOf_zero] at ho
      exact hd ho.symm
    have he := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h)
      _ (hmem i) _ (hmem j) hne
    change cyclotomic (addOrderOf (a + u i + sw (p i) - (a + u j + sw (p j)))) ℤ ∣
      maskPolynomial B at he
    rwa [ho] at he
  obtain ⟨i₀,j₀,hij,hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt p
    (by simpa only [ZMod.card] using hs3)
  have hB₁ : cyclotomic s ℤ ∣ maskPolynomial B := hforce (i := i₀) (j := j₀) hs.ne_one (by
    rw [hpij, show a + u i₀ + sw (p j₀) - (a + u j₀ + sw (p j₀)) = u i₀ - u j₀ by abel, hord hij])
  intro i j
  by_contra hpij'
  have hij' : i ≠ j := fun he => hpij' (congrArg p he)
  have hsw : addOrderOf (sw (p i) - sw (p j)) = 2 := by
    have hcases : (p i = 0 ∧ p j = 1) ∨ (p i = 1 ∧ p j = 0) :=
      (show ∀ a b : ZMod 2, a ≠ b → (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by decide) _ _ hpij'
    rcases hcases with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> simp [sw,hi,hj,hw,addOrderOf_neg]
  apply hf
  refine ⟨hB₁,hforce (i := i) (j := j) (by nlinarith [hs.two_le]) ?_⟩
  rw [show a + u i + sw (p i) - (a + u j + sw (p j)) =
    (u i - u j) + (sw (p i) - sw (p j)) by abel,
    (AddCommute.all _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime
      (by rw [hord hij',hsw]; exact (Nat.coprime_primes hs Nat.prime_two).mpr hs3.ne')]
  rw [hord hij',hsw,mul_comm]

private theorem singleton_two_full_line_no_double {n s : ℕ} [NeZero n] [NeZero s]
    (hs : Nat.Prime s) (hs3 : 2 < s)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hf : ¬ (cyclotomic s ℤ ∣ maskPolynomial B ∧ cyclotomic (2*s) ℤ ∣ maskPolynomial B))
    (a w : ZMod n) (hw : addOrderOf w = 2)
    (u : ZMod s ↪ ZMod n) (hu : ∀ i, s • u i = 0)
    (hc : ∀ i, a + u i ∈ A ∨ a + u i + w ∈ A) (i : ZMod s) :
    ¬ (a+u i ∈ A ∧ a+u i+w ∈ A) := by
  classical
  rintro ⟨h₀,h₁⟩
  let p (j : ZMod s) : ZMod 2 := if a + u j ∈ A then 0 else 1
  let q (j : ZMod s) : ZMod 2 := if j = i then 1 else p j
  have hp (j : ZMod s) : a + u j + (if p j = 0 then 0 else w) ∈ A := by
    by_cases hj : a + u j ∈ A
    · simp [p,hj]
    · simpa [p,hj] using (hc j).resolve_left hj
  have hq (j : ZMod s) : a + u j + (if q j = 0 then 0 else w) ∈ A := by
    by_cases hj : j = i
    · subst j
      simpa [q] using h₁
    · simpa [q,hj] using hp j
  have H := singleton_two_full_line_choices_const hs hs3 A B h hf a w hw u hu p hp
  have K := singleton_two_full_line_choices_const hs hs3 A B h hf a w hw u hu q hq
  let : Fact (1 < s) := ⟨hs.one_lt⟩
  obtain ⟨j,hj⟩ := exists_ne i
  have he : p i = q i := calc
    p i = p j := H _ _
    _ = q j := by simp [q,hj]
    _ = q i := K _ _
  simp [p,q,h₀] at he

private theorem singleton_two_all_sizes_line_unshifted_of_one {n s : ℕ} [NeZero n] [NeZero s]
    (hs : Nat.Prime s) (hs3 : 2 < s)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hf : ¬ (cyclotomic s ℤ ∣ maskPolynomial B ∧ cyclotomic (2*s) ℤ ∣ maskPolynomial B))
    (a w : ZMod n) (hw : addOrderOf w = 2)
    (u : ZMod s ↪ ZMod n) (hu : ∀ i, s • u i = 0)
    (hc : ∀ i, a + u i ∈ A ∨ a + u i + w ∈ A)
    (hfirst : ∃ i, a + u i ∈ A) : ∀ i, a + u i ∈ A := by
  classical
  let sw (k : ZMod 2) : ZMod n := if k = 0 then 0 else w
  let p (i : ZMod s) : ZMod 2 := if a + u i ∈ A then 0 else 1
  have hmem (i : ZMod s) : a + u i + sw (p i) ∈ A := by
    by_cases hh : a + u i ∈ A
    · simp [p, sw, hh]
    · have hh' := (hc i).resolve_left hh
      simpa [p, sw, hh] using hh'
  have hsame := singleton_two_full_line_choices_const hs hs3 A B h hf a w hw u hu p hmem
  obtain ⟨j,hj⟩ := hfirst
  intro i
  have hpi : p i = 0 := (hsame i j).trans (by simp [p,hj])
  simpa [sw,hpi] using hmem i

private theorem singleton_two_all_sizes_primitive_zero_of_actual_rectangle {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (s t : ZMod n) (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : ∀ x, indicator A (x+s+t) + indicator A x =
      indicator A (x+s) + indicator A (x+t)) :
    cyclotomic n ℤ ∣ maskPolynomial A := by
  let f := indicator A
  let g := (fun x => f (x+t)) - f
  have hper : ∀ x, g (x+s) = g x := by
    intro x
    change f (x+s+t) - f (x+s) = f (x+t) - f x
    linear_combination hr x
  have hx (o : ZMod n) (ho : o ≠ 0) : character n o (-1) ≠ 1 := by
    intro he
    rw [character_eq_stdAddChar] at he
    have hh := ZMod.injective_stdAddChar (he.trans (AddChar.map_zero_eq_one _).symm)
    exact ho (by simpa using hh)
  have hh : 𝓕 f (-1) = 0 := by
    by_contra hn
    have hg : 𝓕 g (-1) ≠ 0 := by
      change 𝓕 ((fun x => f (x+t)) - f) (-1) ≠ 0
      rw [map_sub,Pi.sub_apply,dft_translate,← sub_one_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (hx t ht)) hn
    exact hx s hs ((periodic_iff_fourier_support g s).mp hper _ hg)
  have h2 : ∑ a ∈ A, character n a (1 : ZMod n) = 0 := by
    change 𝓕 (indicator A) (-1) = 0 at hh
    simpa only [dft_indicator,neg_neg] using hh
  have hone : addOrderOf (1 : ZMod n) = n := by
    rw [← Nat.cast_one (R := ZMod n), ZMod.addOrderOf_coe _ (NeZero.ne n),
      Nat.gcd_one_right,Nat.div_one]
  simpa only [hone] using (spectral_sum_zero_iff_cyclotomic_order A 1).mp h2

set_option maxHeartbeats 1000000 in
/-- The primitive-nonzero reduction for R=2, with no cardinality or
singleton-mode assumption. Nonnegative projected rectangle identities
force every double lift onto a full projected line. The latter has a
unique lift parity by the two Fourier-mode obstruction; the projected
rectangle is therefore actually binary. -/
theorem singleton_two_primitive_nonzero_forces_plane {P Q : ℕ}
    [NeZero (P^2*Q^2*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hTop : ¬ cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) :
    ¬ NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _)) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  intro hNP
  obtain ⟨_,⟨b,hb,rfl⟩,_⟩ := hNP.2.2 0
  have hm : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
    rcases double_square_mode_or_low_coordinate_plane hP hQ Nat.prime_two A B h ⟨b,hb⟩ hTop
      with hzero | ⟨i,hi⟩ | ⟨j,hj⟩
    · exact hzero
    · obtain ⟨_,⟨d,hd,rfl⟩,hn⟩ := hNP.1 i
      exact (hn (hi d hd)).elim
    · obtain ⟨_,⟨d,hd,rfl⟩,hn⟩ := hNP.2.1 j
      exact (hn (hj d hd)).elim
  obtain ⟨hBP,hBQ⟩ := singleton_two_nonplanar_partner_forbids_prime_mode_pairs
    hP hQ hP2 hQ2 A B h hTop hNP
  let n := P^2*Q^2*2
  let hdP : P ∣ n := (dvd_pow_self P (by decide)).trans
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
  let hdQ : Q ∣ n := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
  let u := singletonTwoAxis hdP
  let v := singletonTwoAxis hdQ
  let w : ZMod n := (P^2*Q^2 : ℕ)
  have hu (i : ZMod P) : P • u i = 0 := singletonTwoAxis_nsmul hdP i
  have hv (j : ZMod Q) : Q • v j = 0 := singletonTwoAxis_nsmul hdQ j
  have hP3 : 2 < P := lt_of_le_of_ne hP.two_le hP2.symm
  have hQ3 : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
  have hw : addOrderOf w = 2 := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left 2 (P^2*Q^2))
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at he
    exact he
  have hu0 : u 0 = 0 := singletonTwoAxis_zero hdP
  have hv0 : v 0 = 0 := singletonTwoAxis_zero hdQ
  let : Fact (1 < P) := ⟨hP.one_lt⟩
  let : Fact (1 < Q) := ⟨hQ.one_lt⟩
  have hu1 : u (1 : ZMod P) ≠ 0 := fun he => (one_ne_zero : (1 : ZMod P) ≠ 0)
    (u.injective (he.trans hu0.symm))
  have hv1 : v (1 : ZMod Q) ≠ 0 := fun he => (one_ne_zero : (1 : ZMod Q) ≠ 0)
    (v.injective (he.trans hv0.symm))
  apply hTop
  apply singleton_two_all_sizes_primitive_zero_of_actual_rectangle A (u 1) (v 1) hu1 hv1
  intro x
  let L (i : ZMod P) (j : ZMod Q) := x + u i + v j
  let m (i : ZMod P) (j : ZMod Q) : ℕ :=
    (if L i j ∈ A then 1 else 0) + (if L i j+w ∈ A then 1 else 0)
  have hmCast i j : (m i j : ℂ) = alongOrbit 2 (indicator A) w (L i j) := by
    unfold alongOrbit
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, show (1 : Fin 2).val = 1 from by decide, zero_nsmul, one_nsmul, add_zero]
    by_cases h₀ : L i j ∈ A <;> by_cases h₁ : L i j+w ∈ A <;>
      norm_num [m,indicator_apply,h₀,h₁]
  have hrect (i i' : ZMod P) (j j' : ZMod Q) : m i j + m i' j' = m i j' + m i' j := by
    have hs : P • (u i-u i') = 0 := by rw [nsmul_sub,hu,hu,sub_self]
    have ht : Q • (v j-v j') = 0 := by rw [nsmul_sub,hv,hv,sub_self]
    have he := square_square_mode_implies_marginal_rectangle hP hQ Nat.prime_two A hm w
      (u i-u i') (v j-v j') hw hs ht (L i' j')
    rw [show L i' j' + (u i-u i') + (v j-v j') = L i j by dsimp [L]; abel,
      show L i' j' + (u i-u i') = L i j' by dsimp [L]; abel,
      show L i' j' + (v j-v j') = L i' j by dsimp [L]; abel,
      ← hmCast,← hmCast,← hmCast,← hmCast] at he
    exact_mod_cast he
  have hmn i j : m i j ≠ 0 → L i j ∈ A ∨ L i j+w ∈ A := by
    intro he
    by_contra! hn
    exact he (by simp [m,hn.1,hn.2])
  have hmpositive i j (ha : L i j ∈ A) : m i j ≠ 0 := by simp [m,ha]
  obtain ⟨r,c,hdecomp⟩ := nonnegative_rectangle_decompose m hrect
  have hdis i j : ¬ (L i j ∈ A ∧ L i j+w ∈ A) := by
    rintro ⟨h₀,h₁⟩
    have hval : m i j = 2 := by simp [m,h₀,h₁]
    have hpos : 0 < r i ∨ 0 < c j := by
      have he := hdecomp i j
      omega
    rcases hpos with hR | hC
    · have hfull (k : ZMod Q) : L i k ∈ A ∨ L i k+w ∈ A :=
        hmn i k (by rw [hdecomp]; omega)
      exact singleton_two_full_line_no_double hQ hQ3 A B h hBQ (x+u i) w hw v hv hfull j ⟨h₀,h₁⟩
    · have hperm (k : ZMod P) : L k j = (x+v j)+u k := by dsimp [L]; abel
      have hfull (k : ZMod P) : (x+v j)+u k ∈ A ∨ (x+v j)+u k+w ∈ A := by
        rw [← hperm k]
        exact hmn k j (by rw [hdecomp]; omega)
      exact singleton_two_full_line_no_double hP hP3 A B h hBP (x+v j) w hw u hu hfull i
        ⟨(hperm i) ▸ h₀,(hperm i) ▸ h₁⟩
  have hmle i j : m i j ≤ 1 := by
    have hd := hdis i j
    by_cases h₀ : L i j ∈ A <;> by_cases h₁ : L i j+w ∈ A <;> simp [m,h₀,h₁] at hd ⊢
  rcases binary_rectangle_decompose m hmle hrect with ⟨f,hf⟩ | ⟨g,hg⟩
  · have hrow (i : ZMod P) (j j' : ZMod Q) (ha : L i j ∈ A) : L i j' ∈ A := by
      have hall (k : ZMod Q) : L i k ∈ A ∨ L i k+w ∈ A := hmn i k (by
        rw [hf i k,← hf i j]; exact hmpositive i j ha)
      exact singleton_two_all_sizes_line_unshifted_of_one hQ hQ3 A B h hBQ (x+u i) w hw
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
      have hh := singleton_two_all_sizes_line_unshifted_of_one hP hP3 A B h hBP (x+v j) w hw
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

/-- The nonplanar branch can enter the two-top-zero arguments with
both zeros proved on the original pair. -/
theorem singleton_two_both_top_zero_of_nonplanar {P Q : ℕ}
    [NeZero (P^2*Q^2*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hNPA : NoCoordPlane (lowTriple P Q 2 '' (↑A : Set _)))
    (hNPB : NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _))) :
    (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B) := by
  constructor
  · by_contra hz
    exact singleton_two_primitive_nonzero_forces_plane hP hQ hP2 hQ2 A B h hz hNPB
  · by_contra hz
    exact singleton_two_primitive_nonzero_forces_plane hP hQ hP2 hQ2 B A
      (isSpectrum_swap h) hz hNPA

end FugledeP2Q2R
#print axioms FugledeP2Q2R.singleton_two_primitive_nonzero_forces_plane
#print axioms FugledeP2Q2R.singleton_two_both_top_zero_of_nonplanar
