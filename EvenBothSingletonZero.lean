module

public import EvenDivisor
public import Mathlib.LinearAlgebra.Trace
public import PeriodicModeBridge

/-! Rank-trace divisibility for crossed periodic frequency components. The
coordinate slice is a genuine block of a spectral projection, not an
assumed block decomposition or a claim of a spectral-pair descent. -/

public section

open scoped BigOperators
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- Forward invariance of a finite frequency set under translation kills its
sum at every point where that translation has a nontrivial phase. -/
private theorem character_sum_eq_zero_of_period {n : ℕ} [NeZero n]
    (D : Finset (ZMod n)) (t w : ZMod n)
    (hD : ∀ b ∈ D, b + t ∈ D) (ht : character n w t ≠ 1) :
    ∑ b ∈ D, character n w b = 0 := by
  classical
  let e := (Equiv.addRight t).toEmbedding
  have hsub : D.map e ⊆ D := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    exact hD b hb
  have heq : D.map e = D := Finset.eq_of_subset_of_card_le hsub (by simp)
  have he (b : ZMod n) : character n w (b + t) =
      character n w b * character n w t := by
    simp only [character_eq_stdAddChar, mul_add, AddChar.map_add_eq_mul]
  have hs : (∑ b ∈ D, character n w b) * character n w t =
      ∑ b ∈ D, character n w b := by
    rw [Finset.sum_mul]
    simp_rw [← he]
    calc
      _ = ∑ b ∈ D.map e, character n w b := (Finset.sum_map D e _).symm
      _ = _ := by rw [heq]
  by_contra h
  exact ht (mul_left_cancel₀ h (hs.trans (mul_one _).symm))

/-- Let D be part of the spectrum B of A. If for every difference from an
actual slice C of A to its complement, either D or its complement in B is
periodic by a translation with nontrivial phase at that difference, then
|A| divides |D|·|C|. The period may vary with the difference. -/
theorem spectral_part_card_mul_slice_card_dvd {n : ℕ} [NeZero n]
    (A B C D : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hA : A.Nonempty) (hC : C ⊆ A) (hD : D ⊆ B)
    (hsep : ∀ x ∈ C, ∀ y ∈ A, y ∉ C → ∃ t : ZMod n,
      character n (y - x) t ≠ 1 ∧
        ((∀ b ∈ D, b + t ∈ D) ∨ (∀ b ∈ B \ D, b + t ∈ B \ D))) :
    A.card ∣ D.card * C.card := by
  classical
  let m : ℂ := A.card
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  let U : Matrix ↥D ↥A ℂ := fun b x => character n x b
  let V : Matrix ↥A ↥D ℂ := fun x b => character n x (-↑b) * m⁻¹
  let M : Matrix ↥A ↥A ℂ := V * U
  let e : ↥C → ↥A := fun x => ⟨x.val, hC x.property⟩
  let S : Matrix ↥C ↥C ℂ := M.submatrix e e
  have hmul (x u v : ZMod n) :
      character n x u * character n x (-v) = character n x (u - v) := by
    simp only [character_eq_stdAddChar, ← AddChar.map_add_eq_mul, sub_eq_add_neg, mul_add]
  have huv : U * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ x : ↥A, character n x i * (character n x (-↑j) * m⁻¹)) = _
    simp_rw [← mul_assoc, hmul]
    rw [← Finset.sum_mul, A.sum_coe_sort (fun x => character n x (↑i - ↑j)), Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [sub_self, character_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one,
        Finset.sum_const, nsmul_one, ite_true]
      exact mul_inv_cancel₀ hm
    · have hne : (i : ZMod n) ≠ (j : ZMod n) := fun he => hij (Subtype.ext he)
      rw [h.2 i (hD i.property) j (hD j.property) hne, zero_mul, ite_eq_right hij]
  have hMM : M * M = M := by
    change (V * U) * (V * U) = V * U
    calc
      _ = V * (U * V) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [huv, Matrix.mul_one]
  let K (x y : ZMod n) : ℂ := (∑ b ∈ D, character n (y - x) b) * m⁻¹
  have hmK (x y : ↥A) : M x y = K x y := by
    change (V * U) x y = _
    rw [Matrix.mul_apply]
    change (∑ b : ↥D, (character n x (-↑b) * m⁻¹) * character n y b) = _
    have he (b : ZMod n) :
        (character n x (-b) * m⁻¹) * character n y b =
          character n ((y : ZMod n) - x) b * m⁻¹ := by
      rw [mul_right_comm]
      congr 1
      simp only [character_eq_stdAddChar, ← AddChar.map_add_eq_mul, mul_neg, sub_mul]
      rw [sub_eq_add_neg, add_comm]
    simp_rw [he]
    rw [← Finset.sum_mul, D.sum_coe_sort (fun b => character n ((y : ZMod n) - x) b)]
  have hKzero {x y : ZMod n} (hx : x ∈ C) (hy : y ∈ A) (hy' : y ∉ C) :
      K x y = 0 := by
    obtain ⟨t,ht,hp⟩ := hsep x hx y hy hy'
    have hz (E : Finset (ZMod n)) (hE : ∀ b ∈ E, b + t ∈ E) :
        ∑ b ∈ E, character n (y - x) b = 0 :=
      character_sum_eq_zero_of_period E t (y - x) hE ht
    change (∑ b ∈ D, character n (y - x) b) * m⁻¹ = 0
    rcases hp with hp | hp
    · rw [hz D hp, zero_mul]
    · have hne : y ≠ x := fun ee => hy' (ee.symm ▸ hx)
      have hall : ∑ b ∈ B, character n (y - x) b = 0 := by
        simpa only [character_eq_stdAddChar, mul_comm (y - x)] using
          (isSpectrum_swap h).2 y hy x (hC hx) hne
      have hc := Finset.sum_sdiff hD (f := fun b => character n (y - x) b)
      rw [hz (B \ D) hp, zero_add, hall] at hc
      rw [hc, zero_mul]
  have hS : S * S = S := by
    ext i j
    have ha := congrArg (fun W : Matrix ↥A ↥A ℂ => W (e i) (e j)) hMM
    change (M * M) (e i) (e j) = M (e i) (e j) at ha
    rw [Matrix.mul_apply] at ha ⊢
    simp only [S, Matrix.submatrix_apply, hmK] at ha ⊢
    rw [C.sum_coe_sort (fun z => K i z * K z j),
      A.sum_coe_sort (fun z => K i z * K z j)] at *
    rw [← Finset.sum_subset hC (fun y hy hy' => by rw [hKzero i.property hy hy', zero_mul])] at ha
    exact ha
  have hi : IsIdempotentElem S.toLin' := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hS]
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq] at htr
  let r := Module.finrank ℂ (LinearMap.range S.toLin')
  have hdiag (x : ↥C) : S x x = (D.card : ℂ) * m⁻¹ := by
    simp [S, hmK, K, character_eq_stdAddChar]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at htr
  have ht' : (C.card : ℂ) * D.card = r * m := by
    calc
      _ = ((C.card : ℂ) * (D.card * m⁻¹)) * m := by
        rw [mul_assoc (C.card : ℂ), mul_assoc, inv_mul_cancel₀ hm, mul_one]
      _ = _ := by rw [htr]
  refine ⟨r, ?_⟩
  have hh : (C.card : ℂ) * D.card = (r : ℂ) * A.card := ht'
  exact_mod_cast (show (D.card : ℂ) * C.card = A.card * r by
    simpa only [mul_comm (D.card : ℂ), mul_comm (A.card : ℂ)] using hh)

private theorem cofactor_period_dvd_card {n k d : ℕ} [NeZero n] (he : n = k * d)
    (E : Finset (ZMod n)) (h : ∀ x ∈ E, x + (k : ZMod n) ∈ E) : d ∣ E.card := by
  subst n
  let : NeZero k := ⟨fun hk => (NeZero.ne (k * d)) (by simp [hk])⟩
  let : NeZero d := ⟨fun hd => (NeZero.ne (k * d)) (by simp [hd])⟩
  have hcopy := eq_fiberPreimage_of_torsion_closure (m := k) (k := d) E ?_
  · rw [hcopy, card_fiberPreimage]
    exact Nat.dvd_mul_left _ _
  · intro x hx z hz
    have hk : k ∣ z.val := by
      have hdz : (↑(d * z.val : ℕ) : ZMod (k * d)) = 0 := by
        rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (NeZero.ne d))
      simpa only [mul_comm d k] using (ZMod.natCast_eq_zero_iff _ _).mp hdz
    obtain ⟨i, hi⟩ := hk
    have hh (j : ℕ) : x + (↑(k * j : ℕ) : ZMod (k * d)) ∈ E := by
      induction j with
      | zero => simpa using hx
      | succ j hj =>
        rw [Nat.mul_succ, Nat.cast_add, ← add_assoc]
        exact h _ hj
    simpa only [← hi, ZMod.natCast_zmod_val] using hh i

theorem nontrivial_cofactor_phase {n k d : ℕ} [NeZero n] (he : n = k * d)
    (hd : d ∣ n) (x : ZMod n) (hx : ZMod.castHom hd (ZMod d) x ≠ 0) :
    character n x (k : ZMod n) ≠ 1 := by
  intro hh
  apply hx
  have hk : k ≠ 0 := fun h => (NeZero.ne n) (by simp [he, h])
  rw [character_eq_stdAddChar, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at hh
  have hmul := ZMod.injective_stdAddChar hh
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hmul
  have hdvd' : k * d ∣ k * x.val := by simpa only [← he, mul_comm k x.val] using hmul
  have hdvd := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hk) hdvd' 
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hdvd

/-- In the crossed balanced branch, if B has both paired and unpaired
points under the parity flip, every joint low-Q/parity slice of A has
cardinality divisible by P. The genuine top zero of B and missing
P-mode of A produce the frequency components used in the rank argument.
No mod-Q/parity block structure is assumed. -/
theorem balanced_crossed_slice_cardinality {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * P * Q)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A)
    (hpaired : ∃ b ∈ B, b + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∈ B)
    (hunpaired : ∃ b ∈ B, b + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∉ B)
    (v : ZMod Q) (z : ZMod 2) :
    let n := P ^ 2 * Q ^ 2 * 2
    let f := ZMod.castHom (show Q ∣ n from dvd_trans
      (dvd_trans (dvd_pow_self Q (by decide : 2 ≠ 0)) (Nat.dvd_mul_left _ _))
      (Nat.dvd_mul_right _ _)) (ZMod Q)
    let g := ZMod.castHom (Nat.dvd_mul_left 2 (P ^ 2 * Q ^ 2)) (ZMod 2)
    let c := (A.filter fun a => f a = v ∧ g a = z).card
    (cyclotomic Q ℤ ∣ maskPolynomial A) ∧ P ∣ c ∧ (c = 0 ∨ c = P ∨ c = 2 * P) := by
  classical
  dsimp only
  let n := P ^ 2 * Q ^ 2 * 2
  let si := P * Q ^ 2 * 2
  let ti := P ^ 2 * Q * 2
  let wi := P ^ 2 * Q ^ 2
  let s : ZMod n := si
  let t : ZMod n := ti
  let w : ZMod n := wi
  have heP : n = si * P := by dsimp [n, si]; ring
  have heQ : n = ti * Q := by dsimp [n, ti]; ring
  have he2 : n = wi * 2 := rfl
  have hPd : P ∣ n := ⟨si, heP.trans (mul_comm _ _)⟩
  have hQd : Q ∣ n := ⟨ti, heQ.trans (mul_comm _ _)⟩
  have h2d : 2 ∣ n := Nat.dvd_mul_left _ _
  let f := ZMod.castHom hQd (ZMod Q)
  let g := ZMod.castHom h2d (ZMod 2)
  let C := A.filter fun a => f a = v ∧ g a = z
  let D := B.filter fun b => b + w ∉ B
  change (cyclotomic Q ℤ ∣ maskPolynomial A) ∧ P ∣ C.card ∧
    (C.card = 0 ∨ C.card = P ∨ C.card = 2 * P)
  have hs : addOrderOf s = P := by
    have hp' : n / P = si := (congrArg (fun n => n / P) heP).trans
      (Nat.mul_div_cancel _ hP.pos)
    simpa only [hp', s] using addOrderOf_cast_cofactor hPd
  have ht : addOrderOf t = Q := by
    have hq' : n / Q = ti := (congrArg (fun n => n / Q) heQ).trans
      (Nat.mul_div_cancel _ hQ.pos)
    simpa only [hq', t] using addOrderOf_cast_cofactor hQd
  have hw : addOrderOf w = 2 := by
    have h2' : n / 2 = wi := Nat.mul_div_cancel _ (by decide)
    simpa only [h2', w] using addOrderOf_cast_cofactor h2d
  have ht0 : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have hw0 : 2 • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw])
  have hdiff := mixed_difference_zero_of_missing_prime hP hQ Nat.prime_two hPodd
    B A h hTopB hPA s t w hs ht0 hw0
  have hc : C ⊆ A := Finset.filter_subset _ _
  have hd : D ⊆ B := Finset.filter_subset _ _
  have htD (b) (hb : b ∈ D) : b + t ∈ D := by
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hb
    apply Finset.mem_filter.mpr
    have he := hdiff b
    by_cases hb' : b + t ∈ B <;> by_cases hn' : b + t + w ∈ B
    · norm_num [indicator_apply, hb, hn, hb', hn'] at he
    · exact ⟨hb', hn'⟩
    · norm_num [indicator_apply, hb, hn, hb', hn'] at he
    · norm_num [indicator_apply, hb, hn, hb', hn'] at he
  have hwE (b) (hb : b ∈ B \ D) : b + w ∈ B \ D := by
    have hsimp : b + w + w = b := by
      rw [add_assoc, ← two_nsmul, hw0, add_zero]
    simp only [D, Finset.mem_sdiff, Finset.mem_filter, hsimp] at hb ⊢
    tauto
  have htCard : Q ∣ D.card := cofactor_period_dvd_card heQ D htD
  have hwCard : 2 ∣ (B \ D).card := cofactor_period_dvd_card he2 (B \ D) hwE
  have hcount := Finset.card_sdiff_add_card_eq_card hd
  rw [h.1, hsize] at hcount
  have hEven : 2 ∣ D.card := by
    obtain ⟨a,ha⟩ := hwCard
    refine ⟨P * Q - a, ?_⟩
    rw [show 2 * P * Q = 2 * (P * Q) by ring, ha] at hcount
    omega
  have h2Q : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd'
    rcases (Nat.dvd_prime hQ).mp hd' with hd' | hd' <;> omega)
  obtain ⟨c,hcD⟩ := h2Q.mul_dvd_of_dvd_of_dvd hEven htCard
  have hDne : D.Nonempty := by
    obtain ⟨b,hb,hbw⟩ := hunpaired
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,hbw⟩⟩
  have hEne : (B \ D).Nonempty := by
    obtain ⟨b,hb,hbw⟩ := hpaired
    exact ⟨b,Finset.mem_sdiff.mpr ⟨hb, fun h' => (Finset.mem_filter.mp h').2 hbw⟩⟩
  have hDpos := Finset.card_pos.mpr hDne
  have hEpos := Finset.card_pos.mpr hEne
  have hclt : c < P := by
    have hl : (2 * Q) * c < (2 * Q) * P := by
      rw [← hcD, show 2 * Q * P = 2 * P * Q by ac_rfl]
      omega
    exact Nat.lt_of_mul_lt_mul_left hl
  have hcpos : 0 < c := by
    by_contra! hh
    interval_cases c
    simp only [mul_zero] at hcD
    omega
  have hA : A.Nonempty := Finset.card_pos.mp (by
    rw [hsize]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hP.pos) hQ.pos)
  have hslice := spectral_part_card_mul_slice_card_dvd A B C D h hA hc hd (by
    intro x hx y hy hy'
    obtain ⟨_,hxq,hx2⟩ := Finset.mem_filter.mp hx
    by_cases hyq : f y = v
    · have hy2 : g y ≠ z := fun hh => hy' (Finset.mem_filter.mpr ⟨hy,hyq,hh⟩)
      have hne : g (y - x) ≠ 0 := by
        rw [map_sub]
        exact sub_ne_zero.mpr (by rwa [hx2])
      exact ⟨w, nontrivial_cofactor_phase he2 h2d (y - x) hne, Or.inr hwE⟩
    · have hne : f (y - x) ≠ 0 := by
        rw [map_sub]
        exact sub_ne_zero.mpr (by rwa [hxq])
      exact ⟨t, nontrivial_cofactor_phase heQ hQd (y - x) hne, Or.inl htD⟩)
  rw [hsize, hcD, show 2 * P * Q = (2 * Q) * P by ac_rfl, mul_assoc (2 * Q) c] at hslice
  have hPc : P ∣ c * C.card := Nat.dvd_of_mul_dvd_mul_left
    (Nat.mul_pos (by decide) hQ.pos) hslice
  have hCd := (hP.dvd_mul.mp hPc).resolve_left fun hd' =>
    (not_le_of_gt hclt) (Nat.le_of_dvd hcpos hd')
  have hQmode : cyclotomic Q ℤ ∣ maskPolynomial A := by
    obtain ⟨b, hb⟩ := hDne
    have hne : b + t ≠ b := by
      intro he
      have he' : t = 0 := add_left_cancel (he.trans (add_zero b).symm)
      rw [he', addOrderOf_zero] at ht
      exact hQ.ne_one ht.symm
    simpa only [add_sub_cancel_left, ht] using
      isSpectrum_difference_forces_cyclotomic A B h (b + t) (hd (htD _ hb)) b (hd hb) hne
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hres := card_eq_prime_mul_residueCount hQ A hQd hQmode v
  rw [hsize, show 2 * P * Q = Q * (2 * P) by ac_rfl] at hres
  have hres' := Nat.eq_of_mul_eq_mul_left hQ.pos hres
  have hle : C.card ≤ 2 * P := by
    rw [hres']
    exact Finset.card_le_card (fun a ha =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩)
  refine ⟨hQmode, hCd, ?_⟩
  obtain ⟨k,hk⟩ := hCd
  have hk₂ : k ≤ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hP.pos
    rw [← hk]
    simpa only [mul_comm P 2] using hle
  interval_cases k
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (Or.inl (by simpa using hk))
  · exact Or.inr (Or.inr (by simpa only [mul_comm P 2] using hk))

end FugledeP2Q2R

#print axioms FugledeP2Q2R.spectral_part_card_mul_slice_card_dvd

#print axioms FugledeP2Q2R.balanced_crossed_slice_cardinality
