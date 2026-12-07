module

public import PeriodicSlices
public import PrimeProjection
public import BothTopLowSignatures

/-! Tetrahedron elimination in the both-top-nonvanishing branch. Binary
rectangles and one missing opposite low mode give a global nonzero period,
contradicting the top mode. The separate quotient obstruction uses that
four odd-order roots of unity cannot sum to zero. -/

public section

open scoped BigOperators ComplexConjugate ZMod
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private theorem opposite_of_four_unit_sum {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : a + (b + (c + d)) = 0) :
    a + b = 0 ∨ a + c = 0 ∨ a + d = 0 := by
  by_cases hab : a + b = 0
  · exact Or.inl hab
  have ha' : a * conj a = 1 := by simp [Complex.mul_conj', ha]
  have hb' : b * conj b = 1 := by simp [Complex.mul_conj', hb]
  have hc' : c * conj c = 1 := by simp [Complex.mul_conj', hc]
  have hd' : d * conj d = 1 := by simp [Complex.mul_conj', hd]
  have hone : a + b = -(c + d) := by linear_combination h
  have hconj := congrArg (fun z : ℂ => conj z) hone
  simp only [map_add, map_neg] at hconj
  have hl : a * b * (conj a + conj b) = a + b := by
    calc
      _ = b * (a * conj a) + a * (b * conj b) := by ring
      _ = _ := by rw [ha', hb']; ring
  have hr : c * d * (conj c + conj d) = c + d := by
    calc
      _ = d * (c * conj c) + c * (d * conj d) := by ring
      _ = _ := by rw [hc', hd']; ring
  have hs : conj a + conj b ≠ 0 := by
    intro hs
    rw [hs, mul_zero] at hl
    exact hab hl.symm
  have heq : a * b = c * d := by
    apply mul_right_cancel₀ hs
    rw [hl, hconj, mul_neg, hr, hone]
  refine Or.inr (mul_eq_zero.mp (show (a + c) * (a + d) = 0 from ?_))
  calc
    _ = a * (a + (c + d)) + c * d := by ring
    _ = 0 := by rw [← heq]; linear_combination a * h

private theorem odd_pow_one_forbids_opposites {m : ℕ} (hm : Odd m) {z w : ℂ}
    (hz : z ^ m = 1) (hw : w ^ m = 1) : z + w ≠ 0 := by
  intro h
  have he : z = -w := eq_neg_of_add_eq_zero_left h
  rw [he, hm.neg_pow, hw] at hz
  exact (by norm_num : (-1 : ℂ) ≠ 1) hz

private theorem sum_four_odd_roots_ne_zero {m : ℕ} (hm : Odd m)
    {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (ha' : a ^ m = 1) (hb' : b ^ m = 1) (hc' : c ^ m = 1) (hd' : d ^ m = 1) :
    a + (b + (c + d)) ≠ 0 := by
  intro h
  rcases opposite_of_four_unit_sum ha hb hc hd h with hab | hac | had
  · exact odd_pow_one_forbids_opposites hm ha' hb' hab
  · exact odd_pow_one_forbids_opposites hm ha' hc' hac
  · exact odd_pow_one_forbids_opposites hm ha' hd' had

/-- Size four is impossible when the modulus has exactly one factor of
two. This does not use a lower-order Fuglede theorem. -/
theorem no_spectral_card_four_of_two_mul_odd {m : ℕ} [NeZero (2 * m)]
    (hm : Odd m) (A L : Finset (ZMod (2 * m))) (h : IsSpectrum _ A L) (hc : A.card = 4) :
    False := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right 2 m) (ZMod 2)
  have hinj : Set.InjOn f (↑L : Set _) := by
    intro x hx y hy hxy
    by_contra hne
    have hz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hmul := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_right_factor_of_cast_eq_zero (x - y) hz)
    have hpow (a : ZMod (2 * m)) : character (2 * m) a (x - y) ^ m = 1 := by
      rw [character_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_left_comm,
        ← nsmul_eq_mul, hmul, mul_zero, AddChar.map_zero_eq_one]
    have hnorm (a : ZMod (2 * m)) : ‖character (2 * m) a (x - y)‖ = 1 := by
      rw [character_eq_stdAddChar, ZMod.stdAddChar_apply]
      exact Circle.norm_coe _
    have ho := h.2 x hx y hy hne
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hc
    rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton] at ho
    exact sum_four_odd_roots_ne_zero hm (hnorm a) (hnorm b) (hnorm c) (hnorm d)
      (hpow a) (hpow b) (hpow c) (hpow d) ho
  have hle := Finset.card_le_univ (L.image f)
  rw [Finset.card_image_of_injOn hinj, ZMod.card, h.1, hc] at hle
  omega

/-- A doubled preimage of cardinality eight would give a spectral set of
size four in the quotient. The order-two periodic obstruction therefore
requires periodicity of only one member of the pair. -/
theorem no_spectral_double_preimage_card_eight {m : ℕ} [NeZero (2 * m)] [NeZero ((2 * m) * 2)]
    (hm : Odd m) (C : Finset (ZMod (2 * m))) (L : Finset (ZMod ((2 * m) * 2)))
    (h : IsSpectrum _ (fiberPreimage (k := 2) C) L)
    (hc : (fiberPreimage (k := 2) C).card = 8) : False := by
  have hC4 : C.card = 4 := by
    rw [card_fiberPreimage] at hc
    omega
  have hC : C.Nonempty := Finset.card_pos.mp (by rw [hC4]; decide)
  exact no_spectral_card_four_of_two_mul_odd hm C (actualSlice L (0 : Fin 2))
    (isSpectrum_swap (isSpectrum_actual_periodic_slice C L hC h 0)) hC4

/-- A finite set stable under one nonzero translation has zero primitive
Fourier coefficient. Only forward stability needs to be assumed. -/
theorem full_cyclotomic_of_closed_nonzero_shift {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (t : ZMod n) (ht : t ≠ 0)
    (hclosed : ∀ a ∈ A, a + t ∈ A) : cyclotomic n ℤ ∣ maskPolynomial A := by
  classical
  let e := (Equiv.addRight t).toEmbedding
  have hsub : A.map e ⊆ A := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact hclosed a ha
  have he : A.map e = A := Finset.eq_of_subset_of_card_le hsub (by simp)
  have hmem (x : ZMod n) : x + t ∈ A ↔ x ∈ A := by
    constructor
    · intro hx
      rw [← he] at hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp hx
      have hax' : a + t = x + t := hax
      exact (add_right_cancel hax') ▸ ha
    · exact hclosed x
  have hper : ∀ x, indicator A (x + t) = indicator A x := by
    intro x
    simp only [indicator_apply, hmem]
  have hvan : 𝓕 (indicator A) (-1 : ZMod n) = 0 := by
    by_contra hne
    have hc : character n t (-1 : ZMod n) = 1 :=
      (periodic_iff_fourier_support (indicator A) t).mp hper (-1 : ZMod n) hne
    rw [character_eq_stdAddChar, mul_neg, mul_one, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at hc
    exact ht (neg_eq_zero.mp (ZMod.injective_stdAddChar hc))
  rw [dft_indicator, neg_neg] at hvan
  have hz := (spectral_sum_zero_iff_cyclotomic_order A (1 : ZMod n)).mp hvan
  rwa [ZMod.addOrderOf_one] at hz

/-- If each occupied low pair of a spectral set has a unique singleton
coordinate, the opposite missing low mode forces the set to be periodic.
In particular its primitive mask must vanish. Both shifts in the rectangle
are in the low-coordinate kernel. -/
theorem full_cyclotomic_of_all_unique_singleton
    {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hz : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (hmissing : (¬ cyclotomic P ℤ ∣ maskPolynomial B) ∨
      (¬ cyclotomic Q ℤ ∣ maskPolynomial B))
    (hUnique : ∀ a ∈ A, ∀ b ∈ A,
      (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2) :
    cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A := by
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
  have hneqP : s ≠ 0 := by
    intro he
    rw [he, addOrderOf_zero] at hsOrder
    exact hP.ne_one hsOrder.symm
  have hneqQ : t ≠ 0 := by
    intro he
    rw [he, addOrderOf_zero] at htOrder
    exact hQ.ne_one htOrder.symm
  have hrect (a : ZMod n) (ha : a ∈ A) :=
    indicator_rectangle_of_unique_singleton hP hQ hR A hz a w s t
      hwOrder hwP hwQ hwR (hUnique a ha) hs ht hsTriple htTriple
  rcases hmissing with hlow | hlow
  · refine full_cyclotomic_of_closed_nonzero_shift A t hneqQ (fun a ha => ?_)
    have hsforbid : a + s ∉ A := by
      intro hh
      apply hlow
      have hne : a + s ≠ a := by intro he; exact hneqP (add_left_cancel (he.trans (add_zero a).symm))
      simpa only [add_sub_cancel_left, hsOrder] using
        isSpectrum_difference_forces_cyclotomic B A h (a + s) hh a ha hne
    have hr := hrect a ha
    rw [add_right_comm a s t, add_comm (indicator A (a + s))] at hr
    exact member_shift_of_binary_rectangle_forbidden_opposite A a t s ha hsforbid hr
  · refine full_cyclotomic_of_closed_nonzero_shift A s hneqP (fun a ha => ?_)
    have htforbid : a + t ∉ A := by
      intro hh
      apply hlow
      have hne : a + t ≠ a := by intro he; exact hneqQ (add_left_cancel (he.trans (add_zero a).symm))
      simpa only [add_sub_cancel_left, htOrder] using
        isSpectrum_difference_forces_cyclotomic B A h (a + t) hh a ha hne
    exact member_shift_of_binary_rectangle_forbidden_opposite A a s t ha htforbid (hrect a ha)

/-- The tetrahedron case is excluded as soon as the opposite low
signature has a missing prime. No parity counting or quotient theorem
is necessary. -/
theorem no_tetrahedron_of_both_top_missing_of_neither_plane
    {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty)
    (hTopA : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    (¬ IsType2Tetrahedron (lowTriple P Q R '' (↑A : Set _))) ∧
      (¬ IsType2Tetrahedron (lowTriple P Q R '' (↑B : Set _))) := by
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have ⟨hMixA, hMixB⟩ := both_double_square_modes_of_neither_low_plane hP hQ hR
    A B h hA hB hTopA hTopB hNoA hNoB
  have ⟨hsigA, hsigB⟩ := both_top_missing_exactly_one_low_prime_each
    hP hQ hR hPQ hPR hQR A B h hA hTopA hTopB hNoA hNoB
  have avoid (C D : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
      (hCD : IsSpectrum _ D C)
      (hmix : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial C)
      (htop : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial C)
      (hsig : ((cyclotomic P ℤ ∣ maskPolynomial D) ∧ ¬cyclotomic Q ℤ ∣ maskPolynomial D ∨
        (cyclotomic Q ℤ ∣ maskPolynomial D) ∧ ¬cyclotomic P ℤ ∣ maskPolynomial D)) :
      ¬ IsType2Tetrahedron (lowTriple P Q R '' (↑C : Set _)) := by
    intro htet
    apply htop
    refine full_cyclotomic_of_all_unique_singleton hP hQ hR hPR hQR C D hCD hmix
      (hsig.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) ?_
    intro a ha b hb hp hq
    exact singleton_coordinate_unique_in_tetrahedron _ htet _ _
      ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩ hp hq
  exact ⟨avoid A B (isSpectrum_swap h) hMixA hTopA hsigB,
    avoid B A h hMixB hTopB hsigA⟩

/-- Both proper-coset-free low images are crosses, for every ordering of
the three distinct primes, including an even squared prime. -/
theorem both_top_missing_cross_of_neither_plane
    {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty)
    (hTopA : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    IsType1Cross (lowTriple P Q R '' (↑A : Set _)) ∧
      IsType1Cross (lowTriple P Q R '' (↑B : Set _)) := by
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have ⟨hnA, hnB⟩ := no_tetrahedron_of_both_top_missing_of_neither_plane hP hQ hR
    hPQ hPR hQR A B h hA hTopA hTopB hNoA hNoB
  refine ⟨?_, ?_⟩
  · exact ((lowTriple_geometry_of_missing_top hP hQ hR B A (isSpectrum_swap h)
      hTopB hA).resolve_left (fun hh => hh hNoA)).resolve_right hnA
  · exact ((lowTriple_geometry_of_missing_top hP hQ hR A B h
      hTopA hB).resolve_left (fun hh => hh hNoB)).resolve_right hnB

end FugledeP2Q2R
