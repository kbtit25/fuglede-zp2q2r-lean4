module

public import EvenCrossedMixed
public import ComplementCriterion
public import SpectrumDigits

/-! The crossed signature closes by an explicit CRT digit complement.
The packing argument only uses the three nonzero orders of the partner;
it does not assume a normal form for the point set. -/

public section

open Polynomial

namespace FugledeP2Q2R

/-- With balanced cardinality, the nonzero orders Q, P² and P²Q of a
spectrum give one common translation complement for all its tiles.
In CRT coordinates the complement uses low P digits, high Q digits,
and singleton digit zero. -/
theorem common_complement_of_crossed_nonzero_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hR : ((P ^ 2) * (Q ^ 2)).Coprime R)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hsize : B.card = R * P * Q)
    (hQ0 : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hP2 : ¬ cyclotomic (P ^ 2) ℤ ∣ maskPolynomial B)
    (hmix : ¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B) :
    ∃ T : Finset (ZMod (P ^ 2 * Q ^ 2 * R)),
      ∀ A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)), IsSpectrum _ A B →
        ∀ x : ZMod (P ^ 2 * Q ^ 2 * R), ∃! s : ZMod (P ^ 2 * Q ^ 2 * R) ×
          ZMod (P ^ 2 * Q ^ 2 * R), s.1 ∈ A ∧ s.2 ∈ T ∧ s.1 + s.2 = x := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  have hcR : ((P * P) * (Q * Q)).Coprime R := by simpa only [pow_two] using hR
  have hcPQ : (P * P).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  let e := (ZMod.ringEquivCongr (show P ^ 2 * Q ^ 2 * R = (P * P) * (Q * Q) * R by
    simp only [pow_two])).trans ((ZMod.chineseRemainder hcR).trans
      ((ZMod.chineseRemainder hcPQ).prodCongr (RingEquiv.refl (ZMod R))))
  let S := (squareDigitSet P false true ×ˢ squareDigitSet Q true false) ×ˢ
    ({0} : Finset (ZMod R))
  let T := S.map e.symm.toEmbedding
  refine ⟨T, ?_⟩
  intro A h
  apply unique_add_of_difference_exclusion A T
  · rw [← h.1, hsize, Finset.card_map, Finset.card_product, Finset.card_product,
      Finset.card_singleton, squareDigitSet_card, squareDigitSet_card, ZMod.card]
    simp only [Bool.toNat_false, Bool.toNat_true, zero_add, add_zero, pow_one, mul_one]
    ring
  · intro a ha a' ha' t ht t' ht' heq
    by_contra hne
    have hz := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) a ha a' ha' hne
    rw [heq] at hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨huPQ, huR⟩ := Finset.mem_product.mp hu
    obtain ⟨hvPQ, hvR⟩ := Finset.mem_product.mp hv
    obtain ⟨huP, huQ⟩ := Finset.mem_product.mp huPQ
    obtain ⟨hvP, hvQ⟩ := Finset.mem_product.mp hvPQ
    have hzero : u.2 - v.2 = 0 := by
      rw [Finset.mem_singleton.mp huR, Finset.mem_singleton.mp hvR, sub_self]
    have horder : addOrderOf (e.symm u - e.symm v) =
        Nat.lcm (addOrderOf (u.1.1 - v.1.1)) (addOrderOf (u.1.2 - v.1.2)) := by
      rw [← map_sub]
      change addOrderOf (e.symm.toAddEquiv (u - v)) = _
      rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf, Prod.addOrderOf]
      change Nat.lcm (Nat.lcm (addOrderOf (u.1.1 - v.1.1)) (addOrderOf (u.1.2 - v.1.2)))
        (addOrderOf (u.2 - v.2)) = _
      rw [hzero, addOrderOf_zero, Nat.lcm_one_right]
    have hup : addOrderOf (u.1.1 - v.1.1) = 1 ∨ addOrderOf (u.1.1 - v.1.1) = P ^ 2 := by
      rcases squareDigitSet_diff hP false true _ _ huP hvP with h1 | ⟨hf, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · cases hf
      · exact Or.inr h2
    have huq : addOrderOf (u.1.2 - v.1.2) = 1 ∨ addOrderOf (u.1.2 - v.1.2) = Q := by
      rcases squareDigitSet_diff hQ true false _ _ huQ hvQ with h1 | ⟨_, h2⟩ | ⟨hf, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · cases hf
    change cyclotomic (addOrderOf (e.symm u - e.symm v)) ℤ ∣ maskPolynomial B at hz
    change a - a' = e.symm u - e.symm v at heq
    rcases hup with hp | hp <;> rcases huq with hq | hq <;> rw [hp, hq] at horder
    · rw [Nat.lcm_one_right, ← heq] at horder
      exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp horder))
    · rw [Nat.lcm_one_left] at horder
      (rw [horder] at hz; exact hQ0 hz)
    · rw [Nat.lcm_one_right] at horder
      (rw [horder] at hz; exact hP2 hz)
    · have hcp : (P ^ 2).Coprime Q := ((Nat.coprime_primes hP hQ).mpr hPQ).pow_left 2
      rw [hcp.lcm_eq_mul] at horder
      (rw [horder] at hz; exact hmix hz)

private theorem high_mode_nonzero_of_low_zero {n P Q : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hPodd : 2 < P)
    (B : Finset (ZMod n)) (hsize : B.card = 2 * P * Q)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial B) :
    ¬ cyclotomic (P ^ 2) ℤ ∣ maskPolynomial B := by
  intro hP2
  have hd := card_dvd_of_prime_power_modes hP B {0, 1} (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hP0
    · simpa using hP2)
  have hdd : P * P ∣ P * (2 * Q) := by
    simpa [pow_two, hsize, mul_assoc, mul_left_comm, mul_comm] using hd
  have hd' := Nat.dvd_of_mul_dvd_mul_left hP.pos hdd
  rcases hP.dvd_mul.mp hd' with h2 | hq
  · exact (not_le_of_gt hPodd) (Nat.le_of_dvd (by decide) h2)
  · exact hPQ (((Nat.dvd_prime hQ).mp hq).resolve_left hP.ne_one)

private theorem odd_square_product_coprime_two {P Q : ℕ} (hP : Nat.Prime P)
    (hQ : Nat.Prime Q) (hPodd : 2 < P) (hQodd : 2 < Q) :
    (P ^ 2 * Q ^ 2).Coprime 2 := by
  exact (((Nat.coprime_primes hP Nat.prime_two).mpr (by omega)).pow_left 2).mul_left
    (((Nat.coprime_primes hQ Nat.prime_two).mpr (by omega)).pow_left 2)

private theorem crossed_tile_of_modes {P Q n : ℕ} [NeZero n]
    (he : n = P ^ 2 * Q ^ 2 * 2)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B) (hsize : B.card = 2 * P * Q)
    (hQ0 : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial B)
    (hmix : ¬ cyclotomic (P ^ 2 * Q) ℤ ∣ maskPolynomial B) :
    Tiles n A := by
  subst n
  obtain ⟨T, hT⟩ := common_complement_of_crossed_nonzero_modes hP hQ hPQ
    (odd_square_product_coprime_two hP hQ hPodd hQodd) B hsize hQ0
    (high_mode_nonzero_of_low_zero hP hQ hPQ hPodd B hsize hP0) hmix
  exact ⟨T, hT A h⟩

private theorem crossed_partner_low_zero {P Q n : ℕ} [NeZero n]
    (he : n = P ^ 2 * Q ^ 2 * 2)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B) (hsize : A.card = 2 * P * Q)
    (hTopB : cyclotomic n ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A)
    (hpb : ∃ b ∈ B, b + (↑(n / 2 : ℕ) : ZMod n) ∈ B)
    (hub : ∃ b ∈ B, b + (↑(n / 2 : ℕ) : ZMod n) ∉ B) :
    cyclotomic Q ℤ ∣ maskPolynomial A := by
  subst n
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at hpb hub
  exact (balanced_crossed_slice_cardinality hP hQ hPodd hQodd A B h hsize
    hTopB hPA hpb hub 0 0).1

/-- Actual bilateral tiling in the balanced R=2 crossed signature when
both sides have paired and unpaired points under the parity flip.
Pure order-two zeros are not assumed. -/
theorem tiles_balanced_even_crossed_mixed {P Q : ℕ} [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hPodd : 2 < P) (hQodd : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * P * Q)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hpairedA : ∃ a ∈ A, a + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∈ A)
    (hunpairedA : ∃ a ∈ A, a + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∉ A)
    (hpairedB : ∃ b ∈ B, b + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∈ B)
    (hunpairedB : ∃ b ∈ B, b + (↑(P ^ 2 * Q ^ 2 : ℕ) : ZMod (P ^ 2 * Q ^ 2 * 2)) ∉ B) :
    Tiles (P ^ 2 * Q ^ 2 * 2) A ∧ Tiles (P ^ 2 * Q ^ 2 * 2) B := by
  have hcomm : P ^ 2 * Q ^ 2 * 2 = Q ^ 2 * P ^ 2 * 2 := by ring
  have hsize' : B.card = 2 * P * Q := h.1.trans hsize
  have hsize'' : B.card = 2 * Q * P := by rw [hsize']; ac_rfl
  have hsize''' : A.card = 2 * Q * P := by rw [hsize]; ac_rfl
  have ⟨hmB, hmA⟩ := balanced_crossed_mixed_modes_nonzero hP hQ hPodd hQodd
    A B h hsize hTopA hTopB hPA hQB hpairedA hunpairedA hpairedB hunpairedB
  have hQz : cyclotomic Q ℤ ∣ maskPolynomial A := crossed_partner_low_zero
    rfl hP hQ hPodd hQodd A B h hsize hTopB hPA
    (by simpa only [Nat.mul_div_cancel _ (by decide : 0 < 2)] using hpairedB)
    (by simpa only [Nat.mul_div_cancel _ (by decide : 0 < 2)] using hunpairedB)
  have hPz : cyclotomic P ℤ ∣ maskPolynomial B := crossed_partner_low_zero
    hcomm hQ hP hQodd hPodd B A (isSpectrum_swap h) hsize'' hTopA hQB
    (by simpa only [Nat.mul_div_cancel _ (by decide : 0 < 2)] using hpairedA)
    (by simpa only [Nat.mul_div_cancel _ (by decide : 0 < 2)] using hunpairedA)
  exact ⟨crossed_tile_of_modes rfl hP hQ hPQ hPodd hQodd A B h hsize' hQB hPz hmB,
    crossed_tile_of_modes hcomm hQ hP hPQ.symm hQodd hPodd B A (isSpectrum_swap h)
      hsize''' hPA hQz hmA⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.common_complement_of_crossed_nonzero_modes
#print axioms FugledeP2Q2R.tiles_balanced_even_crossed_mixed
