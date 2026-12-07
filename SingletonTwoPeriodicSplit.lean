module

public import SingletonTwoLocalLines

/-! Global actual P/Q-periodic partition at a singleton two coordinate. -/

@[expose] public section

open Polynomial

namespace FugledeP2Q2R

/-- The subgroup of additive order dividing p, indexed by its canonical high digit. -/
def singletonTwoAxis {n p : ℕ} [NeZero n] (hd : p ∣ n) : ZMod p ↪ ZMod n := by
  refine ⟨fun i => (i.val : ZMod n) * ((n / p : ℕ) : ZMod n), ?_⟩
  obtain ⟨k,rfl⟩ := hd
  have hp : p ≠ 0 := left_ne_zero_of_mul (NeZero.ne (p * k))
  have hk : k ≠ 0 := right_ne_zero_of_mul (NeZero.ne (p * k))
  let : NeZero p := ⟨hp⟩
  let : NeZero k := ⟨hk⟩
  intro x y he
  apply scaledPoint_injective (m := p) (k := k)
  change (x.val : ZMod (p * k)) * (k : ZMod (p * k)) =
    (y.val : ZMod (p * k)) * (k : ZMod (p * k))
  simpa only [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)] using he

theorem singletonTwoAxis_zero {n p : ℕ} [NeZero n] (hd : p ∣ n) :
    singletonTwoAxis hd 0 = 0 := by
  change ((ZMod.val (0 : ZMod p) : ℕ) : ZMod n) * ((n / p : ℕ) : ZMod n) = 0
  simp

theorem singletonTwoAxis_nsmul {n p : ℕ} [NeZero n] (hd : p ∣ n) (i : ZMod p) :
    p • singletonTwoAxis hd i = 0 := by
  change p • ((i.val : ZMod n) * ((n / p : ℕ) : ZMod n)) = 0
  rw [nsmul_eq_mul, mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_self, mul_zero]

theorem singletonTwoAxis_two_order {n : ℕ} [NeZero n] (hd : 2 ∣ n) :
    addOrderOf (singletonTwoAxis hd (1 : ZMod 2)) = 2 := by
  have hne : singletonTwoAxis hd 1 ≠ 0 := by
    intro he
    exact one_ne_zero ((singletonTwoAxis hd).injective (he.trans (singletonTwoAxis_zero hd).symm))
  rcases (Nat.dvd_prime Nat.prime_two).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (singletonTwoAxis_nsmul hd 1)) with ho | ho
  · exact (hne (AddMonoid.addOrderOf_eq_one_iff.mp ho)).elim
  · exact ho

/-- Every actual shift killed by p occurs exactly once on the canonical axis. -/
theorem singletonTwoAxis_range_iff {n p : ℕ} [NeZero n] (hd : p ∣ n) (s : ZMod n) :
    s ∈ Set.range (singletonTwoAxis hd) ↔ p • s = 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact singletonTwoAxis_nsmul hd i
  · intro hs
    obtain ⟨k,rfl⟩ := hd
    have hp : 0 < p := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (p * k)))
    let : NeZero p := ⟨hp.ne'⟩
    have hm : p * k ∣ p * s.val := by
      have he : (((p * s.val : ℕ) : ZMod (p * k))) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        exact (nsmul_eq_mul p s) ▸ hs
      exact (ZMod.natCast_eq_zero_iff _ _).mp he
    obtain ⟨i,hi⟩ := (Nat.mul_dvd_mul_iff_left hp).mp hm
    have hi' : i < p := by
      apply Nat.lt_of_mul_lt_mul_left (a := k)
      rw [← hi, mul_comm k p]
      exact s.val_lt
    refine ⟨(i : ZMod p), ?_⟩
    change ((((i : ZMod p).val : ℕ) : ZMod (p * k)) * (((p * k) / p : ℕ) : ZMod (p * k)) : ZMod (p * k)) = s
    rw [ZMod.val_natCast_of_lt hi', Nat.mul_div_cancel_left _ hp, ← Nat.cast_mul, mul_comm i k,
      ← hi, ZMod.natCast_zmod_val]

/-- The points whose entire order-p orbit belongs to the finite subset. -/
noncomputable def singletonTwoFullLinePart {n : ℕ} (p : ℕ) (B : Finset (ZMod n)) :
    Finset (ZMod n) := by
  classical
  exact B.filter (fun b => ∀ s : ZMod n, p • s = 0 → b + s ∈ B)

theorem mem_singletonTwoFullLinePart {n p : ℕ} (B : Finset (ZMod n)) (b : ZMod n) :
    b ∈ singletonTwoFullLinePart p B ↔ b ∈ B ∧ ∀ s : ZMod n, p • s = 0 → b + s ∈ B := by
  classical
  exact Finset.mem_filter

/-- If B vanishes at the top and A does not vanish at two, B decomposes
into actual unions of entire order-P and order-Q lines. The two pieces are
disjoint; no projective or multiset replacement of the original pair is used. -/
theorem singleton_two_top_zero_periodic_split {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A) :
    ∃ Bp Bq : Finset (ZMod (P ^ 2 * Q ^ 2 * 2)),
      Disjoint Bp Bq ∧ Bp ∪ Bq = B ∧
      (∀ b ∈ Bp, ∀ s : ZMod (P ^ 2 * Q ^ 2 * 2), P • s = 0 → b + s ∈ Bp) ∧
      (∀ b ∈ Bq, ∀ s : ZMod (P ^ 2 * Q ^ 2 * 2), Q • s = 0 → b + s ∈ Bq) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let N := P ^ 2 * Q ^ 2 * 2
  let hdP : P ∣ N := dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
    (Nat.dvd_mul_right _ _)
  let hdQ : Q ∣ N := dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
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
    rcases singleton_two_top_zero_cell_has_parallel_lines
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
theorem singleton_two_odd_top_zero_periodic_split {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hP3 : 2 < P) (hQ3 : 2 < Q)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hOdd : Odd A.card)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B) :
    ∃ Bp Bq : Finset (ZMod (P ^ 2 * Q ^ 2 * 2)),
      Disjoint Bp Bq ∧ Bp ∪ Bq = B ∧
      (∀ b ∈ Bp, ∀ s : ZMod (P ^ 2 * Q ^ 2 * 2), P • s = 0 → b + s ∈ Bp) ∧
      (∀ b ∈ Bq, ∀ s : ZMod (P ^ 2 * Q ^ 2 * 2), Q • s = 0 → b + s ∈ Bq) :=
  singleton_two_top_zero_periodic_split hP hQ hP3 hQ3 A B h hTop (fun hz =>
    (Nat.not_even_iff_odd.mpr hOdd)
      (even_iff_two_dvd.mpr (prime_dvd_card_of_pure_cyclotomic_mode (j := 0)
        Nat.prime_two A (by simpa using hz))))

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singletonTwoAxis_range_iff
#print axioms FugledeP2Q2R.singleton_two_top_zero_periodic_split
#print axioms FugledeP2Q2R.singleton_two_odd_top_zero_periodic_split
