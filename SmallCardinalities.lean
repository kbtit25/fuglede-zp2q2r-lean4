module

public import CofactorPrimeTiling
public import PrimeBaseCase

/-! Cardinality reduction when all three primes divide the spectral size.
No assumption of divisibility by the group order is used. -/

public section

namespace FugledeP2Q2R

private theorem size_bound_at_square {n p m : ℕ} [NeZero n] [NeZero p] [NeZero m]
    (hp : Nat.Prime p) (e : n = (p * p) * m) (A L : Finset (ZMod n))
    (hs : IsSpectrum n A L) (hval : ¬p ^ 2 ∣ A.card) :
    A.card ≤ m * p := by
  subst n
  let : NeZero (p * p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  exact spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hp A L hs hval

private theorem no_cube_in_square_times_coprime {p k : ℕ} (hp : Nat.Prime p)
    (hk : k ≠ 0) (hc : p.Coprime k) :
    ¬ p ^ 3 ∣ p ^ 2 * k := by
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hk),
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hk, Finsupp.add_apply,
    Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd
      (hp.coprime_iff_not_dvd.mp hc), add_zero]
  decide

theorem small_cardinality_reduction {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (A L : Finset (ZMod (p ^ 2 * q ^ 2 * r))) (hA : A.Nonempty)
    (hs : IsSpectrum (p ^ 2 * q ^ 2 * r) A L)
    (hpA : p ∣ A.card) (hqA : q ∣ A.card) (hrA : r ∣ A.card) :
    Tiles (p ^ 2 * q ^ 2 * r) A ∨ ∃ k : ℕ, 0 < k ∧ k < p ∧ A.card = p * q * r * k := by
  classical
  let n := p ^ 2 * q ^ 2 * r
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (q ^ 2 * r) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne_zero) hr.ne_zero⟩
  let : NeZero (p ^ 2 * r) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hr.ne_zero⟩
  let : NeZero n := ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)) hr.ne_zero⟩
  have hpos := Finset.card_pos.mpr hA
  have hmax : A.card ≤ n := (Finset.card_le_univ A).trans (ZMod.card n).le
  have cpq (i j : ℕ) := Nat.coprime_pow_primes i j hp hq hpq.ne
  have cpr (i : ℕ) : (p ^ i).Coprime r := by
    simpa only [pow_one] using Nat.coprime_pow_primes i 1 hp hr hpr
  have cqr (i : ℕ) : (q ^ i).Coprime r := by
    simpa only [pow_one] using Nat.coprime_pow_primes i 1 hq hr hqr
  have hpd (h : ¬ p ^ 2 ∣ A.card) : A.card ≤ p * q ^ 2 * r := by
    have he : n = p * p * (q ^ 2 * r) := by dsimp [n]; ring
    calc
      A.card ≤ (q ^ 2 * r) * p := size_bound_at_square hp he A L hs h
      _ = _ := by ring
  have hqd (h : ¬ q ^ 2 ∣ A.card) : A.card ≤ p ^ 2 * q * r := by
    have he : n = q * q * (p ^ 2 * r) := by dsimp [n]; ring
    calc
      A.card ≤ (p ^ 2 * r) * q := size_bound_at_square hq he A L hs h
      _ = _ := by ring
  have tm {s : ℕ} (hsprime : Nat.Prime s) (hn : L.card * s = n) (hcube : ¬s ^ 3 ∣ n) :
      Tiles n A := by
    obtain ⟨T, hT⟩ := common_complement_prime_coindex hsprime L hn hcube
    exact ⟨T, hT A hs⟩
  have hp3 : ¬ p ^ 3 ∣ n := by
    have pc : p.Coprime (q ^ 2 * r) := by
      have cp : p.Coprime (q ^ 2) := by simpa only [pow_one] using cpq 1 2
      have cr : p.Coprime r := by simpa only [pow_one] using cpr 1
      exact cp.mul_right cr
    simpa only [n, mul_assoc] using no_cube_in_square_times_coprime hp (NeZero.ne _) pc
  have hq3 : ¬ q ^ 3 ∣ n := by
    have qc : q.Coprime (p ^ 2 * r) := by
      have cp : q.Coprime (p ^ 2) := by simpa only [pow_one] using (cpq 2 1).symm
      have cr : q.Coprime r := by simpa only [pow_one] using cqr 1
      exact cp.mul_right cr
    have hn : n = q ^ 2 * (p ^ 2 * r) := by dsimp [n]; ring
    rw [hn]
    exact no_cube_in_square_times_coprime hq (NeZero.ne _) qc
  by_cases hp2 : p ^ 2 ∣ A.card
  · by_cases hq2 : q ^ 2 ∣ A.card
    · left
      have hd : n ∣ A.card :=
        ((cpr 2).mul_left (cqr 2)).mul_dvd_of_dvd_of_dvd
          ((cpq 2 2).mul_dvd_of_dvd_of_dvd hp2 hq2) hrA
      have hcard : A.card = n := le_antisymm hmax (Nat.le_of_dvd hpos hd)
      have huniv : A = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, ZMod.card, hcard]
      rw [huniv]
      exact tiles_univ n
    · left
      have hd : p ^ 2 * q * r ∣ A.card := by
        have c1 : (p ^ 2).Coprime q := by simpa only [pow_one] using cpq 2 1
        have c2 : q.Coprime r := by simpa only [pow_one] using cqr 1
        exact ((cpr 2).mul_left c2).mul_dvd_of_dvd_of_dvd
          (c1.mul_dvd_of_dvd_of_dvd hp2 hqA) hrA
      have hcard : A.card = p ^ 2 * q * r := le_antisymm (hqd hq2) (Nat.le_of_dvd hpos hd)
      apply tm hq _ hq3
      rw [hs.1, hcard]
      dsimp [n]
      ring
  · by_cases hq2 : q ^ 2 ∣ A.card
    · left
      have hd : p * q ^ 2 * r ∣ A.card := by
        have c1 : p.Coprime (q ^ 2) := by simpa only [pow_one] using cpq 1 2
        have c2 : p.Coprime r := by simpa only [pow_one] using cpr 1
        exact (c2.mul_left (cqr 2)).mul_dvd_of_dvd_of_dvd
          (c1.mul_dvd_of_dvd_of_dvd hpA hq2) hrA
      have hcard : A.card = p * q ^ 2 * r := le_antisymm (hpd hp2) (Nat.le_of_dvd hpos hd)
      apply tm hp _ hp3
      rw [hs.1, hcard]
      dsimp [n]
      ring
    · right
      have hd : p * q * r ∣ A.card := by
        have c1 : p.Coprime q := by simpa only [pow_one] using cpq 1 1
        have cp : p.Coprime r := by simpa only [pow_one] using cpr 1
        have cq : q.Coprime r := by simpa only [pow_one] using cqr 1
        exact (cp.mul_left cq).mul_dvd_of_dvd_of_dvd
          (c1.mul_dvd_of_dvd_of_dvd hpA hqA) hrA
      obtain ⟨k, hk⟩ := hd
      have hkpos : 0 < k := Nat.pos_of_ne_zero (by
        intro hz
        rw [hz, mul_zero] at hk
        exact hpos.ne' hk)
      refine ⟨k, hkpos, ?_, hk⟩
      have hle : k ≤ p := by
        apply Nat.le_of_mul_le_mul_right _ (mul_pos (mul_pos hp.pos hq.pos) hr.pos)
        rw [mul_comm k, ← hk]
        calc
          A.card ≤ p ^ 2 * q * r := hqd hq2
          _ = _ := by ring
      apply lt_of_le_of_ne hle
      intro he
      apply hp2
      rw [hk, he]
      exact ⟨q * r, by ring⟩

/-- A missing even squared coordinate: either the remaining quotient
is full and gives a kernel complement, or the cardinality has the odd
multiplier range used in the small-group argument. -/
theorem even_square_odd_cardinality_reduction {q r : ℕ}
    (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q ≠ r)
    (A L : Finset (ZMod (q ^ 2 * r * 2 ^ 2))) (hA : A.Nonempty)
    (hs : IsSpectrum (q ^ 2 * r * 2 ^ 2) A L) (hodd : ¬2 ∣ A.card)
    (hqA : q ∣ A.card) (hrA : r ∣ A.card) :
    Tiles (q ^ 2 * r * 2 ^ 2) A ∨
      ∃ k : ℕ, 0 < k ∧ k < q ∧ ¬2 ∣ k ∧ A.card = q * r * k := by
  classical
  let m := q ^ 2 * r
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hq.ne_zero) hr.ne_zero⟩
  let : NeZero (m * 2 ^ 2) := ⟨mul_ne_zero (NeZero.ne m) (by decide)⟩
  let f := ZMod.castHom (Nat.dvd_mul_right m (2 ^ 2)) (ZMod m)
  have hinj : Set.InjOn f (↑A : Set _) :=
    (spectralPair_cast_primePower_injective (by decide : Nat.Prime 2) A L hs hodd).1
  have hle : A.card ≤ m := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans (ZMod.card m).le
  by_cases heq : A.card = m
  · left
    have hl := hs.1.trans heq
    have ho : ¬2 ∣ L.card := fun h => hodd (hs.1 ▸ h)
    obtain ⟨T, hT⟩ := common_complement_saturated_primePower_projection
      (e := 2) (by decide : Nat.Prime 2) L hl ho
    exact ⟨T, hT A hs⟩
  · right
    have hc : q.Coprime r := by
      simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hq hr hqr
    obtain ⟨k, hk⟩ := hc.mul_dvd_of_dvd_of_dvd hqA hrA
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz, mul_zero] at hk
      exact (Finset.card_pos.mpr hA).ne' hk)
    have hkq : k < q := by
      apply lt_of_le_of_ne
      · apply Nat.le_of_mul_le_mul_right _ (mul_pos hq.pos hr.pos)
        rw [mul_comm k, ← hk]
        calc
          A.card ≤ m := hle
          _ = _ := by dsimp [m]; ring
      · intro h
        apply heq
        rw [hk, h]
        dsimp [m]
        ring
    refine ⟨k, hkpos, hkq, ?_, hk⟩
    intro h
    apply hodd
    rw [hk]
    exact dvd_mul_of_dvd_right h _

end FugledeP2Q2R
