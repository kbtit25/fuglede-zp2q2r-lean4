module
public import SingletonTwoBothPrimitiveAndDoubleZeroSplit
public import LoneTopActualLines

public section
open Polynomial
namespace FugledeP2Q2R

theorem periodic_parts_of_primitive_zero_and_missing_odd_singleton {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hRodd : 3 ≤ R) (hRnonzero : ¬ cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B) :
    ∃ Bp Bq : Finset (ZMod (P ^ 2 * Q ^ 2 * R)),
      Disjoint Bp Bq ∧ Bp ∪ Bq = B ∧
      (∀ b ∈ Bp, ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), P • s = 0 → b + s ∈ Bp) ∧
      (∀ b ∈ Bq, ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), Q • s = 0 → b + s ∈ Bq) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let N := P ^ 2 * Q ^ 2 * R
  let hdP : P ∣ N := dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
    (Nat.dvd_mul_right _ _)
  let hdQ : Q ∣ N := dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
    (Nat.dvd_mul_right _ _)
  let u := singletonTwoAxis hdP
  let v := singletonTwoAxis hdQ
  let Bp := singletonTwoFullLinePart P B
  let Bq := B \ Bp
  have hm (b : ZMod N) : b ∈ Bp ↔ b ∈ B ∧ ∀ s : ZMod N, P • s = 0 → b + s ∈ B :=
    mem_singletonTwoFullLinePart B b
  have hq (b : ZMod N) : b ∈ Bq ↔ b ∈ B ∧ b ∉ Bp := Finset.mem_sdiff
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
    rcases top_zero_missing_odd_prime_cell_parallel_lines hP hQ hR
      (Or.inl ⟨rfl,rfl,rfl⟩) hRodd A B h hTop hRnonzero b
      u v (singletonTwoAxis_nsmul hdP) (singletonTwoAxis_nsmul hdQ) with
      ⟨X₀, h0⟩ | ⟨Y₀, h0⟩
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



end FugledeP2Q2R

#print axioms FugledeP2Q2R.periodic_parts_of_primitive_zero_and_missing_odd_singleton
