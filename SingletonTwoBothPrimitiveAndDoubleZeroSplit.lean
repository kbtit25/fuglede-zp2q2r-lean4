module

public import SingletonTwoPeriodicSplit
public import SpectralCellRectangles

/-! Primitive and unsigned double-square vanishing split the actual set
into two disjoint periodic types, with no assumption on any other
Fourier mode or on the existence of a spectrum. -/

public section
open Polynomial
namespace FugledeP2Q2R

/-- Each actual high-digit cell is a set of parallel prime lines because
its binary indicator has zero mixed rectangle difference. Declare a
point to be in the P-part exactly when its entire P-line is filled.
The complementary Q-part is preserved under all Q-torsion translations. -/
theorem periodic_parts_of_primitive_and_double_square_zero {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hSquare : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B)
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
    rcases actual_cell_has_parallel_lines hP hQ hR B hSquare hTop b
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


/-- At singleton two, the split does not require that the orthogonal
mate have a nonzero order-two mode. In particular the two parities
may have different directions of parallel lines. -/
theorem singleton_two_periodic_split_of_top_and_double_square_zero {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2)))
    (hSquare : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * 2) ℤ ∣ maskPolynomial B) :
    ∃ Bp Bq : Finset (ZMod (P ^ 2 * Q ^ 2 * 2)),
      Disjoint Bp Bq ∧ Bp ∪ Bq = B ∧
      (∀ b ∈ Bp, ∀ s : ZMod (P ^ 2 * Q ^ 2 * 2), P • s = 0 → b + s ∈ Bp) ∧
      (∀ b ∈ Bq, ∀ s : ZMod (P ^ 2 * Q ^ 2 * 2), Q • s = 0 → b + s ∈ Bq) :=
  periodic_parts_of_primitive_and_double_square_zero hP hQ Nat.prime_two B hSquare hTop

end FugledeP2Q2R
#print axioms FugledeP2Q2R.periodic_parts_of_primitive_and_double_square_zero
#print axioms FugledeP2Q2R.singleton_two_periodic_split_of_top_and_double_square_zero
