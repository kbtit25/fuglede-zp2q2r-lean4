module

public import LoneTopCenter
import all LoneTopCenter
public import LoneTopActualLines

/-! Odd large lone-top packing. All bounds are on the original physical set,
not on the cardinality of its low-coordinate image. -/

public section

open scoped BigOperators
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- Counting the singleton coordinate of the central column gives its
full high-grid capacity, without any spectral restrictions. -/
theorem card_le_cross_center_column {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (c : ZMod P × ZMod Q × ZMod R) :
    (crossCenterColumn B c).card ≤ R * (P * Q) := by
  classical
  let : NeZero R := ⟨hR.ne_zero⟩
  let f (b : ZMod (P ^ 2 * Q ^ 2 * R)) := (lowTriple P Q R b).2.2
  have hf (z : ZMod R) :
      ((crossCenterColumn B c).filter (fun b => f b = z)).card ≤ P * Q := by
    have he : (crossCenterColumn B c).filter (fun b => f b = z) =
        B.filter (fun b => lowTriple P Q R b = (c.1, c.2.1, z)) := by
      ext b
      simp only [crossCenterColumn, Finset.mem_filter, f]
      constructor
      · rintro ⟨⟨hb, hbp, hbq⟩, hbr⟩
        exact ⟨hb, Prod.ext hbp (Prod.ext hbq hbr)⟩
      · rintro ⟨hb, hxyz⟩
        rw [hxyz]
        exact ⟨⟨hb, rfl, rfl⟩, rfl⟩
    rw [he]
    exact card_le_lowTriple_fiber hP hQ hR hPQ hPR hQR B _
  calc
    (crossCenterColumn B c).card =
      ∑ z : ZMod R, ((crossCenterColumn B c).filter (fun b => f b = z)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _z : ZMod R, P * Q := Finset.sum_le_sum fun z _ => hf z
    _ = R * (P * Q) := by simp [ZMod.card]

/-- Exact packing bound from the center and two noncentral arm caps.
Only the two pure square modes of the opposite member are needed. -/
theorem spectral_cross_card_le_add_two {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hmP : ¬cyclotomic (P ^ 2) ℤ ∣ maskPolynomial A)
    (hmQ : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial A)
    (hc : IsType1Cross (lowTriple P Q R '' (↑B : Set _))) :
    B.card ≤ (R + 2) * (P * Q) := by
  classical
  obtain ⟨c,hc⟩ := hc
  have hcross b (hb : b ∈ B) := hc (lowTriple P Q R b) ⟨b,hb,rfl⟩
  obtain ⟨hfirst,hsecond⟩ := spectral_cross_arm_caps hP hQ hR hPQ hPR hQR
    A B h hmP hmQ c hcross
  have hcenter := card_le_cross_center_column hP hQ hR hPQ hPR hQR B c
  have hcover : B ⊆ crossCenterColumn B c ∪ (crossFirstArm B c ∪ crossSecondArm B c) := by
    intro b hb
    by_cases hpl : (lowTriple P Q R b).1 = c.1
    · by_cases hql : (lowTriple P Q R b).2.1 = c.2.1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hpl,hql⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,hql⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hpl⟩))
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have har := Finset.card_union_le (crossFirstArm B c) (crossSecondArm B c)
  rw [Nat.add_mul, Nat.two_mul]
  omega

private theorem no_high_of_low_and_square_not_dvd {n p : ℕ}
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (hv : ¬p ^ 2 ∣ A.card)
    (hl : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (p ^ 2) ℤ ∣ maskPolynomial A := by
  intro hh
  apply hv
  have hd := card_dvd_of_prime_power_modes hp A {0, 1} (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hl
    · simpa using hh)
  simpa using hd

/-- With missing primitive order in A, no low plane for B, and cardinality
at least twice the balanced mass, one pure low squared-prime order of A
is missing. This excludes the manuscript's both-low-zero subcase for
large cardinality divisible by PQR. No top hypothesis on B is needed. -/
theorem missing_low_square_prime_of_large_missing_top_no_plane {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hR3 : 3 ≤ R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hvP : ¬P ^ 2 ∣ A.card) (hvQ : ¬Q ^ 2 ∣ A.card)
    (hcard : 2 * (P * Q * R) ≤ A.card)
    (hmTop : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    (¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A) := by
  classical
  have hB : B.Nonempty := Finset.card_pos.mp
    (h.1.symm ▸ (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)).trans_le hcard)
  have hcb : 2 * (P * Q * R) ≤ B.card := h.1.symm ▸ hcard
  rcases (lowTriple_geometry_of_missing_top hP hQ hR A B h hmTop hB).resolve_left
    (fun hn => hn hplane) with hcross | ht
  · by_contra! hall
    have hcap := spectral_cross_card_le_add_two hP hQ hR hPQ hPR hQR A B h
      (no_high_of_low_and_square_not_dvd hP A hvP hall.1)
      (no_high_of_low_and_square_not_dvd hQ A hvQ hall.2) hcross
    have ha : R + 2 < 2 * R := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos hP.pos hQ.pos)
    have he : 2 * R * (P * Q) = 2 * (P * Q * R) := by ring
    rw [he] at hlt
    exact hlt.not_ge (hcb.trans hcap)
  · have hcap := card_le_four_lowTriple_fibers_of_tetrahedron hP hQ hR hPQ hPR hQR B ht
    have ha : 4 < 2 * R := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos hP.pos hQ.pos)
    have he : 2 * R * (P * Q) = 2 * (P * Q * R) := by ring
    rw [he] at hlt
    exact (hlt.not_ge (hcb.trans hcap)).elim

/-- The same forced low nonzero mode in the actual nondivisor regime
where the cardinality is a strict multiple of PQR. -/
theorem missing_low_square_prime_of_large_multiple_missing_top_no_plane {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hR3 : 3 ≤ R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hvP : ¬P ^ 2 ∣ A.card) (hvQ : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card) (hdvd : P * Q * R ∣ A.card)
    (hmTop : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    (¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A) := by
  obtain ⟨k,hk⟩ := hdvd
  have hk' : 2 ≤ k := by
    by_contra! hn
    interval_cases k <;> simp [hk] at hlarge
  apply missing_low_square_prime_of_large_missing_top_no_plane hP hQ hR hR3 hPQ hPR hQR
    A B h hvP hvQ _ hmTop hplane
  rw [hk, mul_comm 2]
  exact Nat.mul_le_mul_left _ hk'

end FugledeP2Q2R

#print axioms FugledeP2Q2R.card_le_cross_center_column
#print axioms FugledeP2Q2R.spectral_cross_card_le_add_two
#print axioms FugledeP2Q2R.missing_low_square_prime_of_large_missing_top_no_plane
#print axioms FugledeP2Q2R.missing_low_square_prime_of_large_multiple_missing_top_no_plane

