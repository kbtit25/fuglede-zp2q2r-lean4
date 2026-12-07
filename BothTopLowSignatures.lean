module

public import UniqueFiberForcesLowMode

/-! The exact low-prime signatures forced in the proper-coset-free branch
where neither member vanishes at the full order. -/

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

theorem both_top_missing_exactly_one_low_prime_each {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty)
    (hTopA : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    ((cyclotomic P ℤ ∣ maskPolynomial A) ∧ ¬cyclotomic Q ℤ ∣ maskPolynomial A ∨
      (cyclotomic Q ℤ ∣ maskPolynomial A) ∧ ¬cyclotomic P ℤ ∣ maskPolynomial A) ∧
    ((cyclotomic P ℤ ∣ maskPolynomial B) ∧ ¬cyclotomic Q ℤ ∣ maskPolynomial B ∨
      (cyclotomic Q ℤ ∣ maskPolynomial B) ∧ ¬cyclotomic P ℤ ∣ maskPolynomial B) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    rw [h.1]
    exact Finset.card_pos.mpr hA
  have hgeomA := (lowTriple_geometry_of_missing_top hP hQ hR B A
    (isSpectrum_swap h) hTopB hA).resolve_left (fun hn => hn hNoA)
  have hgeomB := (lowTriple_geometry_of_missing_top hP hQ hR A B
    h hTopA hB).resolve_left (fun hn => hn hNoB)
  have ⟨hmixA,hmixB⟩ := both_double_square_modes_of_neither_low_plane hP hQ hR
    A B h hA hB hTopA hTopB hNoA hNoB
  obtain ⟨a,ha,huA⟩ := exists_unique_singleton_fiber_of_top_geometry A hA hNoA hgeomA
  obtain ⟨b,hb,huB⟩ := exists_unique_singleton_fiber_of_top_geometry B hB hNoB hgeomB
  have hlowB := one_low_prime_mode_of_unique_singleton_fiber hP hQ hR hPR hQR
    A B (isSpectrum_swap h) hmixA a ha huA
  have hlowA := one_low_prime_mode_of_unique_singleton_fiber hP hQ hR hPR hQR
    B A h hmixB b hb huB
  have hexcl (C : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hc : C.Nonempty)
      (hgeom : IsType1Cross (lowTriple P Q R '' (↑C : Set _)) ∨
        IsType2Tetrahedron (lowTriple P Q R '' (↑C : Set _))) :
      ¬((cyclotomic P ℤ ∣ maskPolynomial C) ∧ (cyclotomic Q ℤ ∣ maskPolynomial C)) := by
    rcases hgeom with hx | hx
    · exact low_square_modes_not_both_of_cross hP hQ hPQ C hc hx
    · rintro ⟨hl,hr⟩
      have ht := tetrahedron_low_prime_zero_implies_eq_two hP hQ C hc hx
      exact hPQ ((ht.1 hl).trans (ht.2 hr).symm)
  have exA := hexcl A hA hgeomA
  have exB := hexcl B hB hgeomB
  exact ⟨hlowA.elim (fun hp => Or.inl ⟨hp, fun hq => exA ⟨hp,hq⟩⟩)
    (fun hq => Or.inr ⟨hq, fun hp => exA ⟨hp,hq⟩⟩),
    hlowB.elim (fun hp => Or.inl ⟨hp, fun hq => exB ⟨hp,hq⟩⟩)
    (fun hq => Or.inr ⟨hq, fun hp => exB ⟨hp,hq⟩⟩)⟩

/-- With two odd squared primes, neither proper-free member of this branch
can be a tetrahedron; the remaining structural argument is the cross case. -/
theorem both_top_missing_cross_of_odd_squared_primes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP₂ : P ≠ 2) (hQ₂ : Q ≠ 2)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty)
    (hTopA : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    IsType1Cross (lowTriple P Q R '' (↑A : Set _)) ∧
      IsType1Cross (lowTriple P Q R '' (↑B : Set _)) := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    rw [h.1]
    exact Finset.card_pos.mpr hA
  have ⟨hsigA,hsigB⟩ := both_top_missing_exactly_one_low_prime_each hP hQ hR
    hPQ hPR hQR A B h hA hTopA hTopB hNoA hNoB
  have eliminate (C : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hC : C.Nonempty)
      (hsig : (cyclotomic P ℤ ∣ maskPolynomial C) ∨ (cyclotomic Q ℤ ∣ maskPolynomial C))
      (hgeom : IsType1Cross (lowTriple P Q R '' (↑C : Set _)) ∨
        IsType2Tetrahedron (lowTriple P Q R '' (↑C : Set _))) :
      IsType1Cross (lowTriple P Q R '' (↑C : Set _)) := by
    rcases hgeom with hh | hh
    · exact hh
    · have ⟨heP,heQ⟩ := tetrahedron_low_prime_zero_implies_eq_two hP hQ C hC hh
      exact (hsig.elim (fun hz => hP₂ (heP hz)) (fun hz => hQ₂ (heQ hz))).elim
  exact ⟨eliminate A hA (hsigA.imp And.left And.left)
    ((lowTriple_geometry_of_missing_top hP hQ hR B A (isSpectrum_swap h) hTopB hA).resolve_left
      (fun hn => hn hNoA)),
    eliminate B hB (hsigB.imp And.left And.left)
      ((lowTriple_geometry_of_missing_top hP hQ hR A B h hTopA hB).resolve_left
        (fun hn => hn hNoB))⟩

end FugledeP2Q2R
