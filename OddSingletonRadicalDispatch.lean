module

public import SmallCardinalities
public import LargeNondivisorDispatch
public import LowPlaneClosure

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- Organize the remaining radical-divisible sizes with odd singleton
prime. All square-saturated sizes and proper prime cosets are dispatched.
At a larger size the only remaining signature is a lone top zero and
a missing pure low on its partner. -/
theorem odd_singleton_radical_size_dispatch {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hR3 : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (hs : IsSpectrum _ A B)
    (hp : P ∣ A.card) (hq : Q ∣ A.card) (hr : R ∣ A.card)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles (P^2*Q^2*R) A ∨ A.card = P*Q*R ∨
    (∃ k : ℕ, 2 ≤ k ∧ k < P ∧ A.card = P*Q*R*k ∧
      (¬P^2 ∣ A.card) ∧ (¬Q^2 ∣ A.card) ∧
      NoCoordPlane (lowTriple P Q R '' (↑A : Set _)) ∧
      NoCoordPlane (lowTriple P Q R '' (↑B : Set _)) ∧
      (((¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
        (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) ∧
        ((¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A))) ∨
      ((¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) ∧
        (cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) ∧
        ((¬cyclotomic P ℤ ∣ maskPolynomial B) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial B))))) := by
  classical
  by_cases hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _))
  · by_cases hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))
    · rcases small_cardinality_reduction hP hQ hR hPQ hPR hQR A B hA hs hp hq hr with htiles | ⟨k,hk,hkP,hcard⟩
      · exact Or.inl htiles
      · right
        by_cases hk1 : k = 1
        · exact Or.inl (by simpa [hk1] using hcard)
        · right
          have hcopPQ : P.Coprime Q := by
            simpa using Nat.coprime_pow_primes 1 1 hP hQ hPQ.ne
          have hcopPR : P.Coprime R := by
            simpa using Nat.coprime_pow_primes 1 1 hP hR hPR
          have hcopQR : Q.Coprime R := by
            simpa using Nat.coprime_pow_primes 1 1 hQ hR hQR
          have hpv : ¬P^2 ∣ A.card := by
            rw [hcard,pow_two,show P*Q*R*k = P*(Q*R*k) by ring]
            intro hd
            have hd' := (Nat.mul_dvd_mul_iff_left hP.pos).mp hd
            have he : P ∣ k :=
              (hP.dvd_mul.mp hd').resolve_left (hP.coprime_iff_not_dvd.mp (hcopPQ.mul_right hcopPR))
            exact (not_le_of_gt hkP) (Nat.le_of_dvd hk he)
          have hqv : ¬Q^2 ∣ A.card := by
            rw [hcard,pow_two,show P*Q*R*k = Q*(P*R*k) by ring]
            intro hd
            have hd' := (Nat.mul_dvd_mul_iff_left hQ.pos).mp hd
            have he : Q ∣ k :=
              (hQ.dvd_mul.mp hd').resolve_left (hQ.coprime_iff_not_dvd.mp (hcopPQ.symm.mul_right hcopQR))
            exact (not_le_of_gt (hkP.trans hPQ)) (Nat.le_of_dvd hk he)
          have hk2 : 2 ≤ k := by omega
          have hlarge : P*Q*R < A.card := by
            rw [hcard]
            simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < k by omega)
              (Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
          exact ⟨k,hk2,hkP,hcard,hpv,hqv,hNoA,hNoB,
            lone_top_signature_of_large_multiple_without_squared_factors hP hQ hR hR3 hPQ.ne hPR hQR
              A B hs hpv hqv hlarge ⟨k,hcard⟩ hNoA hNoB hPlower hQlower⟩
    · exact Or.inl (tiles_both_of_one_low_plane hP hQ hR A B hA hs hNoB hPlower hQlower hRlower).1
  · have hB : B.Nonempty := Finset.card_pos.mp (hs.1.symm ▸ Finset.card_pos.mpr hA)
    exact Or.inl (tiles_both_of_one_low_plane hP hQ hR B A hB (isSpectrum_swap hs)
      hNoA hPlower hQlower hRlower).2

end FugledeP2Q2R

#print axioms FugledeP2Q2R.odd_singleton_radical_size_dispatch
