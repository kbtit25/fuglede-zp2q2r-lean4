module

public import OddSquaredFoldedPair
public import OddLargeNondivisorClosure
public import LiangBridge

public section

namespace FugledeP2Q2R

theorem tiles_both_of_missing_odd_square_of_eq {n p H : ℕ} [NeZero n]
    (hp : Nat.Prime p) (hod : 3 ≤ p) (hcop : (p*p).Coprime H)
    (hn : n = (p*p)*H)
    (A B : Finset (ZMod n)) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hmiss : ¬p ∣ A.card)
    (lower : ∀ C : Finset (ZMod H), C.Nonempty → Spectral H C → Tiles H C) :
    Tiles n A ∧ Tiles n B := by
  subst n
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero H := ⟨fun hz => (NeZero.ne ((p*p)*H)) (by simp [hz])⟩
  let : NeZero (p*H) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne H)⟩
  exact tiles_both_of_odd_primeSquare_projection hp hod hcop A B hA h hmiss lower

/-- With all primes odd and the first two named in increasing order,
only the balanced radical cardinality remains after applying the three
actual missing-prime projections, the verified larger-size exclusions,
and the stated lower spectral-to-tiling implications. -/
theorem odd_spectral_tiles_or_balanced {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hR3 : 3 ≤ R) (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hQRlow : ∀ C : Finset (ZMod (Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPRlow : ∀ C : Finset (ZMod (P^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPlow : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlow : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlow : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles (P^2*Q^2*R) A ∨ A.card = P*Q*R := by
  by_cases hmP : P ∣ A.card
  · by_cases hmQ : Q ∣ A.card
    · by_cases hmR : R ∣ A.card
      · exact odd_radical_divisible_tiles_or_balanced hP hQ hR hP3 hR3 hPQ hPR hQR
          A B hA h hmP hmQ hmR hPlow hQlow hRlow
      · exact Or.inl (tiles_of_missing_odd_R hP hQ hR hPR hQR hR3 A B hA h hmR hRlow)
    · have hc : (Q*Q).Coprime (P^2*R) := by
        rw [← pow_two]
        exact (Nat.coprime_pow_primes 2 2 hQ hP hPQ.ne.symm).mul_right
          (by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hQ hR hQR)
      exact Or.inl ((tiles_both_of_missing_odd_square_of_eq hQ (hP3.trans hPQ.le) hc
        (by ring) A B hA h hmQ hPRlow).1)
  · have hc : (P*P).Coprime (Q^2*R) := by
      rw [← pow_two]
      exact (Nat.coprime_pow_primes 2 2 hP hQ hPQ.ne).mul_right
        (by simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hP hR hPR)
    exact Or.inl ((tiles_both_of_missing_odd_square_of_eq hP hP3 hc
      (by ring) A B hA h hmP hQRlow).1)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_of_missing_odd_square_of_eq
#print axioms FugledeP2Q2R.odd_spectral_tiles_or_balanced
