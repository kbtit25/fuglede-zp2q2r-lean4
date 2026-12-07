module

public import BothFullLowZero
public import LoneTopPeriodicClosure

public section

open Polynomial

namespace FugledeP2Q2R

theorem torsion_closure_of_cofactor_step {n d : ℕ} [NeZero n]
    (hn : d ∣ n) (hd : 0 < d) (A : Finset (ZMod n))
    (hper : ∀ x ∈ A, x + ((n / d : ℕ) : ZMod n) ∈ A) :
    ∀ x ∈ A, ∀ s : ZMod n, d • s = 0 → x + s ∈ A := by
  let w : ZMod n := (n/d : ℕ)
  intro x hx s hs
  have hs' : n ∣ d * s.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
  have hval : n / d ∣ s.val := by
    apply (Nat.mul_dvd_mul_iff_left hd).mp
    rwa [Nat.mul_div_cancel' hn]
  obtain ⟨j,hj⟩ := hval
  have he : s = j • w := by
    symm
    rw [show w = ((n / d : ℕ) : ZMod n) from rfl, nsmul_eq_mul,
      ← Nat.cast_mul, mul_comm j, ← hj, ZMod.natCast_zmod_val]
  have hiter (k : ℕ) : x + k • w ∈ A := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa only [succ_nsmul, ← add_assoc] using hper (x + k • w) ih
  exact he.symm ▸ hiter j

/-- In the remaining large both-full case, either a specified mixed
mode is forced, or periodic descent supplies both tilings, with its
two smaller-group inputs stated at the precise quotient. -/
theorem mixed_row_zero_or_tiles_of_both_top_zero_large {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card)
    (hAtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hAlow : cyclotomic P ℤ ∣ maskPolynomial A)
    (hBlow : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hcommon : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (P^2*Q*R)), ∀ S : Finset (ZMod (P^2*Q*R)),
        IsSpectrum _ S C → ∀ x : ZMod (P^2*Q*R),
          ∃! p : ZMod (P^2*Q*R) × ZMod (P^2*Q*R), p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    (Tiles (P ^ 2 * Q ^ 2 * R) A ∧ Tiles (P ^ 2 * Q ^ 2 * R) B) ∨
      (cyclotomic (P * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q ^ 2 * R) ℤ ∣ maskPolynomial B) := by
  rcases mixed_row_zero_or_Q_period_of_both_top_zero_large hP hQ hR hPQ hPR hQR
    A B h hPval hQval hlarge hAtop hAlow hBlow with hper | hmixed
  · left
    have hd : Q ∣ P ^ 2 * Q ^ 2 * R := dvd_trans (dvd_pow_self Q (by decide))
      ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
    have hA : A.Nonempty := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hlarge)
    exact tiles_both_of_torsion_closure_of_eq hQ.pos (by ring) A B hA h
      (torsion_closure_of_cofactor_step hd hQ.pos A hper) hlower hcommon
  · exact Or.inr hmixed

end FugledeP2Q2R

#print axioms FugledeP2Q2R.torsion_closure_of_cofactor_step
#print axioms FugledeP2Q2R.mixed_row_zero_or_tiles_of_both_top_zero_large
