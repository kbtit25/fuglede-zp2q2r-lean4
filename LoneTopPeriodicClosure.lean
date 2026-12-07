module

public import PeriodicModeBridge
public import LoneTopActualLines

public section

open Polynomial

namespace FugledeP2Q2R

theorem tiles_both_of_torsion_closure_of_eq {n m k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = m*k)
    (A B : Finset (ZMod n)) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hperiod : ∀ x ∈ A, ∀ s : ZMod n, k • s = 0 → x+s ∈ A)
    (hlower : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C → Tiles m C)
    (hcommon : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C →
      ∃ T : Finset (ZMod m), ∀ S : Finset (ZMod m), IsSpectrum m S C →
        ∀ x : ZMod m, ∃! p : ZMod m × ZMod m, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles n A ∧ Tiles n B := by
  subst n
  let : NeZero m := ⟨fun hm => (NeZero.ne (m*k)) (by simp [hm])⟩
  let : NeZero k := ⟨hk.ne'⟩
  exact tiles_both_of_torsion_closure A B hA h hperiod hlower hcommon

theorem tiles_both_of_top_zero_and_two_missing_pure_modes {P Q R p q r m : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hdirs : (p = P ∧ q = Q ∧ r = R) ∨ (p = P ∧ q = R ∧ r = Q) ∨
      (p = Q ∧ q = R ∧ r = P))
    (hr3 : 3 ≤ r) (hn : P ^ 2 * Q ^ 2 * R = m*p)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hB : B.Nonempty)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hmissr : ¬cyclotomic r ℤ ∣ maskPolynomial A)
    (hmissq : ¬cyclotomic q ℤ ∣ maskPolynomial A)
    (hlower : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C → Tiles m C)
    (hcommon : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C →
      ∃ T : Finset (ZMod m), ∀ S : Finset (ZMod m), IsSpectrum m S C →
        ∀ x : ZMod m, ∃! p : ZMod m × ZMod m, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles (P ^ 2 * Q ^ 2 * R) A ∧ Tiles (P ^ 2 * Q ^ 2 * R) B := by
  have hp : 0 < p := by
    rcases hdirs with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
    · exact hP.pos
    · exact hP.pos
    · exact hQ.pos
  exact (tiles_both_of_torsion_closure_of_eq hp hn B A hB (isSpectrum_swap h)
    (top_zero_missing_two_pure_modes_forces_period hP hQ hR hdirs hr3 A B h
      hTopB hmissr hmissq) hlower hcommon).symm

/-- For this orientation the previously proposed cube-periodicity input
is unnecessary: at least one of the missing primes Q and R is odd, and
the actual-mask rectangle theorem then supplies global P-periodicity. -/
theorem top_zero_missing_Q_R_forces_P_period {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hmissQ : ¬cyclotomic Q ℤ ∣ maskPolynomial A)
    (hmissR : ¬cyclotomic R ℤ ∣ maskPolynomial A) :
    ∀ x ∈ B, ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), P • s = 0 → x+s ∈ B := by
  by_cases hr : 3 ≤ R
  · exact top_zero_missing_two_pure_modes_forces_period hP hQ hR
      (Or.inl ⟨rfl,rfl,rfl⟩) hr A B h hTopB hmissR hmissQ
  · have hq : 3 ≤ Q := by
      have h₂q := hQ.two_le
      have h₂r := hR.two_le
      omega
    exact top_zero_missing_two_pure_modes_forces_period hP hQ hR
      (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) hq A B h hTopB hmissQ hmissR

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_of_top_zero_and_two_missing_pure_modes

#print axioms FugledeP2Q2R.top_zero_missing_Q_R_forces_P_period
