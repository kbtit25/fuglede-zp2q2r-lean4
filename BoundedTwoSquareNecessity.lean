module

public import SubgroupMixedModes
public import BoundedTwoSquareReduction

public section
open Polynomial
open scoped BigOperators
namespace FugledeP2Q2R

/-- These are precisely the four possible two-prime mixed orders,
expressed without either a global or an unrestricted T2 premise. -/
@[expose] def TwoSquareMixedFlags (P Q : ℕ) (A : Finset (ZMod (P^2*Q^2))) : Prop :=
  ∀ i j : ℕ, 0 < i → i ≤ 2 → 0 < j → j ≤ 2 →
    (cyclotomic (P^i) ℤ ∣ maskPolynomial A) → (cyclotomic (Q^j) ℤ ∣ maskPolynomial A) →
    cyclotomic (P^i*Q^j) ℤ ∣ maskPolynomial A

theorem mixedModesClosed_iff_twoSquareMixedFlags {P Q : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (A : Finset (ZMod (P^2*Q^2))) : MixedModesClosed A ↔ TwoSquareMixedFlags P Q A := by
  classical
  constructor
  · intro h i j hi hi' hj hj' hPi hQj
    let e (s : ℕ) := if s = P then i else j
    have heP : e P = i := by simp [e]
    have heQ : e Q = j := by simp [e,hPQ.symm]
    have h := h {P,Q} e (by simp) (by
      intro s hs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [heP]
        exact ⟨hP,hi,(pow_dvd_pow _ hi').trans (Nat.dvd_mul_right _ _),hPi⟩
      · rw [heQ]
        exact ⟨hQ,hj,(pow_dvd_pow _ hj').trans (Nat.dvd_mul_left _ _),hQj⟩)
    simpa [Finset.prod_insert,hPQ,heP,heQ] using h
  · intro h S e hS hsm
    have hx (p : ℕ) (hp : p ∈ S) : p = P ∨ p = Q := by
      obtain ⟨hprime,hpos,hdiv,_⟩ := hsm p hp
      have hd := (dvd_pow_self p hpos.ne').trans hdiv
      rcases hprime.dvd_mul.mp hd with h1 | h2
      · exact Or.inl (((Nat.dvd_prime hP).mp (hprime.dvd_of_dvd_pow h1)).resolve_left hprime.ne_one)
      · exact Or.inr (((Nat.dvd_prime hQ).mp (hprime.dvd_of_dvd_pow h2)).resolve_left hprime.ne_one)
    have hbound {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
        (hdiv : p ^ e p ∣ p^2*q^2) : e p ≤ 2 := by
      have hc := Nat.coprime_pow_primes (e p) 2 hp hq hpq
      have hd := hc.dvd_of_dvd_mul_right hdiv
      have ht := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hp.ne_zero)).mp hd
      simpa only [Nat.factorization_pow_self hp] using ht
    by_cases hp : P ∈ S
    · by_cases hq : Q ∈ S
      · have hS' : S = {P,Q} := by
          ext s
          simp only [Finset.mem_insert,Finset.mem_singleton]
          exact ⟨hx s,fun hs => hs.elim (fun he => he.symm ▸ hp) (fun he => he.symm ▸ hq)⟩
        rw [hS',Finset.prod_insert (by simp [hPQ]),Finset.prod_singleton]
        exact h _ _ (hsm P hp).2.1 (hbound hP hQ hPQ (hsm P hp).2.2.1)
          (hsm Q hq).2.1 (hbound hQ hP hPQ.symm (by rw [mul_comm]; exact (hsm Q hq).2.2.1))
          (hsm P hp).2.2.2 (hsm Q hq).2.2.2
      · have hS' : S = {P} := by
          ext s
          simp only [Finset.mem_singleton]
          exact ⟨fun hs => (hx s hs).resolve_right (fun he => hq (he ▸ hs)),fun he => he.symm ▸ hp⟩
        simpa [hS'] using (hsm P hp).2.2.2
    · obtain ⟨s,hs⟩ := hS
      have hq : Q ∈ S := ((hx s hs).resolve_left (fun he => hp (he ▸ hs))) ▸ hs
      have hS' : S = {Q} := by
        ext s
        simp only [Finset.mem_singleton]
        exact ⟨fun hs => (hx s hs).resolve_left (fun he => hp (he ▸ hs)),fun he => he.symm ▸ hq⟩
      simpa [hS'] using (hsm Q hq).2.2.2

/-- The approved bounded T2 statement, without external Lean assumptions. -/
theorem twoSquareMixedFlags_of_tiles {P Q : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (A : Finset (ZMod (P^2*Q^2))) (hA : Tiles _ A) :
    TwoSquareMixedFlags P Q A :=
  boxMixedFlags_of_tiles_bounded hP hQ hPQ le_rfl le_rfl A hA

/-- Original reverse Fuglede implication, with no lower theorem supplied. -/
theorem p2q2r_spectral_of_tiles {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A : Finset (ZMod (P^2*Q^2*R))) (hA : Tiles _ A) :
    Spectral _ A :=
  spectral_of_tile_of_twoPrime_T2 hP hQ hR hPQ hPR hQR A hA
    (fun B hB => (mixedModesClosed_iff_twoSquareMixedFlags hP hQ hPQ B).mpr
      (twoSquareMixedFlags_of_tiles hP hQ hPQ B hB))

end FugledeP2Q2R

#print axioms FugledeP2Q2R.mixedModesClosed_iff_twoSquareMixedFlags
#print axioms FugledeP2Q2R.twoSquareMixedFlags_of_tiles
#print axioms FugledeP2Q2R.p2q2r_spectral_of_tiles
