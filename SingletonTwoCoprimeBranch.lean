module

public import BothFullModes
public import SingletonTwoRankArithmetic
public import SingletonTwoPartSizes

public section
open Polynomial
namespace FugledeP2Q2R

private theorem spectral_square_cap {n p m : ℕ} [NeZero n] [NeZero p] [NeZero m]
    (hp : Nat.Prime p) (he : n = (p*p)*m) (A B : Finset (ZMod n))
    (h : IsSpectrum n A B) (hn : ¬p^2 ∣ A.card) :
    A.card ≤ m*p := by
  subst n
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  exact spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hp A B h hn

/-- For an odd size PQ*k with k > 1 and k coprime to P and Q,
the large-prime packing bound and the genuine double-square zero follow
before using the rank or the local cell classification. -/
theorem singleton_two_odd_coprime_size_pack_and_mode {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)] (hp : Nat.Prime P) (hq : Nat.Prime Q)
    (hpq : P < Q) (hp2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k) (ho : ¬2 ∣ A.card)
    (hk : 1 < k) (hpk : P.Coprime k) (hqk : Q.Coprime k) :
    k ≤ 2*P ∧ cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
  let : NeZero Q := ⟨hq.ne_zero⟩
  let : NeZero (P^2*2) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by decide)⟩
  have hcpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hpval : ¬P^2 ∣ A.card := by
    intro hd
    rw [hs,pow_two,mul_assoc] at hd
    exact hp.coprime_iff_not_dvd.mp (hcpq.mul_right hpk)
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
  have hqval : ¬Q^2 ∣ A.card := by
    intro hd
    rw [hs,pow_two,show P * Q * k = Q * (P*k) by ac_rfl] at hd
    exact hq.coprime_iff_not_dvd.mp (hcpq.symm.mul_right hqk)
      (Nat.dvd_of_mul_dvd_mul_left hq.pos hd)
  have hcap := spectral_square_cap hq (m := P^2*2)
    (show P^2*Q^2*2 = Q*Q*(P^2*2) by ring) A B h hqval
  have hkle : k ≤ 2*P := Nat.le_of_mul_le_mul_left (by
    rw [← hs]
    convert hcap using 1 <;> ring) (Nat.mul_pos hp.pos hq.pos)
  have hk2 : 2 < k := by
    by_contra! hle
    have he : k = 2 := by omega
    rw [hs,he] at ho
    exact ho (Nat.dvd_mul_left _ _)
  have hlarge : P*Q*2 < A.card := by
    rw [hs]
    exact Nat.mul_lt_mul_of_pos_left hk2 (Nat.mul_pos hp.pos hq.pos)
  have hQ2 : 2 < Q := hp2.trans hpq
  exact ⟨hkle,(both_double_square_modes_of_large_card hp hq Nat.prime_two hpq.ne
    hp2.ne' hQ2.ne' A B h hpval hqval hlarge).1⟩

/-- The odd coprime excess forces a truly nondivisor cardinality. -/
theorem singleton_two_odd_coprime_size_not_dvd {P Q k a : ℕ}
    (hs : a = (P*Q)*k) (ho : ¬2 ∣ a) (hk : 1 < k)
    (hpk : P.Coprime k) (hqk : Q.Coprime k) :
    ¬a ∣ P^2*Q^2*2 := by
  intro hd
  have hkd : k ∣ P^2*Q^2*2 := (show k ∣ a by rw [hs]; exact Nat.dvd_mul_left _ _).trans hd
  have hc : k.Coprime (P^2*Q^2) :=
    (hpk.symm.pow_right 2).mul_right (hqk.symm.pow_right 2)
  have h2 : k ∣ 2 := hc.dvd_of_dvd_mul_left hkd
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with he | he
  · omega
  · exact ho (by rw [hs,he]; exact Nat.dvd_mul_left _ _)

end FugledeP2Q2R
#print axioms FugledeP2Q2R.singleton_two_odd_coprime_size_pack_and_mode
#print axioms FugledeP2Q2R.singleton_two_odd_coprime_size_not_dvd
