module

public import TilingSubgroup
public import SpectrumDigits
public import Mathlib.RingTheory.Coprime.Lemmas

/-! The squarefree-prime subgroup reduction for mixed cyclotomic
vanishing. The remaining dependency is the two-prime cyclic tiling
theorem; this file does not assume any mixed zeros of the original tile. -/

public section

open Polynomial
open scoped BigOperators

namespace FugledeP2Q2R

theorem mixedModes_of_coprime_prime_subgroup {m r : ℕ}
    [NeZero m] [NeZero r] [NeZero (m * r)] (hr : Nat.Prime r) (hc : m.Coprime r)
    (A B : Finset (ZMod (m * r))) (ha : ¬ r ∣ A.card)
    (ht : ∀ x : ZMod (m * r), ∃! s : ZMod (m * r) × ZMod (m * r),
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = x)
    (hlower : ∀ C : Finset (ZMod m), Tiles m C → MixedModesClosed C) :
    MixedModesClosed A ∧ MixedModesClosed B := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m r) (ZMod m)
  obtain ⟨hinj, hslice⟩ := coprime_prime_subgroup_tiling hr A B ha ht
  have hm (p a : ℕ) (hp : Nat.Prime p) (hne : p ≠ r) (hdiv : p ^ a ∣ m * r) :
      p ^ a ∣ m := by
    have hc' : (p ^ a).Coprime r := by
      simpa only [pow_one] using Nat.coprime_pow_primes a 1 hp hr hne
    exact hc'.dvd_of_dvd_mul_right hdiv
  have hprod (S : Finset ℕ) (e : ℕ → ℕ)
      (hprime : ∀ p ∈ S, Nat.Prime p ∧ p ≠ r ∧ p ^ e p ∣ m * r) :
      (∏ p ∈ S, p ^ e p) ∣ m := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_pow_primes _ _ (hprime p hp).1 (hprime q hq).1 hpq)
    · intro p hp
      exact hm p (e p) (hprime p hp).1 (hprime p hp).2.1 (hprime p hp).2.2
  have heq : (m * r).factorization r = 1 := by
    have hn : ¬ r ∣ m := hr.coprime_iff_not_dvd.mp hc.symm
    rw [Nat.factorization_mul (NeZero.ne m) (NeZero.ne r), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, hr.factorization_self, zero_add]
  constructor
  · intro S e hS hp
    have hx (p : ℕ) (h : p ∈ S) : p ≠ r := by
      intro he
      subst p
      have he : e r - 1 + 1 = e r := by have := (hp r h).2.1; omega
      apply ha
      apply prime_dvd_card_of_pure_cyclotomic_mode (j := e r - 1) hr A
      rw [he]
      exact (hp r h).2.2.2
    have hd : (∏ p ∈ S, p ^ e p) ∣ m :=
      hprod S e (fun p h => ⟨(hp p h).1, hx p h, (hp p h).2.2.1⟩)
    apply (projected_mask_mode_iff A hd hinj).mp
    have hA' : Tiles m (A.image f) :=
      ⟨actualSlice B (0 : Fin r), hslice 0⟩
    apply hlower (A.image f) hA' S e hS
    intro p hp'
    obtain ⟨hprime, hpos, hdiv, hmode⟩ := hp p hp'
    have hdiv' := hm p (e p) hprime (hx p hp') hdiv
    exact ⟨hprime, hpos, hdiv', (projected_mask_mode_iff A hdiv' hinj).mpr hmode⟩
  · intro S e hS hp
    let S' := S.erase r
    have hprime (p : ℕ) (h : p ∈ S') : Nat.Prime p ∧ p ≠ r ∧ p ^ e p ∣ m * r := by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
      exact ⟨(hp p hmem).1, hne, (hp p hmem).2.2.1⟩
    let d := ∏ p ∈ S', p ^ e p
    have hd : d ∣ m := hprod S' e hprime
    by_cases hS' : S'.Nonempty
    · have hmode (j : Fin r) : Polynomial.cyclotomic d ℤ ∣ maskPolynomial (actualSlice B j) := by
        have hT : Tiles m (actualSlice B j) := ⟨A.image f, unique_add_comm _ _ (hslice j)⟩
        apply hlower (actualSlice B j) hT S' e hS'
        intro p h
        obtain ⟨hprime, _, hdiv⟩ := hprime p h
        have hmem := (Finset.mem_erase.mp h).2
        obtain ⟨_, hpos, _, hz⟩ := hp p hmem
        have hdiv' := hm p (e p) hprime (Finset.mem_erase.mp h).1 hdiv
        refine ⟨hprime, hpos, hdiv', ?_⟩
        have he : e p - 1 + 1 = e p := by omega
        have h' : p ^ (e p - 1 + 1) ∣ m := by simpa only [he] using hdiv'
        have h'' : cyclotomic (p ^ (e p - 1 + 1)) ℤ ∣ maskPolynomial B := by
          simpa only [he] using hz
        simpa only [he] using partner_primary_mode_in_every_slice hprime A B h' ht h'' hinj hslice j
      by_cases hrS : r ∈ S
      · have he : e r = 1 := by
          have hbound := (hr.pow_dvd_iff_le_factorization (NeZero.ne (m * r))).mp (hp r hrS).2.2.1
          have hpos := (hp r hrS).2.1
          omega
        have hmul : d * r = ∏ p ∈ S, p ^ e p := by
          simpa only [d, S', he, pow_one] using Finset.prod_erase_mul S (fun p => p ^ e p) hrS
        rw [← hmul]
        have hcr : d.Coprime r := hc.coprime_dvd_left hd
        have hz := mask_mode_of_every_slice hc B hd hmode (1 : ZMod r)
        simpa only [ZMod.addOrderOf_one, hcr.lcm_eq_mul] using hz
      · have he : d = ∏ p ∈ S, p ^ e p := by simp [d, S', Finset.erase_eq_of_notMem hrS]
        rw [← he]
        simpa only [addOrderOf_zero, Nat.lcm_one_right] using
          mask_mode_of_every_slice hc B hd hmode (0 : ZMod r)
    · have he : S = {r} := by
        have hall : ∀ p ∈ S, p = r := by
          intro p h
          by_contra hne
          exact hS' ⟨p, Finset.mem_erase.mpr ⟨hne, h⟩⟩
        obtain ⟨p, hp'⟩ := hS
        have hr' : r ∈ S := hall p hp' ▸ hp'
        apply Finset.Subset.antisymm
        · intro s hs
          exact Finset.mem_singleton.mpr (hall s hs)
        · simpa using hr'
      simpa [he] using (hp r (by simp [he])).2.2.2

/-- The reverse Fuglede implication for P²Q²R after the two-prime T2
necessity theorem is supplied for the P²Q² subgroup. -/
theorem spectral_of_tile_of_twoPrime_T2 {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (A : Finset (ZMod (p ^ 2 * q ^ 2 * r)))
    (ht : Tiles (p ^ 2 * q ^ 2 * r) A)
    (hlower : ∀ C : Finset (ZMod (p ^ 2 * q ^ 2)),
      Tiles (p ^ 2 * q ^ 2) C → MixedModesClosed C) :
    Spectral (p ^ 2 * q ^ 2 * r) A := by
  let M := p ^ 2 * q ^ 2
  let : NeZero M := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (M * r) := ⟨mul_ne_zero (NeZero.ne M) hr.ne_zero⟩
  have hcop : M.Coprime r := by
    have hp' := Nat.coprime_pow_primes 2 1 hp hr hpr
    have hq' := Nat.coprime_pow_primes 2 1 hq hr hqr
    simpa only [pow_one] using hp'.mul_left hq'
  obtain ⟨B, hB⟩ := ht
  have hpow : ¬ r ^ 2 ∣ M * r := by
    rw [hr.pow_dvd_iff_le_factorization (NeZero.ne (M * r)), Nat.factorization_mul (NeZero.ne M)
      hr.ne_zero, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
      (hr.coprime_iff_not_dvd.mp hcop.symm), hr.factorization_self, zero_add]
    decide
  have hno := singleton_prime_not_shared A B hB hpow
  apply spectral_of_tile_and_mixed_modes hp hq hr hpq hpr hqr A ⟨B, hB⟩
  by_cases hn : r ∣ A.card
  · have hn' : ¬ r ∣ B.card := fun h => hno ⟨hn, h⟩
    exact (mixedModes_of_coprime_prime_subgroup hr hcop B A hn' (unique_add_comm A B hB) hlower).2
  · exact (mixedModes_of_coprime_prime_subgroup hr hcop A B hn hB hlower).1

end FugledeP2Q2R
