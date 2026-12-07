module

public import TilingSubgroup
public import CosetTilingBoth

/-! A one-digit coset reduction for the two-square T2 proof.
No Lean implementation of a published T2 theorem is imported. -/

public section
open Polynomial

namespace FugledeP2Q2R

/-- Mixed closure in a chosen two-prime rectangle of exponents. -/
@[expose] def BoxMixedFlags {n : ℕ} (p q a b : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ i j : ℕ, 0 < i → i ≤ a → 0 < j → j ≤ b →
    cyclotomic (p^i) ℤ ∣ maskPolynomial A →
    cyclotomic (q^j) ℤ ∣ maskPolynomial A →
    cyclotomic (p^i*q^j) ℤ ∣ maskPolynomial A

theorem boxMixedFlags_swap {n : ℕ} {p q a b : ℕ} (A : Finset (ZMod n)) :
    BoxMixedFlags p q a b A ↔ BoxMixedFlags q p b a A := by
  constructor <;> intro h i j hi hi' hj hj' hz hw <;>
    simpa only [mul_comm (q^j) (p^i), mul_comm (p^j) (q^i)] using h j i hj hj' hi hi' hw hz

/-- Peel one p digit off a factor in a p-coset. Lower mixed closure for
the actual slice tilings supplies upper mixed closure for both factors. -/
theorem boxMixedFlags_of_p_coset {p q a b : ℕ}
    [NeZero (p^a*q^b)] [NeZero p] [NeZero ((p^a*q^b)*p)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (C : Finset (ZMod (p^a*q^b)))
    (A B : Finset (ZMod ((p^a*q^b)*p))) (t : ZMod ((p^a*q^b)*p))
    (hA : A = (C.image (scaledPoint (p^a*q^b) p)).image fun c => c + t)
    (ht : ∀ z : ZMod ((p^a*q^b)*p), ∃! s : ZMod ((p^a*q^b)*p) × ZMod ((p^a*q^b)*p),
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = z)
    (hl : ∀ D : Finset (ZMod (p^a*q^b)),
      Tiles _ D → BoxMixedFlags p q a b D) :
    BoxMixedFlags p q (a+1) b A ∧ BoxMixedFlags p q (a+1) b B := by
  have hs := tiling_slices_of_scaled_coset C A B t hA ht
  have hC : BoxMixedFlags p q a b C := hl C ⟨actualSlice B (0 : Fin p), hs 0⟩
  have hB (l : Fin p) : BoxMixedFlags p q a b (actualSlice B l) :=
    hl _ ⟨C, unique_add_comm _ _ (hs l)⟩
  have ha (i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
      p^i ∣ p^a*q^b ∧ q^j ∣ p^a*q^b ∧
      p^(i+1) ∣ (p^a*q^b)*p ∧ q^j ∣ (p^a*q^b)*p ∧
      p^(i+1)*q^j ∣ (p^a*q^b)*p := by
    have hx : p^i ∣ p^a := pow_dvd_pow _ hi
    have hy : q^j ∣ q^b := pow_dvd_pow _ hj
    have hz : p^(i+1) ∣ p^a*p := by rw [pow_succ]; exact Nat.mul_dvd_mul hx (dvd_refl p)
    have he : (p^a*q^b)*p = (p^a*p)*q^b := by ac_rfl
    exact ⟨hx.trans (Nat.dvd_mul_right _ _),hy.trans (Nat.dvd_mul_left _ _),
      he ▸ hz.trans (Nat.dvd_mul_right _ _),
      hy.trans ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _)),
      he ▸ Nat.mul_dvd_mul hz hy⟩
  have harith (i j : ℕ) :
      p^(i+1) / Nat.gcd (p^(i+1)) p = p^i ∧
      q^j / Nat.gcd (q^j) p = q^j ∧
      (p^(i+1)*q^j) / Nat.gcd (p^(i+1)*q^j) p = p^i*q^j := by
    have hg : Nat.gcd (q^j) p = 1 := by
      simpa only [pow_one] using Nat.coprime_pow_primes j 1 hq hp hpq.symm
    refine ⟨?_, by rw [hg, Nat.div_one], ?_⟩
    · rw [pow_succ, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hp.pos]
    · rw [pow_succ, show p^i*p*q^j = (p^i*q^j)*p by ac_rfl,
        Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hp.pos]
  constructor
  · intro i j hi hi' hj hj' hpi hqj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hia : i ≤ a := by omega
    obtain ⟨_,_,hdp,hdq,hdpq⟩ := ha i j hia hj'
    obtain ⟨ep,eq,epq⟩ := harith i j
    rw [hA, scaled_coset_mode_iff C t hdp, ep] at hpi
    rw [hA, scaled_coset_mode_iff C t hdq, eq] at hqj
    rw [hA, scaled_coset_mode_iff C t hdpq, epq]
    by_cases hn : i = 0
    · simpa only [hn,pow_zero,one_mul] using hqj
    · exact hC i j (Nat.pos_of_ne_zero hn) hia hj hj' hpi hqj
  · intro i j hi hi' hj hj' hpi hqj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hia : i ≤ a := by omega
    obtain ⟨hlp,hlq,hdp,hdq,hdpq⟩ := ha i j hia hj'
    obtain ⟨ep,eq,epq⟩ := harith i j
    apply mask_mode_of_every_restricted_slice B hdpq
    rw [epq]
    intro l
    have hq' : cyclotomic (q^j) ℤ ∣ maskPolynomial (actualSlice B l) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have hz : 1 < q^(j+1) := one_lt_pow₀ hq.one_lt (by omega)
      have h := partner_pure_restricted_in_every_slice hq C A B t hA ht hdq hqj
        (eq.symm ▸ hlq) (eq.symm ▸ hz) l
      simpa only [eq] using h
    by_cases hn : i = 0
    · simpa only [hn,pow_zero,one_mul] using hq'
    · have hz : 1 < p^i := one_lt_pow₀ hp.one_lt hn
      have hp' := partner_pure_restricted_in_every_slice hp C A B t hA ht hdp hpi
        (ep.symm ▸ hlp) (ep.symm ▸ hz) l
      rw [ep] at hp'
      exact hB l i j (Nat.pos_of_ne_zero hn) hia hj hj' hp' hq'

private theorem boxMixedFlags_of_const_p {p q a b n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hn : n = (p^a*q^b)*p)
    (A B : Finset (ZMod n))
    (ht : ∀ z : ZMod n, ∃! s : ZMod n × ZMod n,
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1+s.2 = z)
    (hconst : ∀ x ∈ A, ∀ y ∈ A,
      ZMod.castHom (hn.symm ▸ Nat.dvd_mul_left p (p^a*q^b)) (ZMod p) x =
      ZMod.castHom (hn.symm ▸ Nat.dvd_mul_left p (p^a*q^b)) (ZMod p) y)
    (hl : ∀ D : Finset (ZMod (p^a*q^b)),
      Tiles _ D → BoxMixedFlags p q a b D) :
    BoxMixedFlags p q (a+1) b A ∧ BoxMixedFlags p q (a+1) b B := by
  subst n
  let : NeZero (p^a*q^b) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero ((p^a*q^b)*p) := ⟨mul_ne_zero (NeZero.ne _) hp.ne_zero⟩
  obtain ⟨⟨x,y⟩,⟨hx,_,_⟩,_⟩ := ht 0
  let f := ZMod.castHom (Nat.dvd_mul_left p (p^a*q^b)) (ZMod p)
  obtain ⟨C,hC⟩ := eq_image_scaled_of_const_reduction A (f x) (fun z hz => hconst z hz x hx)
  exact boxMixedFlags_of_p_coset hp hq hpq C A B _ hC ht hl

/-- This induction is bounded by the two digits on each axis. -/
theorem boxMixedFlags_of_tiles_bounded {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (A : Finset (ZMod (p^a*q^b)))
    (ht : Tiles _ A) : BoxMixedFlags p q a b A := by
  suffices hf : ∀ k a b : ℕ, a+b = k → a ≤ 2 → b ≤ 2 →
      ∀ D : Finset (ZMod (p^a*q^b)), Tiles _ D → BoxMixedFlags p q a b D by
    exact hf (a+b) a b rfl ha hb A ht
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b hk ha hb A hA
    by_cases az : a = 0
    · intro i j hi hi' hj hj' hpi hqj
      omega
    by_cases bz : b = 0
    · intro i j hi hi' hj hj' hpi hqj
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero az
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bz
    obtain ⟨B,ht⟩ := hA
    have hnp : p^(a+1)*q^(b+1) = (p^a*q^(b+1))*p := by rw [pow_succ p a]; ac_rfl
    have hnq : p^(a+1)*q^(b+1) = (q^b*p^(a+1))*q := by rw [pow_succ q b]; ac_rfl
    have hlp (D : Finset (ZMod (p^a*q^(b+1)))) (hD : Tiles _ D) :
        BoxMixedFlags p q a (b+1) D :=
      ih _ (by omega) a (b+1) rfl (by omega) hb D hD
    have hlq (D : Finset (ZMod (q^b*p^(a+1)))) (hD : Tiles _ D) :
        BoxMixedFlags q p b (a+1) D := by
      apply (boxMixedFlags_swap D).mp
      have hf : ∀ n, n = p^(a+1)*q^b → ∀ E : Finset (ZMod n),
          Tiles n E → BoxMixedFlags p q (a+1) b E := by
        intro n hn E hE
        subst n
        exact ih _ (by omega) (a+1) b rfl ha (by omega) E hE
      exact hf _ (mul_comm _ _) D hD
    rcases tiling_const_prime_axis hp hq (a := a+1) (b := b+1)
        (by omega) (by omega) A B ht with (hAp | hAq) | (hBp | hBq)
    · exact (boxMixedFlags_of_const_p hp hq hpq hnp A B ht hAp hlp).1
    · exact (boxMixedFlags_swap A).mp
        (boxMixedFlags_of_const_p hq hp hpq.symm hnq A B ht hAq hlq).1
    · exact (boxMixedFlags_of_const_p hp hq hpq hnp B A (unique_add_comm _ _ ht) hBp hlp).2
    · exact (boxMixedFlags_swap A).mp
        (boxMixedFlags_of_const_p hq hp hpq.symm hnq B A (unique_add_comm _ _ ht) hBq hlq).2

end FugledeP2Q2R

#print axioms FugledeP2Q2R.boxMixedFlags_of_p_coset

#print axioms FugledeP2Q2R.boxMixedFlags_of_tiles_bounded
