module

public import LowDigitTiling

public section

open Polynomial

namespace FugledeP2Q2R

/-- At any size \(k s t\), the three low Fourier zeros of a squarefree
two-prime quotient force exactly \(k\) points in every actual joint cell.
The two residue maps are the native cyclic casts, not auxiliary labels. -/
theorem card_joint_prime_residue_filter_of_three_modes {n s t k : ℕ} [NeZero n]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (hd : s*t ∣ n) (hsd : s ∣ n) (htd : t ∣ n)
    (A : Finset (ZMod n)) (hcard : A.card = s*t*k)
    (hS : cyclotomic s ℤ ∣ maskPolynomial A)
    (hT : cyclotomic t ℤ ∣ maskPolynomial A)
    (hST : cyclotomic (s*t) ℤ ∣ maskPolynomial A)
    (u : ZMod s) (v : ZMod t) :
    (A.filter fun a => ZMod.castHom hsd (ZMod s) a = u ∧
      ZMod.castHom htd (ZMod t) a = v).card = k := by
  classical
  let : NeZero (s*t) := ⟨mul_ne_zero hs.ne_zero ht.ne_zero⟩
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hs ht).mpr hst)
  let f := ZMod.castHom hd (ZMod (s*t))
  have hcrt (a : ZMod n) :
      e (f a) = (ZMod.castHom hsd (ZMod s) a, ZMod.castHom htd (ZMod t) a) := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast, map_natCast]
    rfl
  have hvan (d : ℕ) (hdd : d ∣ s*t) (h1 : d ≠ 1) :
      cyclotomic d ℤ ∣ maskPolynomial A := by
    obtain ⟨g, j, hg, hj, rfl⟩ := dvd_mul.mp hdd
    rcases (Nat.dvd_prime hs).mp hg with rfl | rfl <;>
      rcases (Nat.dvd_prime ht).mp hj with rfl | rfl <;>
      (try simp only [one_mul, mul_one] at h1 ⊢) <;>
      first | exact (h1 rfl).elim | exact hS | exact hT | exact hST
  have hr (w : ZMod (s*t)) : residueCount hd A w = k := by
    have h := card_eq_quotient_mul_residueCount hd A hvan w
    rw [hcard] at h
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hs.pos ht.pos) h).symm
  have hfilter :
      (A.filter fun a => ZMod.castHom hsd (ZMod s) a = u ∧ ZMod.castHom htd (ZMod t) a = v) =
      A.filter (fun a => f a = e.symm (u,v)) := by
    ext a
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hu, hv⟩
      apply e.injective
      rw [hcrt, RingEquiv.apply_symm_apply, hu, hv]
    · intro h
      have hh := congrArg e h
      rw [RingEquiv.apply_symm_apply, hcrt] at hh
      exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  rw [hfilter]
  exact hr (e.symm (u,v))

/-- The same CRT cell count at size \(s^2t\). No ordering of the
two primes is imposed. -/
theorem card_joint_prime_residue_filter_eq_of_square_card {n s t : ℕ} [NeZero n]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (hd : s*t ∣ n) (hsd : s ∣ n) (htd : t ∣ n)
    (A : Finset (ZMod n)) (hcard : A.card = s^2*t)
    (hS : cyclotomic s ℤ ∣ maskPolynomial A)
    (hT : cyclotomic t ℤ ∣ maskPolynomial A)
    (hST : cyclotomic (s*t) ℤ ∣ maskPolynomial A)
    (u : ZMod s) (v : ZMod t) :
    (A.filter fun a => ZMod.castHom hsd (ZMod s) a = u ∧
      ZMod.castHom htd (ZMod t) a = v).card = s := by
  apply card_joint_prime_residue_filter_of_three_modes hs ht hst hd hsd htd A _ hS hT hST
  rw [hcard]
  ring

/-- Actual low-(P,Q) cell counts in the native coordinate convention.
Either squared-size orientation can use this single statement. -/
theorem singleton_two_low_grid_cell_card_of_three_modes {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (A : Finset (ZMod (P^2*Q^2*2))) (hcard : A.card = P*Q*k)
    (hAP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hAPQ : cyclotomic (P*Q) ℤ ∣ maskPolynomial A)
    (u : ZMod P) (v : ZMod Q) :
    (A.filter fun a => (lowTriple P Q 2 a).1 = u ∧ (lowTriple P Q 2 a).2.1 = v).card = k := by
  have hd : P*Q ∣ P^2*Q^2*2 := ⟨P*Q*2, by ring⟩
  exact card_joint_prime_residue_filter_of_three_modes hP hQ hPQ hd _ _ A hcard hAP hAQ hAPQ u v

/-- Both near-saturated odd sizes in the singleton-two group, expressed
as one joint-cell statement. -/
theorem singleton_two_low_grid_cell_card_of_square_size {P Q s : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (A : Finset (ZMod (P^2*Q^2*2)))
    (hcard : (s = P ∧ A.card = P^2*Q) ∨ (s = Q ∧ A.card = P*Q^2))
    (hAP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hAPQ : cyclotomic (P*Q) ℤ ∣ maskPolynomial A)
    (u : ZMod P) (v : ZMod Q) :
    (A.filter fun a => (lowTriple P Q 2 a).1 = u ∧ (lowTriple P Q 2 a).2.1 = v).card = s := by
  apply singleton_two_low_grid_cell_card_of_three_modes hP hQ hPQ A _ hAP hAQ hAPQ
  rcases hcard with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ <;> rw [hh] <;> ring

end FugledeP2Q2R

#print axioms FugledeP2Q2R.card_joint_prime_residue_filter_of_three_modes
#print axioms FugledeP2Q2R.card_joint_prime_residue_filter_eq_of_square_card
#print axioms FugledeP2Q2R.singleton_two_low_grid_cell_card_of_three_modes
#print axioms FugledeP2Q2R.singleton_two_low_grid_cell_card_of_square_size
