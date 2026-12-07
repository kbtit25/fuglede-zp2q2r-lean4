module

public import PrimeSquareFiberBound
public import ComplementCriterion
public import ProjectionLift

/-! A spectral set of prime coindex has a canonical complement under the
square-prime hypotheses used in the small Fuglede manuscript. The same
complement works for every set with the fixed spectrum. -/

public section

open Polynomial

namespace FugledeP2Q2R

private theorem complement_from_embedded_differences {n p g : ℕ} [NeZero n]
    (L : Finset (ZMod n)) (hsize : L.card * p = n)
    (S : Finset (ZMod g)) (hc : S.card = p)
    (embed : ZMod g →+ ZMod n) (he : Function.Injective embed)
    (hforbid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ¬cyclotomic (addOrderOf (x - y)) ℤ ∣ maskPolynomial L) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A L →
      ∀ z : ZMod n, ∃! u : ZMod n × ZMod n, u.1 ∈ A ∧ u.2 ∈ T ∧ u.1 + u.2 = z := by
  classical
  let T := S.image embed
  refine ⟨T, ?_⟩
  intro A hs
  apply unique_add_of_difference_exclusion A T
  · rw [← hs.1, show T.card = p from (Finset.card_image_of_injective S he).trans hc, hsize, ZMod.card]
  · intro a ha a' ha' t ht t' ht' hh
    by_contra hne
    rcases Finset.mem_image.mp ht with ⟨s, hsS, rfl⟩
    rcases Finset.mem_image.mp ht' with ⟨s', hs'S, rfl⟩
    have hh' : a - a' = embed s' - embed s := hh
    have hdiff : s' ≠ s := by
      intro heq
      rw [heq, sub_self] at hh'
      exact hne (sub_eq_zero.mp hh')
    have hroot := isSpectrum_difference_forces_cyclotomic L A (isSpectrum_swap hs) a ha a' ha' hne
    rw [hh', ← map_sub, addOrderOf_injective embed he] at hroot
    exact hforbid s' hs'S s hsS hdiff hroot

theorem common_complement_prime_cofactor_squared {n p : ℕ} [NeZero n]
    [NeZero p] [NeZero (p * p)] (hp : Nat.Prime p)
    (L : Finset (ZMod n)) (hsize : L.card * p = n) (hval : ¬p ^ 2 ∣ L.card)
    (embed : ZMod (p * p) →+ ZMod n) (he : Function.Injective embed) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A L →
      ∀ z : ZMod n, ∃! u : ZMod n × ZMod n, u.1 ∈ A ∧ u.2 ∈ T ∧ u.1 + u.2 = z := by
  classical
  by_cases hlow : cyclotomic p ℤ ∣ maskPolynomial L
  · have hhigh : ¬ cyclotomic (p ^ 2) ℤ ∣ maskPolynomial L := by
      intro hz
      apply hval
      have hd := card_dvd_of_prime_power_modes hp L {0, 1} (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simpa using hlow
        · simpa using hz)
      simpa using hd
    refine complement_from_embedded_differences L hsize (squareDigitSet p false true)
      (by simp [squareDigitSet_card]) embed he ?_
    intro x hx y hy hne
    have ho := squareDigitSet_diff hp false true x y hx hy
    rcases ho with h1 | ⟨hbot, _⟩ | ⟨_, h2⟩
    · exact (hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h1))).elim
    · cases hbot
    · simpa only [h2] using hhigh
  · refine complement_from_embedded_differences L hsize (squareDigitSet p true false)
      (by simp [squareDigitSet_card]) embed he ?_
    intro x hx y hy hne
    have ho := squareDigitSet_diff hp true false x y hx hy
    rcases ho with h1 | ⟨_, h2⟩ | ⟨hbot, _⟩
    · exact (hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h1))).elim
    · simpa only [h2] using hlow
    · cases hbot

theorem common_complement_prime_cofactor_singleton {n p : ℕ} [NeZero n] [NeZero p]
    (hp : Nat.Prime p) (L : Finset (ZMod n)) (hsize : L.card * p = n)
    (hval : ¬p ∣ L.card) (embed : ZMod p →+ ZMod n) (he : Function.Injective embed) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A L →
      ∀ z : ZMod n, ∃! u : ZMod n × ZMod n, u.1 ∈ A ∧ u.2 ∈ T ∧ u.1 + u.2 = z := by
  classical
  refine complement_from_embedded_differences L hsize (Finset.univ : Finset (ZMod p))
    (by simp [ZMod.card]) embed he ?_
  intro x hx y hy hne
  rcases primeDigitSet_diff_exists hp true x y (by simp [primeDigitSet])
    (by simp [primeDigitSet]) with ⟨i, hi, ho⟩
  rcases hi with rfl | ⟨rfl, _⟩
  · rw [pow_zero] at ho
    exact (hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp ho))).elim
  · rw [pow_one] at ho
    intro hf
    apply hval
    apply prime_dvd_card_of_pure_cyclotomic_mode (j := 0) hp L
    simpa [ho] using hf

/-- The cyclic subgroup of any positive divisor order, with its actual
additive embedding. -/
theorem exists_cyclic_embedding_of_dvd {n d : ℕ} [NeZero n] [NeZero d]
    (hd : d ∣ n) : ∃ f : ZMod d →+ ZMod n, Function.Injective f := by
  obtain ⟨k, hk⟩ := hd
  subst n
  have hkn : k ≠ 0 := fun hz => (NeZero.ne (d * k)) (by simp [hz])
  let : NeZero k := ⟨hkn⟩
  exact ⟨{ toFun := scaledPoint d k
           map_zero' := by simp [scaledPoint]
           map_add' := scaledPoint_add }, scaledPoint_injective⟩

/-- Prime coindex in a modulus with no cubed prime factor at this prime. -/
theorem common_complement_prime_coindex {n p : ℕ} [NeZero n]
    (hp : Nat.Prime p) (L : Finset (ZMod n)) (hsize : L.card * p = n)
    (hcube : ¬p ^ 3 ∣ n) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A L →
      ∀ z : ZMod n, ∃! u : ZMod n × ZMod n, u.1 ∈ A ∧ u.2 ∈ T ∧ u.1 + u.2 = z := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p * p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  by_cases hd : p ^ 2 ∣ n
  · obtain ⟨f, hf⟩ := exists_cyclic_embedding_of_dvd (by simpa only [pow_two] using hd :
      p * p ∣ n)
    apply common_complement_prime_cofactor_squared hp L hsize _ f hf
    intro hv
    apply hcube
    rw [← hsize, pow_succ]
    exact Nat.mul_dvd_mul hv (dvd_refl p)
  · obtain ⟨f, hf⟩ := exists_cyclic_embedding_of_dvd
      (hsize ▸ Nat.dvd_mul_left p L.card)
    apply common_complement_prime_cofactor_singleton hp L hsize _ f hf
    intro hv
    apply hd
    rw [← hsize, pow_two]
    exact Nat.mul_dvd_mul hv (dvd_refl p)

/-- When the group decomposes into a quotient and a prime-power direction
whose prime does not divide the spectrum size, saturation of the quotient
gives a common complement, namely the full kernel of reduction. -/
theorem common_complement_saturated_primePower_projection {m p e : ℕ}
    [NeZero m] [NeZero (m * p ^ e)] (hp : Nat.Prime p)
    (L : Finset (ZMod (m * p ^ e))) (hsize : L.card = m) (hval : ¬p ∣ L.card) :
    ∃ T : Finset (ZMod (m * p ^ e)), ∀ A : Finset (ZMod (m * p ^ e)),
      IsSpectrum (m * p ^ e) A L → ∀ z : ZMod (m * p ^ e),
        ∃! u : ZMod (m * p ^ e) × ZMod (m * p ^ e),
          u.1 ∈ A ∧ u.2 ∈ T ∧ u.1 + u.2 = z := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m (p ^ e)) (ZMod m)
  let T := (Finset.univ : Finset (ZMod (m * p ^ e))).filter (fun t => f t ∈ ({0} : Finset (ZMod m)))
  refine ⟨T, ?_⟩
  intro A hA
  have hs : ¬p ∣ A.card := by rwa [← hA.1]
  have hi : Set.InjOn f (↑A : Set _) := (spectralPair_cast_primePower_injective hp A L hA hs).1
  have hfull : A.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hi, ← hA.1, hsize, Finset.card_univ, ZMod.card]
  have htil : ∀ x : ZMod m, ∃! u : ZMod m × ZMod m,
      u.1 ∈ A.image f ∧ u.2 ∈ ({0} : Finset (ZMod m)) ∧ u.1 + u.2 = x := by
    rw [hfull]
    intro x
    refine ⟨(x,0), by simp, ?_⟩
    rintro ⟨a,b⟩ ⟨_,hb,he⟩
    have hb' : b = 0 := Finset.mem_singleton.mp hb
    subst b
    exact Prod.ext (by simpa using he) rfl
  exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A {0} hi htil

end FugledeP2Q2R
