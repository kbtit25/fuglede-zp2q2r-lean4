module

public import PrimeSquareFiberBound
public import TilingSubgroup

/-! Cyclic saturated square-factor branch. Compare the cardinality and
fibre argument of Kiss–Malikiosis–Somlai–Vizer, Theorem 2.5, Lemma 6.1,
arXiv:1807.02844. Here the two available p-adic digits give a direct packing. -/

public section

open Polynomial

namespace FugledeP2Q2R

/-- A full coprime cofactor dividing the size of a spectral set lets the two
remaining prime-power digits pack with equality. No lower tiling input. -/
theorem tiles_of_spectral_square_cofactor_dvd {p m : ℕ}
    [NeZero p] [NeZero m] [NeZero (p*p)] [NeZero ((p*p)*m)]
    (hp : p.Prime) (hcop : p.Coprime m)
    (A B : Finset (ZMod ((p*p)*m))) (hAB : IsSpectrum _ A B)
    (hA : A.Nonempty) (hm : m ∣ A.card) :
    Tiles ((p*p)*m) A := by
  classical
  let n := (p*p)*m
  let l := decide (cyclotomic p ℤ ∣ maskPolynomial B)
  let h := decide (cyclotomic (p^2) ℤ ∣ maskPolynomial B)
  let D := squareDigitSet p (!l) (!h)
  let e : ZMod (p*p) →+ ZMod n :=
    { toFun := scaledPoint (p*p) m
      map_zero' := by simp [scaledPoint]
      map_add' := scaledPoint_add }
  let C := D.image e
  have hinj : Function.Injective e := scaledPoint_injective
  have hc : C.card = p ^ ((!l).toNat + (!h).toNat) := by
    rw [Finset.card_image_of_injective _ hinj, squareDigitSet_card]
  have hsep : ∀ a ∈ A, ∀ a' ∈ A, ∀ c ∈ C, ∀ c' ∈ C,
      a-a' = c'-c → a=a' := by
    intro a ha a' ha' c hc' c' hc'' hd
    by_contra hne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc''
    rw [← map_sub] at hd
    have hord : addOrderOf (a-a') = addOrderOf (v-u) := by
      rw [hd,addOrderOf_injective e hinj]
    have hmode := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap hAB)
      a ha a' ha' hne
    rw [hord] at hmode
    rcases squareDigitSet_diff hp (!l) (!h) v u hv hu with he | ⟨hl,he⟩ | ⟨hh,he⟩
    · rw [← hord] at he
      exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp he))
    · rw [he] at hmode
      simp [l,hmode] at hl
    · rw [he] at hmode
      simp [h,hmode] at hh
  have hpack : (A ×ˢ C).card ≤ n := by
    let f : ZMod n × ZMod n → ZMod n := fun z => z.1+z.2
    have hf : Set.InjOn f (↑(A ×ˢ C) : Set _) := by
      rintro ⟨a,c⟩ hac ⟨a',c'⟩ hac' he
      obtain ⟨ha,hc0⟩ := Finset.mem_product.mp hac
      obtain ⟨ha',hc1⟩ := Finset.mem_product.mp hac'
      change a+c=a'+c' at he
      have hd : a-a'=c'-c := by
        calc
          a-a' = (a+c)-(a'+c) := by abel
          _ = (a'+c')-(a'+c) := by rw [he]
          _ = c'-c := by abel
      have hh := hsep a ha a' ha' c hc0 c' hc1 hd
      exact Prod.ext hh (add_left_cancel (by simpa only [hh] using he))
    rw [← Finset.card_image_of_injOn hf]
    exact (Finset.card_le_univ _).trans (ZMod.card n).le
  rw [Finset.card_product] at hpack
  have hpd : p^(l.toNat+h.toNat) ∣ A.card := by
    rw [← hAB.1]
    by_cases hl : cyclotomic p ℤ ∣ maskPolynomial B <;>
      by_cases hh : cyclotomic (p^2) ℤ ∣ maskPolynomial B
    · have hd := card_dvd_of_prime_power_modes hp B {0,1} (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl|rfl
        · simpa using hl
        · exact hh)
      simpa [l,h,hl,hh] using hd
    · have hd := card_dvd_of_prime_power_modes hp B {0} (by
        intro j hj
        rw [Finset.mem_singleton.mp hj,pow_one]
        exact hl)
      simpa [l,h,hl,hh] using hd
    · have hd := card_dvd_of_prime_power_modes hp B {1} (by
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        exact hh)
      simpa [l,h,hl,hh] using hd
    · simp [l,h,hl,hh]
  have hAm : m * p^(l.toNat+h.toNat) ∣ A.card :=
    (hcop.pow_left _).symm.mul_dvd_of_dvd_of_dvd hm hpd
  have hle := Nat.le_of_dvd (Finset.card_pos.mpr hA) hAm
  have hsum : l.toNat + h.toNat + ((!l).toNat + (!h).toNat) = 2 := by
    generalize l = l' at *
    generalize h = h' at *
    cases l' <;> cases h' <;> decide
  have hh : m * p^(l.toNat+h.toNat) * C.card = n := by
    rw [hc,mul_assoc,← pow_add,hsum]
    simp [n,pow_two,mul_comm]
  have hcard : A.card*C.card=n := by
    refine le_antisymm hpack ?_
    calc
      n = m * p^(l.toNat+h.toNat) * C.card := hh.symm
      _ ≤ A.card*C.card := Nat.mul_le_mul_right C.card hle
  exact tiles_of_difference_exclusion A C hcard hsep

private theorem tiles_of_spectral_two_squares_right_square_dvd {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ A B : Finset (ZMod (p^2*q^2)), IsSpectrum _ A B → A.Nonempty → q^2 ∣ A.card →
      Tiles (p^2*q^2) A := by
  let P : ℕ → Prop := fun u =>
    ∀ A B : Finset (ZMod (u*q^2)), IsSpectrum _ A B → A.Nonempty → q^2 ∣ A.card →
      Tiles (u*q^2) A
  change P (p^2)
  rw [pow_two p]
  intro A B hAB hA hqA
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (q^2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero ((p*p)*q^2) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  exact tiles_of_spectral_square_cofactor_dvd hp (((Nat.coprime_primes hp hq).mpr hpq).pow_right 2)
    A B hAB hA hqA

/-- Both orientations of the saturated branch in the cyclic p²q² target. -/
theorem tiles_of_spectral_two_squares_square_dvd {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ A B : Finset (ZMod (p^2*q^2)), IsSpectrum _ A B → A.Nonempty →
      (p^2 ∣ A.card ∨ q^2 ∣ A.card) → Tiles (p^2*q^2) A := by
  have hrev : ∀ A B : Finset (ZMod (q^2*p^2)), IsSpectrum _ A B → A.Nonempty →
      p^2 ∣ A.card → Tiles (q^2*p^2) A :=
    tiles_of_spectral_two_squares_right_square_dvd hq hp hpq.symm
  let F : ℕ → Prop := fun n =>
    ∀ A B : Finset (ZMod n), IsSpectrum _ A B → A.Nonempty → p^2 ∣ A.card → Tiles n A
  have hrev' : F (p^2*q^2) := (mul_comm (q^2) (p^2)) ▸ (show F (q^2*p^2) from hrev)
  intro A B hAB hA hd
  exact hd.elim (hrev' A B hAB hA) (tiles_of_spectral_two_squares_right_square_dvd hp hq hpq A B hAB hA)

#print axioms tiles_of_spectral_square_cofactor_dvd
#print axioms tiles_of_spectral_two_squares_square_dvd

end FugledeP2Q2R
