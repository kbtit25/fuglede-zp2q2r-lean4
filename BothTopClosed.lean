module

public import CrossFiberMass
public import CrossCompletion
public import TetraPeriodic

public section

namespace FugledeP2Q2R

open Polynomial Fuglede.Zp2q2r

/-- The both-primitive-nonvanishing branch forces at least one member of the
spectral pair into a prime-index coset. -/
theorem not_both_top_missing_without_low_plane {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty)
    (hTopA : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hNoA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hNoB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) : False := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let f := fun a => (lowTriple P Q R a).1
  let g := fun a => (lowTriple P Q R a).2.1
  let k := fun a => (lowTriple P Q R a).2.2
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  obtain ⟨⟨c,hc⟩,_⟩ := both_top_missing_cross_of_neither_plane hP hQ hR
    hPQ hPR hQR A B h hA hTopA hTopB hNoA hNoB
  obtain ⟨hmA,_⟩ := both_double_square_modes_of_neither_low_plane hP hQ hR
    A B h hA hB hTopA hTopB hNoA hNoB
  obtain ⟨hlA,hlB⟩ := both_top_missing_exactly_one_low_prime_each hP hQ hR
    hPQ hPR hQR A B h hA hTopA hTopB hNoA hNoB
  have sh (a) (ha : a ∈ A) : (f a = c.1 ∧ g a = c.2.1) ∨
      (f a = c.1 ∧ k a = c.2.2) ∨ (g a = c.2.1 ∧ k a = c.2.2) :=
    hc _ ⟨a,ha,rfl⟩
  obtain ⟨_,⟨a,ha,rfl⟩,ha'⟩ := hNoA.1 c.1
  obtain ⟨_,⟨b,hb,rfl⟩,hb'⟩ := hNoA.2.1 c.2.1
  obtain ⟨_,⟨d,hd,rfl⟩,hd'⟩ := hNoA.2.2 c.2.2
  have hcell (x) (hx : x ∈ A) (ho : f x ≠ c.1 ∨ g x ≠ c.2.1)
      (y) (hy : y ∈ A) (hf : f y = f x) (hg : g y = g x) : k y = k x := by
    have obs (u) (hu : u ∈ A) (hn : f u ≠ c.1 ∨ g u ≠ c.2.1) :
        k u = c.2.2 := by
      rcases (sh u hu).resolve_left (fun hh => hn.elim (fun h' => h' hh.1)
          (fun h' => h' hh.2)) with hh | hh <;> exact hh.2
    rw [obs x hx ho, obs y hy (by rwa [hf,hg])]
  obtain ⟨s,hs⟩ : ∃ s : ℕ, ∀ x ∈ A, (f x ≠ c.1 ∨ g x ≠ c.2.1) →
      (A.filter (fun y => f y = f x ∧ g y = g x)).card = s := by
    rcases hlB with ⟨_,hq⟩ | ⟨_,hp⟩
    · exact ⟨P, fun x hx ho => unique_singleton_fiber_card_eq_prime hP hQ hR
        hPQ hPR hQR (Or.inl ⟨rfl,rfl⟩) A B (isSpectrum_swap h) hmA hq x hx
        (hcell x hx ho)⟩
    · exact ⟨Q, fun x hx ho => unique_singleton_fiber_card_eq_prime hP hQ hR
        hPQ hPR hQR (Or.inr ⟨rfl,rfl⟩) A B (isSpectrum_swap h) hmA hp x hx
        (hcell x hx ho)⟩
  rcases hlA with ⟨hp,_⟩ | ⟨hq,_⟩
  · exact cross_incompatible_uniform_first A f g k c.1 c.2.1 c.2.2 sh
      ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩ ⟨d,hd,hd'⟩ s hs
      (prime_mode_uniform_residueCount hP A
        (dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
          (Nat.dvd_mul_right _ _)) hp)
  · apply cross_incompatible_uniform_first A g f k c.2.1 c.1 c.2.2
      (fun x hx => (sh x hx).elim (fun hh => Or.inl hh.symm)
        (fun hh => hh.elim (fun hh' => Or.inr (Or.inr hh'))
          (fun hh' => Or.inr (Or.inl hh'))))
      ⟨b,hb,hb'⟩ ⟨a,ha,ha'⟩ ⟨d,hd,hd'⟩ s
    · intro x hx ho
      simpa only [and_comm] using hs x hx (Or.symm ho)
    · exact prime_mode_uniform_residueCount hQ A
        (dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
          (Nat.dvd_mul_right _ _)) hq

/-- Outside the two lower-group reduction cases, a spectral pair has at
least one member with a zero at a primitive character. -/
theorem full_mode_or_low_plane {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hA : A.Nonempty) :
    (cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A) ∨
      (cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B) ∨
      ¬NoCoordPlane (lowTriple P Q R '' (↑A : Set _)) ∨
      ¬NoCoordPlane (lowTriple P Q R '' (↑B : Set _)) := by
  classical
  by_contra! hn
  exact not_both_top_missing_without_low_plane hP hQ hR hPQ hPR hQR
    A B h hA hn.1 hn.2.1 hn.2.2.1 hn.2.2.2

end FugledeP2Q2R

#print axioms FugledeP2Q2R.not_both_top_missing_without_low_plane

#print axioms FugledeP2Q2R.full_mode_or_low_plane
