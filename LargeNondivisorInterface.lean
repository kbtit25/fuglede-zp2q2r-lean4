module

public import BothFullSingletonClosure
public import BothFullCharNonzero
public import ComplementCriterion

public section

open Polynomial

namespace FugledeP2Q2R

theorem card_le_low_group_of_divisor_without_square {P Q R a : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hd : a ∣ P^2*Q^2*R) (hPval : ¬P^2 ∣ a) (hQval : ¬Q^2 ∣ a) :
    a ≤ P*Q*R := by
  obtain ⟨b,c,hb,hc,rfl⟩ := dvd_mul.mp hd
  obtain ⟨e,f,he,hf,rfl⟩ := dvd_mul.mp hb
  have hbound {p k : ℕ} (hp : Nat.Prime p) (hd : k ∣ p^2) (hn : ¬p^2 ∣ k) :
      k ≤ p := by
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hj' : j = 0 ∨ j = 1 := by
      by_contra! hh
      have : j = 2 := by omega
      subst j
      exact hn dvd_rfl
    rcases hj' with rfl | rfl
    · simpa using hp.one_le
    · simp
  have hleP := hbound hP he (fun h => hPval (h.trans
    ((Nat.dvd_mul_right e f).trans (Nat.dvd_mul_right (e*f) c))))
  have hleQ := hbound hQ hf (fun h => hQval (h.trans
    ((Nat.dvd_mul_left f e).trans (Nat.dvd_mul_right (e*f) c))))
  have hleR := Nat.le_of_dvd hR.pos hc
  exact Nat.mul_le_mul (Nat.mul_le_mul hleP hleQ) hleR

/-- The cardinal implication of the periodic descent needs no
common-complement input. -/
theorem card_dvd_of_periodic_spectrum {n m d : ℕ} [NeZero n]
    (he : n = m*d) (hd : 0 < d)
    (A B : Finset (ZMod n)) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hperiod : ∀ x ∈ A, x + ((n/d : ℕ) : ZMod n) ∈ A)
    (hsmall : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C → Tiles m C) :
    A.card ∣ n := by
  subst n
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero m := ⟨fun hm => (NeZero.ne (m*d)) (by simp [hm])⟩
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m d) (ZMod m))
  have hC : C.Nonempty := hA.image _
  have hh := torsion_closure_of_cofactor_step (Nat.dvd_mul_left d m) hd A hperiod
  have ha : A = fiberPreimage (k := d) C := eq_fiberPreimage_of_torsion_closure A hh
  rw [ha] at h ⊢
  let j : Fin d := ⟨0, hd⟩
  have hc : Spectral m C :=
    ⟨actualSlice B j, isSpectrum_swap (isSpectrum_actual_periodic_slice C B hC h j)⟩
  rw [card_fiberPreimage]
  exact Nat.mul_dvd_mul_right (tiles_card_dvd C (hsmall C hC hc)) d

/-- The large both-top-zero branch without squared cardinal factors
is impossible, conditional only on the two relevant spectral-to-tiling
implications for the prime-index quotients. -/
theorem not_large_both_top_zero_without_square {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hPval : ¬P^2 ∣ A.card) (hQval : ¬Q^2 ∣ A.card)
    (hlarge : P*Q*R < A.card)
    (hAtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C) :
    False := by
  let n := P^2*Q^2*R
  have hA : A.Nonempty := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hlarge)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have enP : n = (P*Q^2*R)*P := by dsimp [n]; ring
  have enQ : n = (P^2*Q*R)*Q := by dsimp [n]; ring
  apply (not_le_of_gt hlarge)
  apply card_le_low_group_of_divisor_without_square hP hQ hR _ hPval hQval
  rcases periodic_side_of_both_top_zero_large hP hQ hR hPQ hPR hQR
    A B h hPval hQval hlarge hAtop hBtop with ha | ha | hb | hb
  · exact card_dvd_of_periodic_spectrum enP hP.pos A B hA h ha hPlower
  · exact card_dvd_of_periodic_spectrum enQ hQ.pos A B hA h ha hQlower
  · rw [← h.1]
    exact card_dvd_of_periodic_spectrum enP hP.pos B A hB (isSpectrum_swap h) hb hPlower
  · rw [← h.1]
    exact card_dvd_of_periodic_spectrum enQ hQ.pos B A hB (isSpectrum_swap h) hb hQlower

end FugledeP2Q2R

#print axioms FugledeP2Q2R.card_le_low_group_of_divisor_without_square
#print axioms FugledeP2Q2R.card_dvd_of_periodic_spectrum

#print axioms FugledeP2Q2R.not_large_both_top_zero_without_square
