module

public import SingletonTwoEvenMixedRank
public import EvenCrossedTile
public import OddBalancedSameLow
public import SingletonPeriodicModes

public section

open Polynomial

namespace FugledeP2Q2R

private theorem two_torsion_disjunction {m : ℕ} [NeZero (m*2)] (x : ZMod (m*2))
    (hx : 2 • x = 0) : x = 0 ∨ x = (m : ZMod (m*2)) := by
  let hd := Nat.dvd_mul_left 2 m
  obtain ⟨i,hi⟩ := (singletonTwoAxis_range_iff hd x).mpr hx
  rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
  · exact Or.inl (hi.symm.trans (singletonTwoAxis_zero hd))
  · right
    rw [← hi]
    change ((ZMod.val (1 : ZMod 2) : ℕ) : ZMod (m*2)) * (↑(m*2/2 : ℕ) : ZMod (m*2)) = _
    rw [show ZMod.val (1 : ZMod 2) = 1 by decide,
      Nat.mul_div_cancel m (by decide : 0 < 2),Nat.cast_one,one_mul]

private theorem cast_half_nsmul_zero {m : ℕ} [NeZero (m*2)] :
    (2 : ℕ) • (m : ZMod (m*2)) = 0 := by
  rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm 2 m, ZMod.natCast_self]

private theorem paired_iff_oddCrossedRPart {m : ℕ} [NeZero (m*2)]
    (C : Finset (ZMod (m*2))) (x : ZMod (m*2)) :
    x ∈ oddCrossedRPart 2 C ↔ x ∈ C ∧ x + (m : ZMod (m*2)) ∈ C := by
  rw [mem_oddCrossedRPart]
  refine and_congr_right fun hx => ⟨fun h => h _ cast_half_nsmul_zero, ?_⟩
  intro hy t ht
  rcases two_torsion_disjunction t ht with rfl | rfl
  · simpa only [add_zero] using hx
  · exact hy

private theorem even_balanced_periodic_of_prime
    {n p q : ℕ} [NeZero n] (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hq2 : q ≠ 2) (hpq : p ≠ q) (hn : n = (p*(q^2*2))*p)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B) (hcard : A.card = (q*2)*p)
    (hperiod : ∀ a ∈ A, ∀ u : ZMod n, p • u = 0 → a+u ∈ A) :
    Tiles _ A ∧ Tiles _ B := by
  subst n
  let m := p*(q^2*2)
  let : NeZero m := ⟨mul_ne_zero hp.ne_zero
    (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (by decide))⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)
  let C := A.image f
  have hA : A.Nonempty := Finset.card_pos.mp (hcard.symm ▸
    Nat.mul_pos (Nat.mul_pos hq.pos (by decide)) hp.pos)
  have hC := hA.image f
  have hAeq : A = fiberPreimage (k := p) C := eq_fiberPreimage_of_torsion_closure A hperiod
  rw [hAeq] at hcard h ⊢
  rw [card_fiberPreimage] at hcard
  have hc : C.card = q*2 := Nat.eq_of_mul_eq_mul_right hp.pos hcard
  let j : Fin p := ⟨0,hp.pos⟩
  have hj := isSpectrum_actual_periodic_slice C B hC h j
  have hd : (actualSlice B j).card = q*2 := hj.1.symm.trans hc
  have hh := common_complement_even_prime_size_with_odd_singleton hp hq hp3 hq2 hpq C hc
  obtain ⟨T,hT⟩ := common_complement_even_prime_size_with_odd_singleton hp hq hp3 hq2 hpq
    (actualSlice B j) hd
  exact tiles_periodic_spectral_pair C B hC h ⟨T,hT C (isSpectrum_swap hj)⟩ hh

/-- A native set whose non-paired part is p-periodic either has genuine
paired and unpaired points, or the whole set has a prime or a two period. -/
theorem even_balanced_prime_part_pure_or_paired_mixed {m p : ℕ} [NeZero (m*2)]
    (C : Finset (ZMod (m*2)))
    (hC : ∀ x ∈ C \ oddCrossedRPart 2 C, ∀ t : ZMod (m*2), p • t = 0 →
      x+t ∈ C \ oddCrossedRPart 2 C) :
    (∀ x ∈ C, ∀ t : ZMod (m*2), 2 • t = 0 → x+t ∈ C) ∨
    (∀ x ∈ C, ∀ t : ZMod (m*2), p • t = 0 → x+t ∈ C) ∨
    ((∃ x ∈ C, x + (m : ZMod (m*2)) ∈ C) ∧ (∃ x ∈ C, x + (m : ZMod (m*2)) ∉ C)) := by
  classical
  by_cases hpair : ∃ x ∈ C, x + (m : ZMod (m*2)) ∈ C
  · by_cases hunpair : ∃ x ∈ C, x + (m : ZMod (m*2)) ∉ C
    · exact Or.inr (Or.inr ⟨hpair, hunpair⟩)
    · left
      intro x hx t ht
      rcases two_torsion_disjunction t ht with rfl | rfl
      · simpa only [add_zero] using hx
      · by_contra h
        exact hunpair ⟨x,hx,h⟩
  · right; left
    intro x hx t ht
    have hx' : x ∈ C \ oddCrossedRPart 2 C := Finset.mem_sdiff.mpr ⟨hx, fun he =>
      hpair ⟨x,hx,((paired_iff_oddCrossedRPart C x).mp he).2⟩⟩
    exact (Finset.mem_sdiff.mp (hC x hx' t ht)).1

/-- The crossed signature needs no assumption of a mixed split.
Genuinely mixed pairs are handled by the checked crossed complement;
odd-prime periodic cases use actual prime-coindex complements. -/
theorem singleton_two_even_balanced_crossed {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : 2 < P) (hQ2 : 2 < Q)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = 2*P*Q)
    (hAtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (lower : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  have ha : A.Nonempty := Finset.card_pos.mp (hs.symm ▸
    Nat.mul_pos (Nat.mul_pos (by decide) hP.pos) hQ.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  have hAsplit := odd_crossed_P_part_periodic hP hQ Nat.prime_two hQ2 A B h hAtop hQB
  have hBsplit := odd_crossed_Q_part_periodic hP hQ Nat.prime_two hP2 A B h hBtop hPA
  rcases even_balanced_prime_part_pure_or_paired_mixed A hAsplit with ha₂ | hap | ha'
  · exact tiles_both_of_torsion_closure_of_eq (by decide : 0 < 2) rfl A B ha h ha₂
      lower.spectralTile lower.commonComplement
  · exact even_balanced_periodic_of_prime hP hQ hP2 hQ2.ne' hPQ (by ring)
      A B h (hs.trans (by ring)) hap
  rcases even_balanced_prime_part_pure_or_paired_mixed B hBsplit with hb₂ | hbq | hb'
  · exact (tiles_both_of_torsion_closure_of_eq (by decide : 0 < 2) rfl B A hb
      (isSpectrum_swap h) hb₂ lower.spectralTile lower.commonComplement).symm
  · exact (even_balanced_periodic_of_prime hQ hP hQ2 hP2.ne' hPQ.symm (by ring)
      B A (isSpectrum_swap h) (h.1.trans (hs.trans (by ring))) hbq).symm
  · exact tiles_balanced_even_crossed_mixed hP hQ hPQ hP2 hQ2 A B h hs hAtop hBtop
      hPA hQB ha'.1 ha'.2 hb'.1 hb'.2

/-- Same large-prime nonzero low modes. Only the two-periodic branch
and a genuine low-Q coset branch use named smaller-group inputs. -/
theorem singleton_two_even_balanced_same_large {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = 2*P*Q)
    (hBtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hAP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : ¬cyclotomic Q ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (lower : PeriodicDescentInputs (P^2*Q^2))
    (lowerQ : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  have hQ2 : 2 < Q := hP2.trans hPQ
  have ha : A.Nonempty := Finset.card_pos.mp (hs.symm ▸
    Nat.mul_pos (Nat.mul_pos (by decide) hP.pos) hQ.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  rcases balanced_same_missing_large_reduce hP hQ Nat.prime_two hPQ hP2.ne' hQ2.ne' hQ2
    A B h (hs.trans (by ring)) hAP hQA hQB hBtop with hp | hr | ⟨v,hv⟩
  · exact (even_balanced_periodic_of_prime hP hQ hP2 hQ2.ne' hPQ.ne (by ring)
      B A (isSpectrum_swap h) (h.1.trans (hs.trans (by ring))) hp).symm
  · exact (tiles_both_of_torsion_closure_of_eq (by decide : 0 < 2) rfl B A hb
      (isSpectrum_swap h) hr lower.spectralTile lower.commonComplement).symm
  · exact tiles_both_of_prime_index_coset _ hQ.pos (by ring) A B ha h v hv lowerQ

/-- The balanced R=2 two-top-zero signatures with a genuine nonzero
odd-prime low mode on each member. Both reciprocal crossed cases,
same-small, same-large, and two missing lows on one member are routed
explicitly. No zero at the order-two mode is needed in these signatures. -/
theorem singleton_two_even_balanced_two_top_odd_modes {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = 2*P*Q)
    (hAtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hA : (¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A))
    (hB : (¬cyclotomic P ℤ ∣ maskPolynomial B) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial B))
    (lower : PeriodicDescentInputs (P^2*Q^2))
    (lowerQ : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have hQ2 : 2 < Q := hP2.trans hPQ
  have hsizeB := h.1.trans hs
  have ha : A.Nonempty := Finset.card_pos.mp (hs.symm ▸
    Nat.mul_pos (Nat.mul_pos (by decide) hP.pos) hQ.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  rcases hA with hAP | hAQ
  · rcases hB with hBP | hBQ
    · by_cases hz : cyclotomic Q ℤ ∣ maskPolynomial B
      · exact tiles_both_balanced_same_small_missing_low hP hQ Nat.prime_two hPQ hQ2.ne' hP2
          A B h (hs.trans (by ring)) hAP hz hBtop lower
      · exact singleton_two_even_balanced_crossed hP hQ hPQ.ne hP2 hQ2
          A B h hs hAtop hBtop hAP hz lower
    · exact singleton_two_even_balanced_crossed hP hQ hPQ.ne hP2 hQ2
        A B h hs hAtop hBtop hAP hBQ lower
  · rcases hB with hBP | hBQ
    · exact (singleton_two_even_balanced_crossed hP hQ hPQ.ne hP2 hQ2
        B A (isSpectrum_swap h) hsizeB hBtop hAtop hBP hAQ lower).symm
    · by_cases hz : cyclotomic P ℤ ∣ maskPolynomial A
      · exact singleton_two_even_balanced_same_large hP hQ hPQ hP2
          A B h hs hBtop hz hAQ hBQ lower lowerQ
      · exact (tiles_both_of_top_zero_against_two_missing_square_lows hP hQ Nat.prime_two hP2
          B A hb h hBtop hz hAQ lower).symm

/-- Every balanced two-top-zero signature is tiled or has a member
with both genuinely vanishing odd-prime low modes. This statement makes
the remaining all-low cases explicit for the outer router. -/
theorem singleton_two_even_balanced_two_top_tiles_or_all_odd_lows_zero {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = 2*P*Q)
    (hAtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (lower : PeriodicDescentInputs (P^2*Q^2))
    (lowerQ : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    (Tiles _ A ∧ Tiles _ B) ∨
      (cyclotomic P ℤ ∣ maskPolynomial A) ∧ (cyclotomic Q ℤ ∣ maskPolynomial A) ∨
      (cyclotomic P ℤ ∣ maskPolynomial B) ∧ (cyclotomic Q ℤ ∣ maskPolynomial B) := by
  classical
  have hQ2 : 2 < Q := hP2.trans hPQ
  have go (C D : Finset (ZMod (P^2*Q^2*2))) (h' : IsSpectrum _ C D)
      (hc : C.card = 2*P*Q) (hCtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial C)
      (hDtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial D)
      (hcP : cyclotomic P ℤ ∣ maskPolynomial C) (hcQ : cyclotomic Q ℤ ∣ maskPolynomial C) :
      (Tiles _ C ∧ Tiles _ D) ∨
        (cyclotomic P ℤ ∣ maskPolynomial C) ∧ (cyclotomic Q ℤ ∣ maskPolynomial C) := by
    by_cases hdP : cyclotomic P ℤ ∣ maskPolynomial D
    · exact Or.inr ⟨hcP,hcQ⟩
    · exact Or.inl (tiles_both_balanced_same_small_missing_low hP hQ Nat.prime_two hPQ hQ2.ne' hP2
        D C (isSpectrum_swap h') ((h'.1.trans hc).trans (by ring)) hdP hcQ hCtop lower).symm
  by_cases hA : (cyclotomic P ℤ ∣ maskPolynomial A) ∧ (cyclotomic Q ℤ ∣ maskPolynomial A)
  · rcases go A B h hs hAtop hBtop hA.1 hA.2 with ht | hz
    · exact Or.inl ht
    · exact Or.inr (Or.inl hz)
  by_cases hB : (cyclotomic P ℤ ∣ maskPolynomial B) ∧ (cyclotomic Q ℤ ∣ maskPolynomial B)
  · rcases go B A (isSpectrum_swap h) (h.1.trans hs) hBtop hAtop hB.1 hB.2 with ht | hz
    · exact Or.inl ht.symm
    · exact Or.inr (Or.inr hz)
  · exact Or.inl (singleton_two_even_balanced_two_top_odd_modes hP hQ hPQ hP2 A B h hs
      hAtop hBtop (not_and_or.mp hA) (not_and_or.mp hB) lower lowerQ)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_balanced_prime_part_pure_or_paired_mixed
#print axioms FugledeP2Q2R.singleton_two_even_balanced_crossed
#print axioms FugledeP2Q2R.singleton_two_even_balanced_same_large
#print axioms FugledeP2Q2R.singleton_two_even_balanced_two_top_odd_modes
#print axioms FugledeP2Q2R.singleton_two_even_balanced_two_top_tiles_or_all_odd_lows_zero
