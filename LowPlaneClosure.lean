module

public import BothTopClosed
public import CosetTilingBoth

public section

namespace FugledeP2Q2R

open Polynomial Fuglede.Zp2q2r

theorem tiles_both_of_prime_index_coset {n k m : ℕ} [NeZero n]
    (hkn : k ∣ n) (hk : 0 < k) (hn : n = m * k)
    (A B : Finset (ZMod n)) (hA : A.Nonempty) (h : IsSpectrum n A B)
    (t : ZMod k) (hB : ∀ b ∈ B, ZMod.castHom hkn (ZMod k) b = t)
    (hlower : ∀ S : Finset (ZMod m), S.Nonempty → Spectral m S → Tiles m S) :
    Tiles n A ∧ Tiles n B := by
  subst n
  let : NeZero m := ⟨fun hm => (NeZero.ne (m*k)) (by simp [hm])⟩
  let : NeZero k := ⟨hk.ne'⟩
  exact tiles_both_of_const_spectrum_reduction A B hA h t hB hlower

theorem tiles_both_of_one_low_plane {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hA : A.Nonempty)
    (h : IsSpectrum _ A B)
    (hPlane : ¬NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hPsmall : ∀ S : Finset (ZMod (P * Q ^ 2 * R)),
      S.Nonempty → Spectral _ S → Tiles _ S)
    (hQsmall : ∀ S : Finset (ZMod (P ^ 2 * Q * R)),
      S.Nonempty → Spectral _ S → Tiles _ S)
    (hRsmall : ∀ S : Finset (ZMod (P ^ 2 * Q ^ 2)),
      S.Nonempty → Spectral _ S → Tiles _ S) :
    Tiles (P ^ 2 * Q ^ 2 * R) A ∧ Tiles (P ^ 2 * Q ^ 2 * R) B := by
  classical
  unfold NoCoordPlane at hPlane
  push +distrib Not at hPlane
  rcases hPlane with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · apply tiles_both_of_prime_index_coset _ hP.pos
      (show P ^ 2 * Q ^ 2 * R = (P * Q ^ 2 * R) * P by ring)
      A B hA h t _ hPsmall
    · exact dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _)
    · exact fun b hb => (ht _).resolve_left (fun hn => hn ⟨b, hb, rfl⟩)
  · apply tiles_both_of_prime_index_coset _ hQ.pos
      (show P ^ 2 * Q ^ 2 * R = (P ^ 2 * Q * R) * Q by ring)
      A B hA h t _ hQsmall
    · exact dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _)
    · exact fun b hb => (ht _).resolve_left (fun hn => hn ⟨b, hb, rfl⟩)
  · exact tiles_both_of_prime_index_coset (Nat.dvd_mul_left _ _) hR.pos rfl A B hA h t
      (fun b hb => (ht _).resolve_left (fun hn => hn ⟨b, hb, rfl⟩)) hRsmall

/-- Assemble the verified lower-coset and missing-mode reductions. The final
argument is only needed for pairs with no such coset and a primitive zero. -/
theorem spectrum_to_tile_of_full_mode_case {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPsmall : ∀ S : Finset (ZMod (P * Q ^ 2 * R)),
      S.Nonempty → Spectral _ S → Tiles _ S)
    (hQsmall : ∀ S : Finset (ZMod (P ^ 2 * Q * R)),
      S.Nonempty → Spectral _ S → Tiles _ S)
    (hRsmall : ∀ S : Finset (ZMod (P ^ 2 * Q ^ 2)),
      S.Nonempty → Spectral _ S → Tiles _ S)
    (hFull : ∀ (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))),
      A.Nonempty → IsSpectrum _ A B →
      NoCoordPlane (lowTriple P Q R '' (↑A : Set _)) →
      NoCoordPlane (lowTriple P Q R '' (↑B : Set _)) →
      (cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A ∨
        cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B) →
      Tiles (P ^ 2 * Q ^ 2 * R) A)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hA : A.Nonempty)
    (h : Spectral _ A) : Tiles (P ^ 2 * Q ^ 2 * R) A := by
  classical
  obtain ⟨B,hB⟩ := h
  have hBne : B.Nonempty := Finset.card_pos.mp (hB.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hPlaneA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _))
  · by_cases hPlaneB : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))
    · have hmode := full_mode_or_low_plane hP hQ hR hPQ hPR hQR A B hB hA
      apply hFull A B hA hB hPlaneA hPlaneB
      rcases hmode with htopA | htopB | hnoA | hnoB
      · exact Or.inl htopA
      · exact Or.inr htopB
      · exact (hnoA hPlaneA).elim
      · exact (hnoB hPlaneB).elim
    · exact (tiles_both_of_one_low_plane hP hQ hR A B hA hB hPlaneB
        hPsmall hQsmall hRsmall).1
  · exact (tiles_both_of_one_low_plane hP hQ hR B A hBne (isSpectrum_swap hB)
      hPlaneA hPsmall hQsmall hRsmall).2

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_of_one_low_plane

#print axioms FugledeP2Q2R.spectrum_to_tile_of_full_mode_case
