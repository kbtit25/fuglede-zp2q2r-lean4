module

public import SomlaiOneSquareEvenGeometry
public import SomlaiOneSquareReduction
public import LowPlaneClosure
public import LoneTopPeriodicClosure
public import SingletonTwoPartSizes
import all LowerPrimeSquareSingleton

/-! Close the exceptional odd `pq` size in `2p²q` and assemble an independent
formal proof of the forward implication of Somlai (Discrete Analysis 2023:5,
arXiv:1907.04398). We use the project's odd projection and parity-cell methods
rather than following the published proof's case split verbatim. -/

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- Squarefree lower input in the only needed case with a factor two.
Odd projection handles missing p or q; otherwise cardinality saturates
the whole group or the odd quotient. -/
theorem somlai_squarefree_two_periodic_descent_inputs {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) :
    PeriodicDescentInputs (p*q*2) := by
  let : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let : NeZero (p*2) := ⟨mul_ne_zero hp.ne_zero (by decide)⟩
  let : NeZero (q*2) := ⟨mul_ne_zero hq.ne_zero (by decide)⟩
  let : NeZero (p*q*2) := ⟨mul_ne_zero (NeZero.ne (p*q)) (by decide)⟩
  have hpqC := (Nat.coprime_primes hp hq).mpr hpq
  have hp2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hq2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  apply descent_inputs_of_common
  intro B hB hSB
  by_cases hpd : p ∣ B.card
  · by_cases hqd : q ∣ B.card
    · have hdiv := hpqC.mul_dvd_of_dvd_of_dvd hpd hqd
      by_cases h2d : 2 ∣ B.card
      · have hn := (hp2.mul_left hq2).mul_dvd_of_dvd_of_dvd hdiv h2d
        exact common_complement_of_card_one_or_full B (Or.inr (le_antisymm
          ((Finset.card_le_univ B).trans (ZMod.card _).le)
          (Nat.le_of_dvd (Finset.card_pos.mpr hB) hn)))
      · obtain ⟨A,h⟩ := (spectral_iff_exists_isSpectrum _ B).mp hSB
        have he : p*q*2 = (p*q)*2^1 := by simp
        have hcap := card_le_of_missing_primePower_size he Nat.prime_two B A h h2d
        exact spectral_to_common_on_saturated_projection he Nat.prime_two B
          (le_antisymm hcap (Nat.le_of_dvd (Finset.card_pos.mpr hB) hdiv)) h2d
    · exact common_of_odd_singleton_forget (m := p*2) (by ring) hq hq3
        (hpqC.symm.mul_right hq2) B hB hSB hqd
        (lower_two_distinct_primes_periodic_descent_inputs hp Nat.prime_two (by omega))
  · exact common_of_odd_singleton_forget (m := q*2) (by ring) hp hp3
      (hpqC.mul_right hp2) B hB hSB hpd
      (lower_two_distinct_primes_periodic_descent_inputs hq Nat.prime_two (by omega))

private theorem tiles_both_somlai_one_plane {p q : ℕ} [NeZero (p^2*q*2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (A B : Finset (ZMod (p^2*q*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hPlane : ¬NoCoordPlane (somlaiLowTriple p q 2 '' (↑B : Set _))) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  unfold NoCoordPlane at hPlane
  push +distrib Not at hPlane
  rcases hPlane with ⟨t,ht⟩ | ⟨t,ht⟩ | ⟨t,ht⟩
  · apply tiles_both_of_prime_index_coset _ hp.pos (show p^2*q*2 = (p*q*2)*p by ring)
      A B hA h t _ (somlai_squarefree_two_periodic_descent_inputs hp hq hpq hp3 hq3).spectralTile
    · exact dvd_trans (dvd_trans (dvd_pow_self p (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _)
    · exact fun b hb => (ht _).resolve_left (fun hn => hn ⟨b,hb,rfl⟩)
  · apply tiles_both_of_prime_index_coset _ hq.pos (show p^2*q*2 = (p^2*2)*q by ring)
      A B hA h t _ (lower_prime_square_singleton_periodic_descent_inputs hp Nat.prime_two
        (by omega)).spectralTile
    · exact (Nat.dvd_mul_left q (p^2)).trans (Nat.dvd_mul_right _ _)
    · exact fun b hb => (ht _).resolve_left (fun hn => hn ⟨b,hb,rfl⟩)
  · exact tiles_both_of_prime_index_coset (Nat.dvd_mul_left _ _) (by decide) rfl A B hA h t
      (fun b hb => (ht _).resolve_left (fun hn => hn ⟨b,hb,rfl⟩))
      (lower_prime_square_singleton_periodic_descent_inputs hp hq hpq).spectralTile

/-- Either actual pure period yields the required smaller tilings.
A complementary two-direction split cannot have both parts positive:
each would already have cardinality at least pq. -/
theorem tiles_both_somlai_odd_balanced₂ {p q : ℕ} [NeZero (p^2*q*2)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (A B : Finset (ZMod (p^2*q*2))) (h : IsSpectrum _ A B)
    (hcard : A.card = p*q) : Tiles _ A ∧ Tiles _ B := by
  have ha : A.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.mul_pos hp.pos hq.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  by_cases hNA : NoCoordPlane (somlaiLowTriple p q 2 '' (↑A : Set _))
  · by_cases hNB : NoCoordPlane (somlaiLowTriple p q 2 '' (↑B : Set _))
    · have hOdd : ¬2 ∣ A.card := by
        rw [hcard]
        exact Nat.prime_two.coprime_iff_not_dvd.mp
          (((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
            ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)))
      have hT := (somlai_odd_both_top_zero_of_nonplanar hp hq (by omega) (by omega)
        A B h hOdd hNA hNB).1
      obtain ⟨D,E,hDE,hu,hD,hE⟩ := somlai_odd_top_zero_periodic_split hp hq
        (by omega) (by omega) B A (isSpectrum_swap h)
        (Nat.not_even_iff_odd.mp (fun he => hOdd (h.1 ▸ even_iff_two_dvd.mp he))) hT
      have hpD : p ∣ p^2*q*2 := ⟨p*q*2,by ring⟩
      have hqD : q ∣ p^2*q*2 := ⟨p^2*2,by ring⟩
      by_cases hDn : D.Nonempty
      · have hEn : ¬E.Nonempty := by
          intro he
          obtain ⟨hd',he'⟩ := both_prime_parts_dvd_of_periodic_split hp hq hpq hpD hqD
            B A D E (isSpectrum_swap h) hDn he hDE hu hD hE
          have hleD := Nat.le_of_dvd (Finset.card_pos.mpr hDn) hd'
          have hleE := Nat.le_of_dvd (Finset.card_pos.mpr he) he'
          have heq := Finset.card_union_of_disjoint hDE
          rw [hu,hcard] at heq
          have := Nat.mul_pos hp.pos hq.pos
          omega
        have hEq : D = A := by simpa [Finset.not_nonempty_iff_eq_empty.mp hEn] using hu
        let pack := somlai_squarefree_two_periodic_descent_inputs hp hq hpq hp3 hq3
        exact tiles_both_of_torsion_closure_of_eq hp.pos (show p^2*q*2 = (p*q*2)*p by ring)
          A B ha h (hEq ▸ hD) pack.spectralTile pack.commonComplement
      · have hEq : E = A := by simpa [Finset.not_nonempty_iff_eq_empty.mp hDn] using hu
        let pack := lower_prime_square_singleton_periodic_descent_inputs hp Nat.prime_two (by omega)
        exact tiles_both_of_torsion_closure_of_eq hq.pos (show p^2*q*2 = (p^2*2)*q by ring)
          A B ha h (hEq ▸ hE) pack.spectralTile pack.commonComplement
    · exact tiles_both_somlai_one_plane hp hq hpq hp3 hq3 A B ha h hNB
  · exact (tiles_both_somlai_one_plane hp hq hpq hp3 hq3 B A hb (isSpectrum_swap h) hNA).symm

private theorem tiles_somlai_balanced_reordered {p q n : ℕ} [NeZero n]
    (hn : n = p^2*q*2)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (A : Finset (ZMod n)) (h : Spectral _ A) (hcard : A.card = p*q) : Tiles _ A := by
  subst n
  obtain ⟨B,hB⟩ := (spectral_iff_exists_isSpectrum _ A).mp h
  exact (tiles_both_somlai_odd_balanced₂ hp hq hpq hp3 hq3 A B hB hcard).1

/-- Somlai's spectral-to-tiling theorem, for all distinct primes and no
unproved mathematical inputs. -/
theorem tiles_of_spectral_one_square_three_primes {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (A : Finset (ZMod (p^2*q*r))) (hA : A.Nonempty) (h : Spectral _ A) : Tiles _ A := by
  let : NeZero (p^2*q*r) := ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    hq.ne_zero) hr.ne_zero⟩
  rcases somlai_one_square_spectral_tiles_or_odd_balanced_two hp hq hr hpq hpr hqr A hA h with
    hT | ⟨he,hcard⟩ | ⟨he,hcard⟩
  · exact hT
  · exact tiles_somlai_balanced_reordered (by rw [he]; ring) hp hr hpr
      (by have := hp.two_le; omega) (by have := hr.two_le; omega) A h hcard
  · exact tiles_somlai_balanced_reordered (by rw [he]) hp hq hpq
      (by have := hp.two_le; omega) (by have := hq.two_le; omega) A h hcard

end FugledeP2Q2R

#print axioms FugledeP2Q2R.somlai_squarefree_two_periodic_descent_inputs
#print axioms FugledeP2Q2R.tiles_both_somlai_odd_balanced₂
#print axioms FugledeP2Q2R.tiles_of_spectral_one_square_three_primes
