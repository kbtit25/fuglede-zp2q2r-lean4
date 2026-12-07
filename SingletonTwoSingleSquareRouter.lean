module
public import SingletonTwoSingleSquarePeriod
public import SingletonTwoPeriodicSplit
public import LoneTopPeriodicClosure

public section
open Polynomial
namespace FugledeP2Q2R

abbrev MixedPrimeParts {n : ℕ} (s t : ℕ) (B : Finset (ZMod n)) : Prop :=
  ∃ D E : Finset (ZMod n), D.Nonempty ∧ E.Nonempty ∧ Disjoint D E ∧ D ∪ E = B ∧
    (∀ b ∈ D, ∀ w : ZMod n, s • w = 0 → b+w ∈ D) ∧
    (∀ b ∈ E, ∀ w : ZMod n, t • w = 0 → b+w ∈ E)

/-- Separate the purely periodic reductions from genuinely mixed
native line decompositions in the single-square odd cardinality. -/
theorem singleton_two_single_square_tiles_or_both_mixed {s t : ℕ}
    [NeZero (s^2*t^2*2)]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hs2 : 2 < s) (ht2 : 2 < t) (hst : s ≠ t)
    (A B : Finset (ZMod (s^2*t^2*2))) (h : IsSpectrum _ A B)
    (ha : A.card = s^2*t) (ho : Odd A.card)
    (hAtop : cyclotomic (s^2*t^2*2) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (s^2*t^2*2) ℤ ∣ maskPolynomial B)
    (hlower : ∀ C : Finset (ZMod (s*t^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hcommon : ∀ C : Finset (ZMod (s*t^2*2)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (s*t^2*2)), ∀ S : Finset (ZMod (s*t^2*2)), IsSpectrum _ S C →
        ∀ x : ZMod (s*t^2*2), ∃! p : ZMod (s*t^2*2) × ZMod (s*t^2*2),
          p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2=x) :
    (Tiles _ A ∧ Tiles _ B) ∨ (MixedPrimeParts s t A ∧ MixedPrimeParts s t B) := by
  have hb : B.card = s^2*t := h.1.trans ha
  have hsodd : ¬2 ∣ s := fun hd => hs2.ne ((Nat.dvd_prime hs).mp hd |>.resolve_left (by decide))
  have one (C D : Finset (ZMod (s^2*t^2*2))) (hCD : IsSpectrum _ C D)
      (hc : C.card = s^2*t) (hoD : Odd D.card)
      (hTop : cyclotomic (s^2*t^2*2) ℤ ∣ maskPolynomial C) :
      (Tiles _ C ∧ Tiles _ D) ∨ MixedPrimeParts s t C := by
    classical
    have hCn : C.Nonempty := Finset.card_pos.mp (hc.symm ▸ Nat.mul_pos (pow_pos hs.pos 2) ht.pos)
    obtain ⟨F,G,hFG,hu,hF,hG⟩ :=
      singleton_two_odd_top_zero_periodic_split hs ht hs2 ht2 D C (isSpectrum_swap hCD) hoD hTop
    by_cases hf : F.Nonempty
    · by_cases hg : G.Nonempty
      · exact Or.inr ⟨F,G,hf,hg,hFG,hu,hF,hG⟩
      · have he : F = C := by rwa [Finset.not_nonempty_iff_eq_empty.mp hg,Finset.union_empty] at hu
        exact Or.inl (tiles_both_of_torsion_closure_of_eq hs.pos
          (show s^2*t^2*2 = (s*t^2*2)*s by ring) C D hCn hCD (he ▸ hF) hlower hcommon)
    · have he : G = C := by rwa [Finset.not_nonempty_iff_eq_empty.mp hf,Finset.empty_union] at hu
      exact Or.inl (tiles_both_single_square_size_of_t_period hs ht hsodd ht2 hst C D hCn hCD hc
        (he ▸ hG))
  rcases one A B h ha (h.1.symm ▸ ho) hAtop with hta | hma
  · exact Or.inl hta
  rcases one B A (isSpectrum_swap h) hb ho hBtop with htb | hmb
  · exact Or.inl htb.symm
  · exact Or.inr ⟨hma,hmb⟩
end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_single_square_tiles_or_both_mixed
