module
public import SingletonTwoSingleSquareTrace
public import SingletonTwoSplitCellCap
public import SingletonTwoUniformLowGrid
public import SingletonTwoSingleSquareRouter

public section
open Polynomial
namespace FugledeP2Q2R

private theorem full_t_anchor_cell_of_cell_s_divisibility {s t : ℕ}
    [NeZero (s^2*t^2*2)]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (hs2 : 2 < s) (ht2 : 2 < t)
    (A B D E : Finset (ZMod (s^2*t^2*2))) (h : IsSpectrum _ A B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hsn : s ∣ s^2*t^2*2) (htn : t ∣ s^2*t^2*2)
    (hDE : Disjoint D E) (hu : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ w : ZMod (s^2*t^2*2), s • w = 0 → b + w ∈ D)
    (hEq : ∀ b ∈ E, ∀ w : ZMod (s^2*t^2*2), t • w = 0 → b + w ∈ E)
    (z : ZMod (s^2*t^2*2)) (hz : z ∈ E)
    (hdiv : s ∣ (singletonTwoNativeCell hsn htn B z).card) :
    (singletonTwoNativeCell hsn htn B z).card = s*t := by
  classical
  let fs := ZMod.castHom hsn (ZMod s)
  let ft := ZMod.castHom htn (ZMod t)
  let C := singletonTwoNativeCell hsn htn B z
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hE : E ⊆ B := hu ▸ Finset.subset_union_right
  have htn2 : t^2 ∣ s^2*t^2*2 := ⟨s^2*2,by ring⟩
  have htd : t ∣ C.card := by
    apply single_square_joint_cell_dvd_of_t_line hs ht hst hsn htn htn2 B (fs z) (ft z)
    intro x hx hxs hxt w hw
    have hu' : x ∈ D ∪ E := hu.symm ▸ hx
    rcases Finset.mem_union.mp hu' with hxD | hxE
    · exact (singleton_two_native_cell_homogeneous_of_split hs ht hst hs2.ne' ht2.ne'
        hsn htn A B D E h hA2 hD hE hDE hDp hEq hxD hz hxs.symm hxt.symm).elim
    · exact hE (hEq x hxE w hw)
  have hstdiv := ((Nat.coprime_primes hs ht).mpr hst).mul_dvd_of_dvd_of_dvd hdiv htd
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨z,
    (mem_singletonTwoNativeCell hsn htn B z z).mpr ⟨hE hz,rfl,rfl⟩⟩
  exact le_antisymm
    (singleton_two_native_cell_cap_and_full hs ht hst hs2.ne' ht2.ne' hsn htn A B h hA2 z).1
    (Nat.le_of_dvd hpos hstdiv)

theorem singleton_two_single_square_not_both_mixed {s t : ℕ}
    [NeZero (s^2*t^2*2)]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (hs2 : 2 < s) (ht2 : 2 < t)
    (A B : Finset (ZMod (s^2*t^2*2))) (h : IsSpectrum _ A B)
    (ha : A.card = s^2*t) (ho : Odd A.card)
    (hmA : MixedPrimeParts s t A) (hmB : MixedPrimeParts s t B) : False := by
  let : NeZero s := ⟨hs.ne_zero⟩
  let : NeZero t := ⟨ht.ne_zero⟩
  have hsn : s ∣ s^2*t^2*2 := ⟨s*t^2*2,by ring⟩
  have htn : t ∣ s^2*t^2*2 := ⟨s^2*t*2,by ring⟩
  have hstn : s*t ∣ s^2*t^2*2 := ⟨s*t*2,by ring⟩
  obtain ⟨D,E,hD,hE,hDE,hDEu,hDp,hEq⟩ := hmB
  obtain ⟨U,V,hU,hV,hUV,hUVu,hUp,hVq⟩ := hmA
  have ha' : A.card = (s*t)*s := ha.trans (by ring)
  have hb' : B.card = (s*t)*s := h.1.trans ha'
  have hon : ¬2 ∣ A.card := fun hd => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A := fun hz => hon
    (prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two A (by simpa using hz))
  have hB2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial B := fun hz => hon (h.1 ▸
    prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two B (by simpa using hz))
  obtain ⟨hAs,hAt,hAd⟩ := single_square_size_mixed_split_cell_dvd hs ht hst hsn htn
    A B D E h ha' hD hE hDE hDEu hDp hEq
  obtain ⟨_,_,hBd⟩ := single_square_size_mixed_split_cell_dvd hs ht hst hsn htn
    B A U V (isSpectrum_swap h) hb' hU hV hUV hUVu hUp hVq
  obtain ⟨b,hb⟩ := hE
  have hfullB := full_t_anchor_cell_of_cell_s_divisibility hs ht hst hs2 ht2
    A B D E h hA2 hsn htn hDE hDEu hDp hEq b hb (hBd _ _)
  have hArow := singleton_two_full_native_cell_forces_PQ_mode hs ht hst hs2 ht2 hsn htn A B h hA2 b hfullB
  obtain ⟨a,hau⟩ := hV
  have hfullA := full_t_anchor_cell_of_cell_s_divisibility hs ht hst hs2 ht2
    B A U V (isSpectrum_swap h) hB2 hsn htn hUV hUVu hUp hVq a hau (hAd _ _)
  have hcardA : (singletonTwoNativeCell hsn htn A a).card = s :=
    card_joint_prime_residue_filter_eq_of_square_card hs ht hst hstn hsn htn
      A ha hAs hAt hArow _ _
  have he : s*t = s := hfullA.symm.trans hcardA
  have hgt : s*1 < s*t := Nat.mul_lt_mul_of_pos_left ht.one_lt hs.pos
  rw [he,mul_one] at hgt
  exact Nat.lt_irrefl _ hgt
/-- The full single-square odd-size case when both primitive modes
vanish. Only the s-periodic quotient still uses a lower tiling package. -/
theorem tiles_both_singleton_two_single_square_both_tops {s t : ℕ}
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
    Tiles _ A ∧ Tiles _ B := by
  rcases singleton_two_single_square_tiles_or_both_mixed hs ht hs2 ht2 hst A B h ha ho
    hAtop hBtop hlower hcommon with hT | hm
  · exact hT
  · exact (singleton_two_single_square_not_both_mixed hs ht hst hs2 ht2 A B h ha ho hm.1 hm.2).elim

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_single_square_not_both_mixed
#print axioms FugledeP2Q2R.tiles_both_singleton_two_single_square_both_tops
