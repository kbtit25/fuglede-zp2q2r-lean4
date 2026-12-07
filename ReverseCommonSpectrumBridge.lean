module
public import TilingSubgroup
public import EvenBothSingletonZero
import all EvenBothSingletonZero

public section
open scoped BigOperators
namespace FugledeP2Q2R

private theorem cast_scaledDigits_snd {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m*k)]
    (a : ZMod (m*k)) :
    ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) a =
      (((scaledDigits m k a).2).val : ZMod k) := by
  change ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) a = (a.val % k : ℕ)
  conv_lhs => rw [← ZMod.natCast_zmod_val a,map_natCast]
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]

/-- Converse to restricting a full fiber spectrum: a common spectrum
in every translated coset lifts by taking all frequency fibers. -/
theorem spectral_of_common_actual_slice_spectrum {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)]
    (A : Finset (ZMod (m*k))) (C : Finset (ZMod m))
    (h : ∀ j : Fin k, IsSpectrum m (actualSlice A j) C) :
    Spectral (m*k) A := by
  classical
  let e := scaledDigits m k
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  let g := ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k)
  have hp (b : ZMod (m*k)) (hb : b ∈ fiberPreimage (k := k) C) :
      b + (m : ℕ) ∈ fiberPreimage (k := k) C := by
    rw [fiberPreimage_eq_filter] at hb ⊢
    have hm : f b ∈ C := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change f (b+(m : ℕ)) ∈ C
      rwa [map_add,map_natCast,ZMod.natCast_self,add_zero]⟩
  refine ⟨fiberPreimage (k := k) C,isSpectrum_swap ⟨?_,?_⟩⟩
  · rw [card_fiberPreimage, ← sum_card_actualSlice A]
    simp only [← (h _).1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact Nat.mul_comm _ _
  · intro a ha b hb hab
    by_cases he : (e a).2 = (e b).2
    · let j := (e a).2
      let x := (e a).1
      let y := (e b).1
      have hEa : e.symm (x,j) = a := e.symm_apply_apply _
      have hEb : e.symm (y,j) = b := by
        have ha : (y,j) = e b := Prod.ext rfl he
        rw [ha,e.symm_apply_apply]
      have hxy : x ≠ y := fun hxy => hab (e.injective (Prod.ext hxy he))
      have had : a-b = scaledPoint m k (x-y) := by
        conv_lhs => rw [← hEa,← hEb]
        change scaledPoint m k x + j.val - (scaledPoint m k y + j.val) = _
        rw [add_sub_add_right_eq_sub,scaledPoint_sub]
      have hx : x ∈ actualSlice A j := (mem_actualSlice_iff A x j).mpr (hEa.symm ▸ ha)
      have hy : y ∈ actualSlice A j := (mem_actualSlice_iff A y j).mpr (hEb.symm ▸ hb)
      rw [had,sum_character_fiberPreimage,(isSpectrum_swap (h j)).2 x hx y hy hxy,mul_zero]
    · have hn : g (a-b) ≠ 0 := by
        rw [map_sub,sub_ne_zero]
        intro hh
        apply he
        have hcast : (((e a).2).val : ZMod k) = (((e b).2).val : ZMod k) :=
          (cast_scaledDigits_snd a).symm.trans (hh.trans (cast_scaledDigits_snd b))
        apply Fin.ext
        exact (ZMod.val_natCast_of_lt (e a).2.isLt).symm.trans
          ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt (e b).2.isLt))
      have hz := character_sum_eq_zero_of_period (fiberPreimage (k := k) C)
        ((m : ℕ) : ZMod (m*k)) (a-b) hp (nontrivial_cofactor_phase rfl (Nat.dvd_mul_left k m) _ hn)
      simpa only [character_eq_stdAddChar,mul_comm (a-b)] using hz

/-- An injective projection to the quotient lifts its spectrum via
the natural annihilator subgroup of characters. -/
theorem spectral_of_injective_projection_spectral {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)]
    (A : Finset (ZMod (m*k)))
    (hinj : Set.InjOn (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)) (↑A : Set _))
    (hs : Spectral m (A.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)))) :
    Spectral (m*k) A := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  obtain ⟨C,hC⟩ := hs
  refine ⟨C.image (scaledPoint m k),⟨?_,?_⟩⟩
  · rw [Finset.card_image_of_injOn scaledPoint_injective.injOn,hC.1,
      Finset.card_image_of_injOn hinj]
  · intro b hb c hc hbc
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hc
    rw [← scaledPoint_sub]
    have hh (x : ZMod (m*k)) : character (m*k) x (scaledPoint m k (b'-c')) =
        character m (f x) (b'-c') := by
      calc
        _ = character (m*k) (scaledPoint m k (b'-c')) x := by
          simp only [character_eq_stdAddChar,mul_comm]
        _ = character m (b'-c') (f x) := character_scaledPoint ..
        _ = _ := by simp only [character_eq_stdAddChar,mul_comm]
    simp_rw [hh]
    have heq : (∑ x ∈ A.image f, character m x (b' - c')) =
        ∑ x ∈ A, character m (f x) (b' - c') := by
      apply Finset.sum_image
      exact hinj
    rw [← heq]
    exact hC.2 b' hb' c' hc' (fun he => hbc (congrArg (scaledPoint m k) he))

/-- This route to the reverse theorem does not mention T2: it needs a
common spectrum for all tiling partners of a fixed tile in the proper subgroup. -/
@[expose] def CommonSpectrumForTilePartners (m : ℕ) : Prop :=
  ∀ T : Finset (ZMod m), Tiles m T →
    ∃ C : Finset (ZMod m), ∀ S : Finset (ZMod m),
      (∀ x : ZMod m, ∃! p : ZMod m × ZMod m, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2=x) →
      IsSpectrum m S C

theorem spectral_of_tile_from_common_spectra {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)]
    (hk : Nat.Prime k) (hcop : m.Coprime k)
    (A : Finset (ZMod (m*k))) (hA : Tiles (m*k) A)
    (hCommon : CommonSpectrumForTilePartners m) :
    Spectral (m*k) A := by
  classical
  obtain ⟨B,hB⟩ := hA
  have hp : ¬ k^2 ∣ m*k := by
    rw [pow_two,mul_comm m k]
    exact fun hh => (hk.coprime_iff_not_dvd.mp hcop.symm) (Nat.dvd_of_mul_dvd_mul_left hk.pos hh)
  have hns := singleton_prime_not_shared A B hB hp
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  let j : Fin k := ⟨0,hk.pos⟩
  by_cases ha : k ∣ A.card
  · have hb : ¬ k ∣ B.card := fun hh => hns ⟨ha,hh⟩
    obtain ⟨_,ht⟩ := coprime_prime_subgroup_tiling hk B A hb (unique_add_comm A B hB)
    obtain ⟨C,hC⟩ := hCommon (B.image f) ⟨actualSlice A j,ht j⟩
    exact spectral_of_common_actual_slice_spectrum A C (fun l =>
      hC _ (unique_add_comm (B.image f) (actualSlice A l) (ht l)))
  · obtain ⟨hi,ht⟩ := coprime_prime_subgroup_tiling hk A B ha hB
    obtain ⟨C,hC⟩ := hCommon (actualSlice B j)
      ⟨A.image f,unique_add_comm (A.image f) (actualSlice B j) (ht j)⟩
    exact spectral_of_injective_projection_spectral A hi ⟨C,hC _ (ht j)⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.spectral_of_common_actual_slice_spectrum
#print axioms FugledeP2Q2R.spectral_of_injective_projection_spectral
#print axioms FugledeP2Q2R.spectral_of_tile_from_common_spectra
