module
public import SingletonTwoPrimePeriodic
public import CofactorPrimeTiling

public section
namespace FugledeP2Q2R

/-- If the unsquared prime's period is present at size s²t, the
quotient has size s². Its odd singleton can be removed, and the
remaining cofactor projection is saturated. -/
theorem common_complement_size_square_with_odd_singleton {s t : ℕ}
    [NeZero (t*(s^2*2))]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hsodd : ¬2 ∣ s)
    (ht3 : 3 ≤ t) (hst : s ≠ t)
    (B : Finset (ZMod (t*(s^2*2)))) (hb : B.card = s^2) :
    ∃ T : Finset (ZMod (t*(s^2*2))), ∀ A : Finset (ZMod (t*(s^2*2))),
      IsSpectrum _ A B → ∀ x : ZMod (t*(s^2*2)),
      ∃! z : ZMod (t*(s^2*2)) × ZMod (t*(s^2*2)),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let : NeZero t := ⟨ht.ne_zero⟩
  let : NeZero (s^2) := ⟨pow_ne_zero _ hs.ne_zero⟩
  let : NeZero (s^2*2) := ⟨mul_ne_zero (NeZero.ne (s^2)) (by decide)⟩
  let f := ZMod.castHom (Nat.dvd_mul_left (s^2*2) t) (ZMod (s^2*2))
  have hc0 := (Nat.coprime_primes ht hs).mpr hst.symm
  have hc : t.Coprime (s^2*2) := (hc0.pow_right 2).mul_right
    ((Nat.coprime_primes ht Nat.prime_two).mpr (by omega))
  have project (A) (h : IsSpectrum _ A B) :
      Set.InjOn f (↑A : Set _) ∧ Set.InjOn f (↑B : Set _) ∧
        IsSpectrum _ (A.image f) (B.image f) := by
    have ha := h.1.symm.trans hb
    have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ pow_pos hs.pos 2)
    have hn : ¬t ∣ A.card := fun hd =>
      ht.coprime_iff_not_dvd.mp (hc0.pow_right 2) (ha ▸ hd)
    exact odd_singleton_spectral_projection ht ht3 hc A B hA h hn
  by_cases hi : Set.InjOn f (↑B : Set _)
  · have hBp : (B.image f).card = s^2 := (Finset.card_image_of_injOn hi).trans hb
    have hodd' : ¬ 2 ∣ (B.image f).card := hBp.symm ▸ (fun hd : 2 ∣ s^2 =>
      hsodd (Nat.prime_two.dvd_of_dvd_pow hd))
    obtain ⟨T,hT⟩ := common_complement_saturated_primePower_projection
      (e := 1) Nat.prime_two (B.image f) hBp hodd'
    refine ⟨Finset.univ.filter (fun a => f a ∈ T),?_⟩
    intro A h
    obtain ⟨hAi,_,hproj⟩ := project A h
    exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A T hAi (hT _ hproj)
  · refine ⟨∅,?_⟩
    intro A h
    exact (hi (project A h).2.1).elim

theorem tiles_both_single_square_size_of_t_period {s t : ℕ}
    [NeZero (s^2*t^2*2)]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hsodd : ¬2 ∣ s)
    (ht3 : 3 ≤ t) (hst : s ≠ t)
    (A B : Finset (ZMod (s^2*t^2*2))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hcard : A.card = s^2*t)
    (hperiod : ∀ a ∈ A, ∀ u : ZMod (s^2*t^2*2), t • u = 0 → a+u ∈ A) :
    Tiles _ A ∧ Tiles _ B := by
  generalize hN : s^2*t^2*2 = N at *
  have hn : N = (t*(s^2*2))*t := hN.symm.trans (by ring)
  clear hN
  subst N
  let m := t*(s^2*2)
  let : NeZero m := ⟨mul_ne_zero ht.ne_zero (mul_ne_zero (pow_ne_zero _ hs.ne_zero) (by decide))⟩
  let : NeZero t := ⟨ht.ne_zero⟩
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m t) (ZMod m))
  have hC := hA.image (ZMod.castHom (Nat.dvd_mul_right m t) (ZMod m))
  have hAeq : A = fiberPreimage (k := t) C := eq_fiberPreimage_of_torsion_closure A hperiod
  rw [hAeq] at hcard h ⊢
  rw [card_fiberPreimage] at hcard
  have hc : C.card = s^2 := Nat.eq_of_mul_eq_mul_right ht.pos hcard
  let j : Fin t := ⟨0,ht.pos⟩
  have hj := isSpectrum_actual_periodic_slice C B hC h j
  have hd : (actualSlice B j).card = s^2 := hj.1.symm.trans hc
  have hh := common_complement_size_square_with_odd_singleton hs ht hsodd ht3 hst C hc
  obtain ⟨T,hT⟩ := common_complement_size_square_with_odd_singleton hs ht hsodd ht3 hst
    (actualSlice B j) hd
  exact tiles_periodic_spectral_pair C B hC h ⟨T,hT C (isSpectrum_swap hj)⟩ hh

end FugledeP2Q2R

#print axioms FugledeP2Q2R.common_complement_size_square_with_odd_singleton
#print axioms FugledeP2Q2R.tiles_both_single_square_size_of_t_period
