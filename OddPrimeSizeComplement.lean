module
public import OddPrimeSizePair
public import PeriodicSlices
public import LiangBridge

public section
namespace FugledeP2Q2R

private theorem univ_add_singleton {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (b x : G) :
    ∃! z : G × G, z.1 ∈ (Finset.univ : Finset G) ∧
      z.2 ∈ ({b} : Finset G) ∧ z.1+z.2=x := by
  refine ⟨(x-b,b),by simp,?_⟩
  rintro ⟨u,v⟩ ⟨_,hv,hs⟩
  change u+v=x at hs
  have h : v = b := Finset.mem_singleton.mp hv
  subst v
  exact Prod.ext (eq_sub_of_add_eq hs) rfl

private theorem constant_low_fiber_common {p : ℕ} [NeZero p] [NeZero (p*p)] :
    ∃ T : Finset (ZMod (p*p)), ∀ D : Finset (ZMod (p*p)), D.card = p →
      (∃ b : ZMod p, ∀ a ∈ D, ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) a = b) →
      ∀ x : ZMod (p*p), ∃! z : ZMod (p*p) × ZMod (p*p),
        z.1 ∈ D ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
  let l := fun b : ZMod p => (cyclicDigits p p).symm (b,(0 : Fin p))
  let T := Finset.univ.image l
  have hfl (b : ZMod p) : f (l b) = b := by
    change ZMod.castHom _ _ ((cyclicDigits p p).symm (b,(0 : Fin p))) = b
    rw [← cyclicDigits_fst]
    exact congrArg Prod.fst ((cyclicDigits p p).apply_symm_apply (b,(0 : Fin p)))
  have himg : T.image f = Finset.univ := by
    ext b
    simp only [Finset.mem_univ,iff_true]
    exact Finset.mem_image.mpr ⟨l b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,hfl b⟩
  have hi : Set.InjOn f (↑T : Set _) := Finset.injOn_of_card_image_eq (by
    rw [himg]
    apply le_antisymm
    · calc
        Finset.univ.card = (T.image f).card := congrArg Finset.card himg.symm
        _ ≤ T.card := Finset.card_image_le
    · exact Finset.card_image_le)
  refine ⟨T,?_⟩
  rintro D hd ⟨b,hb⟩
  have hsub : D ⊆ fiberPreimage (k := p) ({b} : Finset (ZMod p)) := by
    intro a ha
    rw [fiberPreimage_eq_filter]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_singleton.mpr (hb a ha)⟩
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_fiberPreimage,Finset.card_singleton,one_mul,hd])
  have h0 : ∀ x : ZMod p, ∃! z : ZMod p × ZMod p,
      z.1 ∈ T.image f ∧ z.2 ∈ ({b} : Finset (ZMod p)) ∧ z.1+z.2=x := by
    rw [himg]; exact univ_add_singleton b
  apply unique_add_comm T D
  rw [he,fiberPreimage_eq_filter]
  exact unique_add_with_preimage_of_injOn f.toAddMonoidHom T {b} hi h0

/-- At size p, every partner of the same spectrum in Z/(2p²)
has one common complement determined by the spectrum's low digits. -/
theorem common_complement_prime_size_double_square {p : ℕ} [NeZero (p^2*2)]
    (hp : Nat.Prime p) (hodd : ¬2 ∣ p)
    (B : Finset (ZMod (p^2*2))) (hb : B.card = p) :
    ∃ T : Finset (ZMod (p^2*2)), ∀ A : Finset (ZMod (p^2*2)), IsSpectrum _ A B →
      ∀ x : ZMod (p^2*2), ∃! z : ZMod (p^2*2) × ZMod (p^2*2),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let f := ZMod.castHom (show p*p ∣ p^2*2 by rw [pow_two]; exact Nat.dvd_mul_right _ _) (ZMod (p*p))
  let g := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
  let h0 := ZMod.castHom (show p ∣ p^2*2 from ⟨p*2,by ring⟩) (ZMod p)
  have hv (a : ZMod (p^2*2)) : (h0 a).val = a.val % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    simp only [h0,map_natCast,ZMod.val_natCast]
  have hcomp (a : ZMod (p^2*2)) : g (f a) = h0 a := by
    rw [← ZMod.natCast_zmod_val a]
    simp only [g,f,h0,map_natCast]
  by_cases hB : Set.InjOn (fun b : ZMod (p^2*2) => b.val % p) (↑B : Set _)
  · obtain ⟨T,hT⟩ := constant_low_fiber_common (p := p)
    refine ⟨Finset.univ.filter (fun a => f a ∈ T),?_⟩
    intro A h
    have ha : A.card = p := h.1.symm.trans hb
    have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ hp.pos)
    have hh : ¬2 ∣ A.card := ha.symm ▸ hodd
    have hi : Set.InjOn f (↑A : Set _) := by
      let f' := ZMod.castHom (Nat.dvd_mul_right (p^2) 2) (ZMod (p^2))
      have hi' : Set.InjOn f' (↑A : Set (ZMod (p^2*2))) :=
        (spectralPair_cast_primePower_injective (e := 1) Nat.prime_two A B h hh).1
      let e := ZMod.ringEquivCongr (pow_two p)
      have heq (a : ZMod (p^2*2)) : e (f' a) = f a := by
        rw [← ZMod.natCast_zmod_val a]
        simp only [f,f',map_natCast]
      intro x hx y hy he
      apply hi' hx hy
      exact e.injective ((heq x).trans (he.trans (heq y).symm))
    obtain ⟨a,ha0⟩ := hA
    have hc := (prime_size_partner_low_digits hp hodd A B h hb).1 hB
    have hD : (A.image f).card = p := (Finset.card_image_of_injOn hi).trans ha
    have hconst : ∃ b : ZMod p, ∀ y ∈ A.image f, g y = b := by
      refine ⟨h0 a,?_⟩
      intro y hy
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hy
      rw [hcomp]
      exact (ZMod.val_injective p) (by rw [hv,hv]; exact hc a' ha' a ha0)
    exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A T hi (hT _ hD hconst)
  · refine ⟨Finset.univ.filter (fun a => h0 a ∈ ({0} : Finset (ZMod p))),?_⟩
    intro A h
    have hi0 := (prime_size_partner_low_digits hp hodd A B h hb).2 hB
    have hi : Set.InjOn h0 (↑A : Set _) := by
      intro a ha b hb' he
      apply hi0 ha hb'
      change a.val % p = b.val % p
      rw [← hv,← hv,he]
    have he : A.image h0 = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injOn hi,← h.1,hb,Finset.card_univ,ZMod.card])
    exact unique_add_with_preimage_of_injOn h0.toAddMonoidHom A {0} hi
      (by
        intro x
        change ∃! z : ZMod p × ZMod p, z.1 ∈ A.image h0 ∧ z.2 ∈ ({0} : Finset (ZMod p)) ∧ z.1+z.2=x
        rw [he]
        exact univ_add_singleton 0 x)
/-- The remaining odd singleton is removed by the already-verified
projection. No ordering between the two odd primes is required. -/
theorem common_complement_prime_size_with_odd_singleton {p q : ℕ}
    [NeZero (q*(p^2*2))]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpodd : ¬2 ∣ p)
    (hq3 : 3 ≤ q) (hqp : q ≠ p)
    (B : Finset (ZMod (q*(p^2*2)))) (hb : B.card = p) :
    ∃ T : Finset (ZMod (q*(p^2*2))), ∀ A : Finset (ZMod (q*(p^2*2))),
      IsSpectrum _ A B → ∀ x : ZMod (q*(p^2*2)),
      ∃! z : ZMod (q*(p^2*2)) × ZMod (q*(p^2*2)),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (p^2*2) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by decide)⟩
  let f := ZMod.castHom (Nat.dvd_mul_left (p^2*2) q) (ZMod (p^2*2))
  by_cases hi : Set.InjOn f (↑B : Set _)
  · have hBp : (B.image f).card = p := (Finset.card_image_of_injOn hi).trans hb
    obtain ⟨T,hT⟩ := common_complement_prime_size_double_square hp hpodd (B.image f) hBp
    refine ⟨Finset.univ.filter (fun a => f a ∈ T),?_⟩
    intro A h
    have ha := h.1.symm.trans hb
    have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ hp.pos)
    have hn : ¬q ∣ A.card := fun hd =>
      hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr hqp) (ha ▸ hd)
    have hc : q.Coprime (p^2*2) :=
      (((Nat.coprime_primes hq hp).mpr hqp).pow_right 2).mul_right
        ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega))
    obtain ⟨hAi,_,hproj⟩ := odd_singleton_spectral_projection hq hq3 hc A B hA h hn
    exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A T hAi (hT _ hproj)
  · refine ⟨∅,?_⟩
    intro A h
    have ha := h.1.symm.trans hb
    have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ hp.pos)
    have hcqp := (Nat.coprime_primes hq hp).mpr hqp
    have hn : ¬q ∣ A.card := fun hd => hq.coprime_iff_not_dvd.mp hcqp (ha ▸ hd)
    have hc : q.Coprime (p^2*2) := (hcqp.pow_right 2).mul_right
      ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega))
    exact (hi (odd_singleton_spectral_projection hq hq3 hc A B hA h hn).2.1).elim

end FugledeP2Q2R

#print axioms FugledeP2Q2R.common_complement_prime_size_double_square
#print axioms FugledeP2Q2R.common_complement_prime_size_with_odd_singleton
