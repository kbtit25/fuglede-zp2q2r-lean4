module

public import PeriodicSlices

/-! Both tiling lifts for a genuine spectral pair with one member contained
in a translate of a proper cyclic subgroup. -/

public section

namespace FugledeP2Q2R

theorem tiles_translate {n : ℕ} {A : Finset (ZMod n)} (t : ZMod n) (h : Tiles n A) :
    Tiles n (A.image (fun a => a + t)) := by
  classical
  obtain ⟨T,hT⟩ := h
  refine ⟨T, ?_⟩
  intro x
  obtain ⟨⟨a,b⟩, ⟨ha,hb,hs⟩, hu⟩ := hT (x - t)
  change a + b = x - t at hs
  refine ⟨(a + t,b), ⟨Finset.mem_image_of_mem _ ha, hb, ?_⟩, ?_⟩
  · change a + t + b = x
    rw [add_right_comm, hs, sub_add_cancel]
  · rintro ⟨c,d⟩ ⟨hc,hd,hcd⟩
    obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hc
    change c' + t + d = x at hcd
    have hcd' : c' + d = x - t := by
      apply (eq_sub_iff_add_eq).mpr
      rwa [add_right_comm]
    have he := hu (c',d) ⟨hc',hd,hcd'⟩
    exact congrArg (fun u : ZMod n × ZMod n => (u.1 + t,u.2)) he

theorem tiles_scaledPoint_image {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (hC : Tiles m C) : Tiles (m * k) (C.image (scaledPoint m k)) := by
  classical
  let e := scaledDigits m k
  obtain ⟨T,hT⟩ := hC
  let T' := (T ×ˢ (Finset.univ : Finset (Fin k))).map e.symm.toEmbedding
  refine ⟨T', ?_⟩
  intro z
  obtain ⟨⟨a,b⟩,⟨ha,hb,hab⟩,hu⟩ := hT (e z).1
  let j := (e z).2
  let b' := e.symm (b,j)
  have hb' : b' ∈ T' := Finset.mem_map.mpr
    ⟨(b,j), Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,rfl⟩
  have hsum : scaledPoint m k a + b' = z := by
    apply e.injective
    rw [add_comm]
    change scaledDigits m k (b' + scaledPoint m k a) = e z
    rw [scaledDigits_add_scaledPoint]
    change ((e b').1 + a,(e b').2) = e z
    rw [e.apply_symm_apply (b,j)]
    exact Prod.ext ((add_comm _ _).trans hab) rfl
  refine ⟨(scaledPoint m k a,b'),⟨Finset.mem_image_of_mem _ ha,hb',hsum⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨b'',j'⟩,hb'',rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hbt,_⟩ := Finset.mem_product.mp hb''
  change scaledPoint m k a' + e.symm (b'',j') = z at hxy
  have hxy' : e.symm (b'',j') + scaledPoint m k a' = z := (add_comm _ _).trans hxy
  have hh := congrArg e hxy'
  change scaledDigits m k (e.symm (b'',j') + scaledPoint m k a') = e z at hh
  rw [scaledDigits_add_scaledPoint] at hh
  change ((e (e.symm (b'',j'))).1 + a',(e (e.symm (b'',j'))).2) = e z at hh
  rw [e.apply_symm_apply] at hh
  have hpair : (a',b'') = (a,b) :=
    hu _ ⟨ha',hbt,(add_comm _ _).trans (congrArg Prod.fst hh)⟩
  have heqA : a' = a := congrArg Prod.fst hpair
  have heqB : b'' = b := congrArg Prod.snd hpair
  have heqJ : j' = j := congrArg Prod.snd hh
  change (scaledPoint m k a',e.symm (b'',j')) = (scaledPoint m k a,b')
  rw [heqA, heqB, heqJ]

theorem tiles_both_of_spectrum_in_scaled_coset {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (B : Finset (ZMod (m * k))) (C : Finset (ZMod m)) (t : ZMod (m * k))
    (h : IsSpectrum (m * k) B ((C.image (scaledPoint m k)).image (fun x => x + t)))
    (hB : B.Nonempty)
    (hlower : ∀ S : Finset (ZMod m), S.Nonempty → Spectral m S → Tiles m S) :
    Tiles (m * k) B ∧ Tiles (m * k) ((C.image (scaledPoint m k)).image (fun x => x + t)) := by
  refine ⟨tiles_of_spectrum_in_scaled_coset B C t h hB hlower, ?_⟩
  have hh := (isSpectrum_translate_left (C.image (scaledPoint m k)) B t).mp (isSpectrum_swap h)
  have hs := isSpectrum_image_of_scaledPoint C B hh
  have hC : C.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hs.1]
    exact Finset.card_pos.mpr (hB.image _)
  have ht : Tiles m C := hlower C hC ((spectral_iff_exists_isSpectrum m C).mpr ⟨_,hs⟩)
  exact tiles_translate t (tiles_scaledPoint_image C ht)

/-- The low digit of the subgroup normal form is exactly reduction mod k. -/
theorem scaledDigits_reduction {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (a : ZMod (m * k)) :
    (((scaledDigits m k a).2.val : ℕ) : ZMod k) =
      ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) a := by
  change (↑(a.val % k) : ZMod k) = _
  rw [ZMod.natCast_mod]
  conv_rhs => rw [← ZMod.natCast_zmod_val a, map_natCast]

/-- Reading off subgroup coordinates gives exact equality of the original
coset set with a translate, not just an injective image or a bound. -/
theorem eq_image_scaled_of_const_reduction {m k : ℕ} [NeZero m] [NeZero k]
    [NeZero (m * k)] (A : Finset (ZMod (m * k))) (t : ZMod k)
    (h : ∀ a ∈ A, ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) a = t) :
    ∃ C : Finset (ZMod m),
      A = (C.image (scaledPoint m k)).image (fun a => a + (t.val : ZMod (m * k))) := by
  classical
  let j : Fin k := ⟨t.val, t.val_lt⟩
  let e := scaledDigits m k
  refine ⟨actualSlice A j, ?_⟩
  ext a
  constructor
  · intro ha
    have hj : (e a).2 = j := by
      have hh := (scaledDigits_reduction a).trans (h a ha)
      have hv := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt (e a).2.isLt] at hv
      exact Fin.ext hv
    have he : e a = ((e a).1, j) := Prod.ext rfl hj
    have ha' : e.symm ((e a).1, j) = a := by rw [← he, Equiv.symm_apply_apply]
    have hs : (e a).1 ∈ actualSlice A j := (mem_actualSlice_iff A _ j).mpr (ha'.symm ▸ ha)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hs, ha'⟩
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
    exact (mem_actualSlice_iff A c j).mp hc

theorem tiles_both_of_const_spectrum_reduction {m k : ℕ} [NeZero m] [NeZero k]
    [NeZero (m * k)]
    (A B : Finset (ZMod (m * k))) (hA : A.Nonempty)
    (h : IsSpectrum (m * k) A B)
    (t : ZMod k) (hB : ∀ b ∈ B, ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) b = t)
    (hlower : ∀ S : Finset (ZMod m), S.Nonempty → Spectral m S → Tiles m S) :
    Tiles (m * k) A ∧ Tiles (m * k) B := by
  obtain ⟨C, hC⟩ := eq_image_scaled_of_const_reduction B t hB
  rw [hC] at h ⊢
  exact tiles_both_of_spectrum_in_scaled_coset A C (t.val : ZMod (m * k)) h hA hlower

end FugledeP2Q2R
