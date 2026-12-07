module

public import CyclicDigits

/-! Orthogonal slices of a spectral complement of a periodic set. -/

@[expose] public section

open scoped BigOperators

namespace FugledeP2Q2R

def fiberPreimage {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) : Finset (ZMod (m * k)) :=
  (C ×ˢ (Finset.univ : Finset (Fin k))).map (cyclicDigits m k).symm.toEmbedding

theorem card_fiberPreimage {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) : (fiberPreimage (k := k) C).card = C.card * k := by
  simp [fiberPreimage]

theorem sum_character_fiberPreimage {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (x : ZMod m) :
    (∑ d ∈ fiberPreimage (k := k) C, character (m * k) d (scaledPoint m k x)) =
      (k : ℂ) * (∑ b ∈ C, character m b x) := by
  rw [fiberPreimage, Finset.sum_map, Finset.sum_product]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hdigit (j : Fin k) :
      ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) ((cyclicDigits m k).symm (b, j)) = b := by
    rw [← cyclicDigits_fst, Equiv.apply_symm_apply]
  have hs (j : Fin k) : character (m * k) ((cyclicDigits m k).symm (b, j))
      (scaledPoint m k x) = character m b x := by
    calc
      _ = character (m * k) (scaledPoint m k x) ((cyclicDigits m k).symm (b, j)) := by
        simp only [character_eq_stdAddChar, mul_comm]
      _ = character m x b := by rw [character_scaledPoint, hdigit]
      _ = _ := by simp only [character_eq_stdAddChar, mul_comm]
  change (∑ j : Fin k, character (m * k) ((cyclicDigits m k).symm (b, j))
    (scaledPoint m k x)) = _
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem fiber_slice_orthogonal {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (A : Finset (ZMod (m * k)))
    (h : IsSpectrum (m * k) (fiberPreimage (k := k) C) A)
    (S : Finset (ZMod m)) (t : ZMod (m * k))
    (hS : ∀ x ∈ S, scaledPoint m k x + t ∈ A) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (∑ b ∈ C, character m b (x - y)) = 0 := by
  intro x hx y hy hxy
  have hneq : scaledPoint m k x + t ≠ scaledPoint m k y + t :=
    fun hEq => hxy (scaledPoint_injective (add_right_cancel hEq))
  have ho := h.2 _ (hS x hx) _ (hS y hy) hneq
  have hdiff : scaledPoint m k x + t - (scaledPoint m k y + t) =
      scaledPoint m k (x - y) := by rw [add_sub_add_right_eq_sub, scaledPoint_sub]
  rw [hdiff, sum_character_fiberPreimage] at ho
  exact (mul_eq_zero.mp ho).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne k))

/-- Once the coset sizes partition the full spectrum, every slice achieves
the orthogonality dimension bound and has exactly the same spectrum. -/
theorem exact_spectrum_in_every_fiber {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (A : Finset (ZMod (m * k)))
    (hC : C.Nonempty) (h : IsSpectrum (m * k) (fiberPreimage (k := k) C) A)
    (S : Fin k → Finset (ZMod m)) (t : Fin k → ZMod (m * k))
    (hS : ∀ j x, x ∈ S j → scaledPoint m k x + t j ∈ A)
    (hpartition : ∑ j : Fin k, (S j).card = A.card) :
    ∀ j, IsSpectrum m (S j) C := by
  classical
  have ho (j : Fin k) := fiber_slice_orthogonal C A h (S j) (t j) (hS j)
  have hcard (j : Fin k) : (S j).card ≤ C.card :=
    card_le_of_orthogonal_characters C (S j) hC (ho j)
  have heq : ∑ j : Fin k, (S j).card = ∑ _ : Fin k, C.card := by
    rw [hpartition, h.1, card_fiberPreimage]
    simp [mul_comm]
  have halls : ∀ j ∈ (Finset.univ : Finset (Fin k)), (S j).card = C.card :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hcard j)).mp heq
  intro j
  exact isSpectrum_swap ⟨halls j (Finset.mem_univ _), ho j⟩

/-- Quotient digit first, residue digit second, for the dual slices. -/
def scaledDigits (m k : ℕ) [NeZero m] [NeZero k] [NeZero (m * k)] :
    ZMod (m * k) ≃ ZMod m × Fin k where
  toFun x := ((x.val / k : ℕ), ⟨x.val % k, Nat.mod_lt _ (NeZero.pos _)⟩)
  invFun j := scaledPoint m k j.1 + j.2.val
  left_inv x := by
    have hq : x.val / k < m :=
      (Nat.div_lt_iff_lt_mul (NeZero.pos k)).mpr (by simpa only [mul_comm k m] using x.val_lt)
    change scaledPoint m k ((x.val / k : ℕ) : ZMod m) + (x.val % k : ℕ) = x
    have hv := ZMod.val_natCast_of_lt hq
    simp only [scaledPoint, hv, ← Nat.cast_mul, ← Nat.cast_add]
    rw [mul_comm (x.val / k) k, add_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv j := by
    have hj : j.1.val * k + j.2.val < m * k := by
      calc
        j.1.val * k + j.2.val < j.1.val * k + k :=
          Nat.add_lt_add_left j.2.isLt _
        _ = (j.1.val + 1) * k := by ring
        _ ≤ m * k := Nat.mul_le_mul_right _ j.1.val_lt
    have hval : (scaledPoint m k j.1 + j.2.val).val = j.1.val * k + j.2.val := by
      rw [scaledPoint, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt hj]
    apply Prod.ext
    · change (((scaledPoint m k j.1 + j.2.val).val / k : ℕ) : ZMod m) = j.1
      rw [hval, mul_comm j.1.val k, Nat.mul_add_div (NeZero.pos k),
        Nat.div_eq_of_lt j.2.isLt, add_zero, ZMod.natCast_zmod_val]
    · apply Fin.ext
      change (scaledPoint m k j.1 + j.2.val).val % k = j.2.val
      rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2.isLt]

def actualSlice {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (j : Fin k) : Finset (ZMod m) :=
  (A.filter (fun a => (scaledDigits m k a).2 = j)).image (fun a => (scaledDigits m k a).1)

/-- Counting all digit slices counts each point of the original set once. -/
theorem sum_card_actualSlice {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) : ∑ j : Fin k, (actualSlice A j).card = A.card := by
  classical
  have hc (j : Fin k) : (actualSlice A j).card =
      (A.filter (fun a => (scaledDigits m k a).2 = j)).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact (scaledDigits m k).injective (Prod.ext he (ha'.trans hb'.symm))
  simp only [hc]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun a => (scaledDigits m k a).2) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

theorem isSpectrum_actual_periodic_slice {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (A : Finset (ZMod (m * k)))
    (hC : C.Nonempty) (h : IsSpectrum (m * k) (fiberPreimage (k := k) C) A) (j : Fin k) :
    IsSpectrum m (actualSlice A j) C := by
  classical
  have hS (j : Fin k) (x : ZMod m) (hx : x ∈ actualSlice A j) :
      scaledPoint m k x + (j.val : ZMod (m * k)) ∈ A := by
    rcases Finset.mem_image.mp hx with ⟨a, ha, hxa⟩
    rcases Finset.mem_filter.mp ha with ⟨haA, haj⟩
    have he : scaledDigits m k a = (x, j) := Prod.ext hxa haj
    have he' := congrArg (scaledDigits m k).symm he
    change (scaledDigits m k).symm (scaledDigits m k a) =
      scaledPoint m k x + (j.val : ZMod (m * k)) at he'
    rw [Equiv.symm_apply_apply] at he'
    exact he' ▸ haA
  exact exact_spectrum_in_every_fiber C A hC h (actualSlice A)
    (fun j => j.val) hS (sum_card_actualSlice A) j

theorem mem_actualSlice_iff {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (x : ZMod m) (j : Fin k) :
    x ∈ actualSlice A j ↔ (scaledDigits m k).symm (x, j) ∈ A := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, hxa⟩
    rcases Finset.mem_filter.mp ha with ⟨haA, haj⟩
    have he : scaledDigits m k a = (x, j) := Prod.ext hxa haj
    rw [← he, Equiv.symm_apply_apply]
    exact haA
  · intro hx
    let a := (scaledDigits m k).symm (x, j)
    have he : scaledDigits m k a = (x, j) := Equiv.apply_symm_apply _ _
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hx, congrArg Prod.snd he⟩,
      congrArg Prod.fst he⟩

theorem scaledDigits_add_scaledPoint {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (a : ZMod (m * k)) (t : ZMod m) :
    scaledDigits m k (a + scaledPoint m k t) =
      ((scaledDigits m k a).1 + t, (scaledDigits m k a).2) := by
  let e := scaledDigits m k
  apply e.symm.injective
  change e.symm (e (a + scaledPoint m k t)) = e.symm ((e a).1 + t, (e a).2)
  rw [Equiv.symm_apply_apply]
  change a + scaledPoint m k t = scaledPoint m k ((e a).1 + t) + ((e a).2.val : ZMod (m * k))
  rw [scaledPoint_add, add_right_comm]
  have h : scaledPoint m k (e a).1 + ((e a).2.val : ZMod (m * k)) = a :=
    e.symm_apply_apply a
  rw [h]

/-- A common complement for the actual dual slices gives a tiling of the full set. -/
theorem tiles_of_common_slice_complement {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (T : Finset (ZMod m))
    (h : ∀ j : Fin k, ∀ x : ZMod m, ∃! p : ZMod m × ZMod m,
      p.1 ∈ actualSlice A j ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles (m * k) A := by
  classical
  let e := scaledDigits m k
  refine ⟨T.image (scaledPoint m k), ?_⟩
  intro z
  obtain ⟨⟨s, t⟩, ⟨hs, ht, hz⟩, hu⟩ := h (e z).2 (e z).1
  let a := e.symm (s, (e z).2)
  have ha : a ∈ A := (mem_actualSlice_iff A s (e z).2).mp hs
  have hea : e a = (s, (e z).2) := e.apply_symm_apply _
  have hadd : a + scaledPoint m k t = z := by
    apply e.injective
    change scaledDigits m k (a + scaledPoint m k t) = e z
    rw [scaledDigits_add_scaledPoint]
    change ((e a).1 + t, (e a).2) = e z
    rw [hea]
    exact Prod.ext hz rfl
  refine ⟨(a, scaledPoint m k t), ⟨ha, Finset.mem_image.mpr ⟨t, ht, rfl⟩, hadd⟩, ?_⟩
  rintro ⟨a', u⟩ ⟨ha', hu', hs'⟩
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hu'
  change a' + scaledPoint m k t' = z at hs'
  have hd := congrArg e hs'
  change scaledDigits m k (a' + scaledPoint m k t') = e z at hd
  rw [scaledDigits_add_scaledPoint] at hd
  change ((e a').1 + t', (e a').2) = e z at hd
  have hj := congrArg Prod.snd hd
  have hsA : (e a').1 ∈ actualSlice A (e z).2 := by
    apply (mem_actualSlice_iff A _ _).mpr
    change e.symm ((e a').1, (e z).2) ∈ A
    rw [← hj, Prod.mk.eta, Equiv.symm_apply_apply]
    exact ha'
  have heq : ((e a').1, t') = (s, t) :=
    hu _ ⟨hsA, ht', congrArg Prod.fst hd⟩
  have hae : e a' = e a := by
    rw [hea]
    have hs' : (e a').1 = s := congrArg (fun (p : ZMod m × ZMod m) => p.1) heq
    exact Prod.ext hs' hj
  exact Prod.ext (e.injective hae) (congrArg (scaledPoint m k) (congrArg Prod.snd heq))

theorem fiberPreimage_eq_filter {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) :
    fiberPreimage (k := k) C = Finset.univ.filter
      (fun b => ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) b ∈ C) := by
  classical
  let e := cyclicDigits m k
  ext b
  simp only [fiberPreimage, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [← cyclicDigits_fst]
    change (e (e.symm d)).1 ∈ C
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_product.mp hd).1
  · intro hb
    refine ⟨e b, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, e.symm_apply_apply _⟩
    exact (cyclicDigits_fst m k b).symm ▸ hb

theorem tiles_fiberPreimage {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (hC : Tiles m C) : Tiles (m * k) (fiberPreimage (k := k) C) := by
  classical
  obtain ⟨T, hT⟩ := hC
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  let e := cyclicDigits m k
  let lift := fun x : ZMod m => e.symm (x, (0 : Fin k))
  let H := T.image lift
  have hfl (x : ZMod m) : f (lift x) = x := by
    change ZMod.castHom _ _ (e.symm (x, (0 : Fin k))) = x
    rw [← cyclicDigits_fst]
    change (e (e.symm (x, (0 : Fin k)))).1 = x
    rw [Equiv.apply_symm_apply]
  have hH : H.image f = T := by
    change (T.image lift).image f = T
    rw [Finset.image_image, show (f : ZMod (m * k) → ZMod m) ∘ lift = id from funext hfl,
      Finset.image_id]
  have hi : Set.InjOn f (↑H : Set _) := by
    rintro a ha b hb he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, _, rfl⟩
    rw [hfl, hfl] at he
    rw [he]
  have hlocal : ∀ x : ZMod m, ∃! p : ZMod m × ZMod m,
      p.1 ∈ H.image f ∧ p.2 ∈ C ∧ p.1 + p.2 = x := by
    rw [hH]
    exact unique_add_comm C T hT
  have hlift := unique_add_comm H
    (Finset.univ.filter fun g => f g ∈ C)
    (unique_add_with_preimage_of_injOn f.toAddMonoidHom H C hi hlocal)
  rw [fiberPreimage_eq_filter]
  exact ⟨H, hlift⟩

/-- Periodic descent with the two lower-order conclusions left explicit:
the quotient tiles, and the fixed spectrum admits a common complement for
all sets having that spectrum. -/
theorem tiles_periodic_spectral_pair {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (A : Finset (ZMod (m * k)))
    (hC : C.Nonempty) (h : IsSpectrum (m * k) (fiberPreimage (k := k) C) A)
    (hquotient : Tiles m C)
    (hcommon : ∃ T : Finset (ZMod m),
      ∀ S : Finset (ZMod m), IsSpectrum m S C → ∀ x : ZMod m,
        ∃! p : ZMod m × ZMod m, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles (m * k) (fiberPreimage (k := k) C) ∧ Tiles (m * k) A := by
  obtain ⟨T, hT⟩ := hcommon
  exact ⟨tiles_fiberPreimage C hquotient, tiles_of_common_slice_complement A T
    (fun j => hT (actualSlice A j) (isSpectrum_actual_periodic_slice C A hC h j))⟩

end FugledeP2Q2R
