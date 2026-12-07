module

public import CyclotomicMask
public import ProjectionLift

/-! The genuine character identity and spectral descent on an embedded
cyclic subgroup. The input spectrum is projected by reduction modulo m. -/

@[expose] public section

namespace FugledeP2Q2R

open scoped BigOperators

/-- The canonical embedding of the cyclic group of order m as multiples of k. -/
def scaledPoint (m k : ℕ) (x : ZMod m) : ZMod (m * k) := (x.val : ZMod (m * k)) * k

theorem character_scaledPoint {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (x : ZMod m) (b : ZMod (m * k)) :
    character (m * k) (scaledPoint m k x) b =
      character m x (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) b) := by
  rw [character_eq_stdAddChar, character_eq_stdAddChar]
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  have hb : f b = (b.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast]
  change ZMod.stdAddChar (scaledPoint m k x * b) = ZMod.stdAddChar (x * f b)
  rw [hb]
  have hx : x * (b.val : ZMod m) = ((x.val * b.val : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hxb : scaledPoint m k x * b = ((x.val * k * b.val : ℕ) : ZMod (m * k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_mul, scaledPoint]
  rw [hx, hxb]
  simp only [← Int.cast_natCast (R := ZMod _), ZMod.stdAddChar_coe,
    Nat.cast_mul]
  congr 1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp
  push_cast
  ring

theorem stdAddChar_scaledPoint {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (x : ZMod m) :
    ZMod.stdAddChar (scaledPoint m k x) = ZMod.stdAddChar x := by
  have h := character_scaledPoint x (1 : ZMod (m * k))
  simpa only [map_one, character_eq_stdAddChar, mul_one] using h

theorem scaledPoint_add {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (x y : ZMod m) :
    scaledPoint m k (x + y) = scaledPoint m k x + scaledPoint m k y := by
  apply ZMod.injective_stdAddChar
  rw [stdAddChar_scaledPoint, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    stdAddChar_scaledPoint, stdAddChar_scaledPoint]

theorem scaledPoint_sub {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (x y : ZMod m) :
    scaledPoint m k (x - y) = scaledPoint m k x - scaledPoint m k y := by
  apply ZMod.injective_stdAddChar
  rw [stdAddChar_scaledPoint, AddChar.map_sub_eq_div, AddChar.map_sub_eq_div,
    stdAddChar_scaledPoint, stdAddChar_scaledPoint]

theorem scaledPoint_injective {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)] :
    Function.Injective (scaledPoint m k) := by
  intro x y he
  have h := congrArg (fun a => character (m * k) a 1) he
  change character (m * k) (scaledPoint m k x) 1 =
    character (m * k) (scaledPoint m k y) 1 at h
  rw [character_scaledPoint, character_scaledPoint, map_one] at h
  apply ZMod.injective_stdAddChar (N := m)
  simpa only [character_eq_stdAddChar, mul_one] using h

theorem isSpectrum_image_of_scaledPoint {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod m)) (B : Finset (ZMod (m * k)))
    (h : IsSpectrum (m * k) (A.image (scaledPoint m k)) B) :
    IsSpectrum m A (B.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m))) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  have hinj : Set.InjOn (scaledPoint m k) (↑A : Set _) := scaledPoint_injective.injOn
  have hsum (b c : ZMod (m * k)) :
      (∑ x ∈ A.image (scaledPoint m k), character (m * k) x (b - c)) =
        ∑ x ∈ A, character m x (f b - f c) := by
    rw [Finset.sum_image hinj]
    simp only [character_scaledPoint, f, map_sub]
  have hB : Set.InjOn f (↑B : Set _) := by
    intro b hb c hc he
    by_contra hne
    have horth := h.2 b hb c hc hne
    rw [hsum, he, sub_self] at horth
    simp only [character_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one,
      Finset.sum_const, nsmul_one, Nat.cast_eq_zero] at horth
    have hnot : B.Nonempty := ⟨b, hb⟩
    have hcard := h.1
    rw [Finset.card_image_of_injOn hinj, horth] at hcard
    exact (Finset.card_pos.mpr hnot).ne' hcard
  refine ⟨?_, ?_⟩
  · change (B.image f).card = A.card
    rw [Finset.card_image_of_injOn hB]
    simpa only [Finset.card_image_of_injOn hinj] using h.1
  · intro b hb c hc hne
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    have hh := h.2 b' hb' c' hc' (fun hbc => hne (congrArg f hbc))
    rwa [hsum] at hh

theorem isSpectrum_translate_left {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n)) (t : ZMod n) :
    IsSpectrum n (A.image (fun x => x + t)) B ↔ IsSpectrum n A B := by
  classical
  have hInj : Set.InjOn (fun x : ZMod n => x + t) (↑A : Set _) :=
    fun _ _ _ _ e => add_right_cancel e
  have hprod (x b : ZMod n) : character n (x + t) b =
      character n t b * character n x b := by
    simp only [character_eq_stdAddChar, add_mul, AddChar.map_add_eq_mul]
    exact mul_comm _ _
  have hsum (b : ZMod n) :
      (∑ x ∈ A.image (fun x => x + t), character n x b) =
        character n t b * (∑ x ∈ A, character n x b) := by
    rw [Finset.sum_image hInj, Finset.mul_sum]
    simp only [hprod]
  constructor
  · rintro ⟨hc, ho⟩
    refine ⟨by simpa only [Finset.card_image_of_injOn hInj] using hc, ?_⟩
    intro b hb c hc' hne
    have hh := ho b hb c hc' hne
    rw [hsum] at hh
    apply (mul_eq_zero.mp hh).resolve_left
    rw [character_eq_stdAddChar]
    intro hz
    have he := (ZMod.stdAddChar (N := n)).map_add_eq_mul (t * (b - c)) (-(t * (b - c)))
    rw [add_neg_cancel, AddChar.map_zero_eq_one, hz, zero_mul] at he
    exact one_ne_zero he
  · rintro ⟨hc, ho⟩
    refine ⟨by simpa only [Finset.card_image_of_injOn hInj] using hc, ?_⟩
    intro b hb c hc' hne
    rw [hsum, ho b hb c hc' hne, mul_zero]

/-- If a spectrum for B sits in a coset of an embedded subgroup, and
spectral sets tile in the smaller group, then B tiles in the large group. -/
theorem tiles_of_spectrum_in_scaled_coset {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (B : Finset (ZMod (m * k))) (C : Finset (ZMod m)) (t : ZMod (m * k))
    (h : IsSpectrum (m * k) B ((C.image (scaledPoint m k)).image (fun x => x + t)))
    (hB : B.Nonempty)
    (hlower : ∀ S : Finset (ZMod m), S.Nonempty → Spectral m S → Tiles m S) : Tiles (m * k) B := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  have hh := (isSpectrum_translate_left (C.image (scaledPoint m k)) B t).mp (isSpectrum_swap h)
  have hs : IsSpectrum m C (B.image f) := isSpectrum_image_of_scaledPoint C B hh
  have hInj : Set.InjOn f (↑B : Set _) := by
    apply (Finset.card_image_iff).mp
    rw [hs.1, hh.1, Finset.card_image_of_injective C scaledPoint_injective]
  obtain ⟨T, hT⟩ := hlower (B.image f) (hB.image f)
    ((spectral_iff_exists_isSpectrum m (B.image f)).mpr ⟨C, isSpectrum_swap hs⟩)
  exact tiles_lift_of_injOn f.toAddMonoidHom B T hInj hT

end FugledeP2Q2R
