module

public import OddSquaredGramAssembly

/-! Literal spectral-pair descent after the odd square digit fold. -/

public section

namespace FugledeP2Q2R

open FugledeAudit Matrix

/-- The actual physical map in the square-to-prime fold. -/
def squareFoldCyclicPhysical {p H : ℕ} [NeZero p]
    (hc : p.Coprime H) (a : ZMod ((p * p) * H)) : ZMod (p * H) :=
  (ZMod.chineseRemainder hc).symm (squareFoldPhysical a)

/-- The actual spectral map in the fold, unscaling dual CRT coordinates
to convert the product pairing to the cyclic convention. -/
def squareFoldCyclicDual {p H : ℕ}
    (hc : p.Coprime H) (ξ : ZMod ((p * p) * H)) : ZMod (p * H) :=
  (ZMod.chineseRemainder hc).symm
    ((H : ZMod p) * (squareFoldDual ξ).1, (p : ZMod H) * (squareFoldDual ξ).2)

private theorem squareFoldCyclicPhysical_crt {p H : ℕ} [NeZero p]
    (hc : p.Coprime H) (a : ZMod ((p * p) * H)) :
    physicalCRT p H (squareFoldCyclicPhysical hc a) = squareFoldPhysical a := by
  rw [physical_crt_eq_chinese_remainder _ _ hc, squareFoldCyclicPhysical]
  exact (ZMod.chineseRemainder hc).apply_symm_apply _

private theorem squareFoldCyclicDual_crt {p H : ℕ}
    (hc : p.Coprime H) (ξ : ZMod ((p * p) * H)) :
    dualCRT p H (squareFoldCyclicDual hc ξ) = squareFoldDual ξ := by
  have hphys : physicalCRT p H (squareFoldCyclicDual hc ξ) =
      ((H : ZMod p) * (squareFoldDual ξ).1, (p : ZMod H) * (squareFoldDual ξ).2) := by
    rw [physical_crt_eq_chinese_remainder _ _ hc, squareFoldCyclicDual]
    exact (ZMod.chineseRemainder hc).apply_symm_apply _
  have hp : (Nat.gcdB p H : ZMod p) * (H : ZMod p) = 1 := by
    have he := congrArg (fun z : ℤ => (z : ZMod p)) (crt_bezout p H hc)
    simpa [mul_comm] using he
  have hH : (Nat.gcdA p H : ZMod H) * (p : ZMod H) = 1 := by
    have he := congrArg (fun z : ℤ => (z : ZMod H)) (crt_bezout p H hc)
    simpa [mul_comm] using he
  simp only [dualCRT, hphys, ← mul_assoc, hp, hH, one_mul]

private theorem cyclic_gram_after_fold
    {N M : ℕ} [NeZero N] [NeZero M] (A L : Finset (ZMod N))
    (h : IsCyclicSpectralPair A L) (f g : ZMod N → ZMod M)
    (hz : ∀ a b : A, a ≠ b → ∑ ξ : L, cyclicFourierEntry (g ξ.val) (f a.val - f b.val) = 0) :
    Set.InjOn f (A : Set (ZMod N)) ∧ Set.InjOn g (L : Set (ZMod N)) ∧
      IsCyclicSpectralPair (A.image f) (L.image g) := by
  classical
  have hm : (A.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h.1).ne'
  let F : Matrix A L ℂ := fun a ξ => cyclicFourierEntry (f a.val) (g ξ.val)
  have hrow : F * Fᴴ = (A.card : ℂ) • 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    simp only [Matrix.smul_apply, Matrix.one_apply, F]
    have hterm (ξ : L) :
        cyclicFourierEntry (f a.val) (g ξ.val) * star (cyclicFourierEntry (f b.val) (g ξ.val)) =
        cyclicFourierEntry (g ξ.val) (f a.val - f b.val) := by
      simpa only [cyclicFourierEntry, mul_comm (f a.val), mul_comm (f b.val)] using
        fourier_entry_product_star (g ξ.val) (f a.val) (f b.val)
    simp_rw [hterm]
    by_cases hab : a = b
    · subst b
      simp [cyclicFourierEntry, h.2.1]
    · simpa [hab] using hz a b hab
  have hcol : Fᴴ * F = (A.card : ℂ) • 1 := by
    let e : A ≃ L := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h.2.1)
    have hr : F * ((A.card : ℂ)⁻¹ • Fᴴ) = 1 := by
      rw [Matrix.mul_smul, hrow, smul_smul, inv_mul_cancel₀ hm, one_smul]
    have hc := (Matrix.mul_eq_one_comm_of_equiv e).mp hr
    have hc' := congrArg (fun M : Matrix L L ℂ => (A.card : ℂ) • M) hc
    simpa only [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hm, one_smul] using hc'
  have hcols (ξ μ : L) (hne : ξ ≠ μ) :
      ∑ a : A, cyclicFourierEntry (f a.val) (g ξ.val - g μ.val) = 0 := by
    have hm := congrArg (fun M : Matrix L L ℂ => M μ ξ) hcol
    change (Fᴴ * F) μ ξ = ((A.card : ℂ) • (1 : Matrix L L ℂ)) μ ξ at hm
    rw [Matrix.mul_apply] at hm
    simp only [Matrix.conjTranspose_apply] at hm
    have he (a : A) : star (cyclicFourierEntry (f a.val) (g μ.val)) *
        cyclicFourierEntry (f a.val) (g ξ.val) =
        cyclicFourierEntry (f a.val) (g ξ.val - g μ.val) := by
      rw [mul_comm, fourier_entry_product_star]
    simpa only [Matrix.smul_apply, Matrix.one_apply,
      ite_eq_right (Ne.symm hne), smul_zero, F, he] using hm
  have hf : Set.InjOn f (A : Set (ZMod N)) := by
    intro a ha b hb he
    by_contra hn
    have he' := hz ⟨a, ha⟩ ⟨b, hb⟩ (fun hh => hn (congrArg Subtype.val hh))
    apply hm
    simpa [cyclicFourierEntry, he, ← h.2.1] using he'
  have hg : Set.InjOn g (L : Set (ZMod N)) := by
    intro ξ hξ μ hμ he
    by_contra hn
    have he' := hcols ⟨ξ, hξ⟩ ⟨μ, hμ⟩ (fun hh => hn (congrArg Subtype.val hh))
    apply hm
    simpa [cyclicFourierEntry, he] using he'
  refine ⟨hf, hg, h.1.image _, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hf, Finset.card_image_of_injOn hg]
    exact h.2.1
  · intro x hx y hy hne
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.sum_image]
    · rw [← Finset.sum_coe_sort]
      exact hcols ⟨ξ, hξ⟩ ⟨μ, hμ⟩ (fun e => hne (congrArg (fun ν : L => g ν.val) e))
    · exact hf

/-- The intermediate fold is injective on both original sides and yields a
spectral pair in the actual cyclic group of order pH. -/
theorem primeSquare_fold_is_spectral
    {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H] [NeZero ((p * p) * H)]
    [NeZero (p * H)] (hp : p.Prime) (hodd : 3 ≤ p) (hc : (p * p).Coprime H)
    (A L : Finset (ZMod ((p * p) * H))) (h : IsCyclicSpectralPair A L) (hm : ¬p ∣ A.card) :
    let c := (Nat.coprime_mul_iff_left.mp hc).1
    let f := squareFoldCyclicPhysical c
    let g := squareFoldCyclicDual c
    Set.InjOn f (A : Set (ZMod ((p * p) * H))) ∧
    Set.InjOn g (L : Set (ZMod ((p * p) * H))) ∧ IsCyclicSpectralPair (A.image f) (L.image g) := by
  classical
  let c := (Nat.coprime_mul_iff_left.mp hc).1
  let f := squareFoldCyclicPhysical c
  let g := squareFoldCyclicDual c
  refine cyclic_gram_after_fold A L h f g ?_
  intro a b hab
  have he (ξ : L) :
      cyclicFourierEntry (g ξ.val) (f a.val - f b.val) =
        ZMod.stdAddChar
          ((squareFoldDual ξ.val).1 * ((squareFoldPhysical a.val).1 - (squareFoldPhysical b.val).1)) *
        ZMod.stdAddChar
          ((squareFoldDual ξ.val).2 * ((squareFoldPhysical a.val).2 - (squareFoldPhysical b.val).2)) := by
    rw [show cyclicFourierEntry (g ξ.val) (f a.val - f b.val) =
        cyclicFourierEntry (f a.val - f b.val) (g ξ.val) by simp [cyclicFourierEntry, mul_comm],
      cyclic_fourier_crt_pairing p H c, squareFoldCyclicDual_crt]
    have hd : physicalCRT p H (f a.val - f b.val) =
        squareFoldPhysical a.val - squareFoldPhysical b.val := by
      have hh : physicalCRT p H (f a.val - f b.val) =
          physicalCRT p H (f a.val) - physicalCRT p H (f b.val) := by
        ext <;> simp [physicalCRT, map_sub]
      rw [hh, squareFoldCyclicPhysical_crt, squareFoldCyclicPhysical_crt]
    rw [hd]
    simp only [Prod.fst_sub, Prod.snd_sub, mul_comm]
  simpa only [he] using primeSquare_fold_row_orthogonal hp hodd hc A L h hm a b hab


private theorem squareFold_reduction_physical {p H : ℕ} [NeZero p]
    (hc : p.Coprime H) (a : ZMod ((p * p) * H)) :
    reducePrimeFactor p H (squareFoldCyclicPhysical hc a) =
      reducePrimeFactor (p * p) H a := by
  have he := congrArg Prod.snd (squareFoldCyclicPhysical_crt hc a)
  rw [squareFoldPhysical_snd] at he
  exact he

private theorem squareFold_reduction_dual {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H]
    (hc : (p * p).Coprime H) (ξ : ZMod ((p * p) * H)) :
    reducePrimeFactor (p * p) H ξ =
      (p : ZMod H) * reducePrimeFactor p H
        (squareFoldCyclicDual (Nat.coprime_mul_iff_left.mp hc).1 ξ) := by
  let c := (Nat.coprime_mul_iff_left.mp hc).1
  change (physicalCRT (p * p) H ξ).2 = (p : ZMod H) *
    (physicalCRT p H (squareFoldCyclicDual c ξ)).2
  rw [← dual_cofactor_scaled_by_prime (p * p) H hc,
    ← dual_cofactor_scaled_by_prime p H c, squareFoldCyclicDual_crt, Nat.cast_mul]
  rw [mul_assoc, squareFoldDual_snd]

/-- Removal of an odd prime-square factor absent from the cardinality.
Both maps are literal reduction modulo H; the folded dual normalization
is removed by a unit transfer in the coprime cofactor. -/
theorem odd_primeSquare_spectral_projection
    {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H] [NeZero ((p * p) * H)]
    [NeZero (p * H)] (hp : p.Prime) (hodd : 3 ≤ p) (hc : (p * p).Coprime H)
    (A L : Finset (ZMod ((p * p) * H))) (h : IsCyclicSpectralPair A L) (hm : ¬p ∣ A.card) :
    let f := reducePrimeFactor (p * p) H
    Set.InjOn f (A : Set (ZMod ((p * p) * H))) ∧
      Set.InjOn f (L : Set (ZMod ((p * p) * H))) ∧
      IsCyclicSpectralPair (A.image f) (L.image f) := by
  classical
  let c := (Nat.coprime_mul_iff_left.mp hc).1
  let f := squareFoldCyclicPhysical c
  let g := squareFoldCyclicDual c
  let r := reducePrimeFactor (p * p) H
  let s := reducePrimeFactor p H
  obtain ⟨hf, hg, hfold⟩ : Set.InjOn f (A : Set _) ∧ Set.InjOn g (L : Set _) ∧
      IsCyclicSpectralPair (A.image f) (L.image g) :=
    primeSquare_fold_is_spectral hp hodd hc A L h hm
  have hhs : ¬p ∣ (L.image g).card := by
    simpa only [Finset.card_image_of_injOn hg, ← h.2.1] using hm
  have hz (a b : A) (hne : a ≠ b) :
      ∑ ξ : L, cyclicFourierEntry (s (g ξ.val)) (r a.val - r b.val) = 0 := by
    let a' : A.image f := ⟨f a.val, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩
    let b' : A.image f := ⟨f b.val, Finset.mem_image.mpr ⟨b.val, b.property, rfl⟩⟩
    have hne' : a' ≠ b' := fun e => hne (Subtype.ext (hf a.property b.property
      (congrArg Subtype.val e)))
    have hz' := spectral_pair_literal_projection_zero p H hp hodd c
      (L.image g) (A.image f) (spectral_pair_swap _ _ hfold) hhs a' b' hne'
    let term (z : ZMod (p * H)) := cyclicFourierEntry (s z) (s a'.val - s b'.val)
    have hz'' : ∑ x ∈ L.image g, term x = 0 :=
      (Finset.sum_coe_sort (L.image g) term).symm.trans hz'
    rw [Finset.sum_image (fun x hx y hy e => hg hx hy e)] at hz''
    have hh := (Finset.sum_coe_sort L (fun ξ => term (g ξ))).trans hz''
    simpa only [term, a', b', f, r, s, squareFold_reduction_physical] using hh
  have hw (a b : A) (hne : a ≠ b) :
      ∑ ξ : L, cyclicFourierEntry (r ξ.val) (r a.val - r b.val) = 0 := by
    have ht := standard_character_unit_sum_transfer H p c
      (fun ξ : L => s (g ξ.val) * (r a.val - r b.val)) (hz a b hne)
    simpa only [cyclicFourierEntry, r, s, g, c, squareFold_reduction_dual hc, mul_assoc] using ht
  exact cyclic_gram_after_fold A L h r r hw


/-- Bilateral lift from the residual group; the only remaining input here
is spectral-to-tiling in that smaller group. -/
theorem tiles_both_of_odd_primeSquare_projection
    {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H] [NeZero ((p * p) * H)]
    [NeZero (p * H)] (hp : p.Prime) (hodd : 3 ≤ p) (hc : (p * p).Coprime H)
    (A L : Finset (ZMod ((p * p) * H))) (hA : A.Nonempty)
    (h : IsSpectrum ((p * p) * H) A L) (hm : ¬p ∣ A.card)
    (lower : ∀ C : Finset (ZMod H), C.Nonempty → Spectral H C → Tiles H C) :
    Tiles ((p * p) * H) A ∧ Tiles ((p * p) * H) L := by
  let r := reducePrimeFactor (p * p) H
  obtain ⟨hAi, hLi, hs⟩ : Set.InjOn r (A : Set _) ∧ Set.InjOn r (L : Set _) ∧
      IsCyclicSpectralPair (A.image r) (L.image r) :=
    odd_primeSquare_spectral_projection hp hodd hc A L (spectralPair_to_liang A L hA h) hm
  have hs' := spectral_pair_swap _ _ hs
  obtain ⟨T, ht⟩ := lower (A.image r) hs.1
    ((spectral_iff_exists_isSpectrum H (A.image r)).2 ⟨L.image r, spectralPair_of_liang _ _ hs⟩)
  obtain ⟨U, hu⟩ := lower (L.image r) hs'.1
    ((spectral_iff_exists_isSpectrum H (L.image r)).2 ⟨A.image r, spectralPair_of_liang _ _ hs'⟩)
  exact ⟨tiles_lift_of_injOn r.toAddMonoidHom A T hAi ht,
    tiles_lift_of_injOn r.toAddMonoidHom L U hLi hu⟩

#print axioms primeSquare_fold_is_spectral
#print axioms odd_primeSquare_spectral_projection
#print axioms tiles_both_of_odd_primeSquare_projection

end FugledeP2Q2R
