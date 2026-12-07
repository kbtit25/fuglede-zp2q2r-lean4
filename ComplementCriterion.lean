module

public import MainStatement
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Abel

/-! Packing and exact coverage for finite additive groups. -/

public section

namespace FugledeP2Q2R

/-- Disjoint nonzero difference sets imply packing. Exact cardinality then turns
the packing into a translational tiling. -/
theorem unique_add_of_difference_exclusion
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A T : Finset G) (hcard : A.card * T.card = Fintype.card G)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, ∀ t ∈ T, ∀ t' ∈ T,
      a - a' = t' - t → a = a') :
    ∀ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x := by
  let addPair : G × G → G := fun p => p.1 + p.2
  have hinj : Set.InjOn addPair (↑(A ×ˢ T) : Set (G × G)) := by
    rintro ⟨a, t⟩ ha ⟨a', t'⟩ ha' hagree
    have hmem := Finset.mem_product.mp (Finset.mem_coe.mp ha)
    have hmem' := Finset.mem_product.mp (Finset.mem_coe.mp ha')
    change a + t = a' + t' at hagree
    have hdiff : a - a' = t' - t := by
      calc
        a - a' = (a + t) - (a' + t) := by abel
        _ = (a' + t') - (a' + t) := by rw [hagree]
        _ = t' - t := by abel
    have haa := hsep a hmem.1 a' hmem'.1 t hmem.2 t' hmem'.2 hdiff
    subst a'
    exact Prod.ext rfl (add_left_cancel hagree)
  have hcover : (A ×ˢ T).image addPair = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, hcard]
  intro x
  have hx : x ∈ (A ×ˢ T).image addPair := by rw [hcover]; exact Finset.mem_univ _
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
  have hpm := Finset.mem_product.mp hp
  refine ⟨p, ⟨hpm.1, hpm.2, hpx⟩, ?_⟩
  rintro q ⟨hqA, hqT, hqx⟩
  exact hinj (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hqA, hqT⟩))
    (Finset.mem_coe.mpr hp) (hqx.trans hpx.symm)

theorem tiles_of_difference_exclusion {n : ℕ} [NeZero n] (A T : Finset (ZMod n))
    (hcard : A.card * T.card = n)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, ∀ t ∈ T, ∀ t' ∈ T,
      a - a' = t' - t → a = a') : Tiles n A := by
  refine ⟨T, unique_add_of_difference_exclusion A T ?_ hsep⟩
  simpa only [ZMod.card] using hcard


/-- Every genuine unique sum representation counts each tile-complement pair
exactly once. -/
theorem card_mul_of_unique_add
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A T : Finset G)
    (h : ∀ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    A.card * T.card = Fintype.card G := by
  let addPair : G × G → G := fun p => p.1 + p.2
  have hinj : Set.InjOn addPair (↑(A ×ˢ T) : Set (G × G)) := by
    intro a ha b hb hab
    obtain ⟨c, _, hu⟩ := h (addPair b)
    have ha' := Finset.mem_product.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_product.mp (Finset.mem_coe.mp hb)
    exact (hu a ⟨ha'.1, ha'.2, hab⟩).trans (hu b ⟨hb'.1, hb'.2, rfl⟩).symm
  have hcover : (A ×ˢ T).image addPair = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_image]
    obtain ⟨p, hp, _⟩ := h x
    exact ⟨p, Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩, hp.2.2⟩
  have hc := congrArg Finset.card hcover
  simpa only [Finset.card_image_of_injOn hinj, Finset.card_univ, Finset.card_product] using hc

theorem tiles_card_dvd {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (h : Tiles n A) :
    A.card ∣ n := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.card, ?_⟩
  simpa only [ZMod.card] using (card_mul_of_unique_add A T hT).symm

theorem singleton_prime_not_shared {n p : ℕ} [NeZero n] (A T : Finset (ZMod n))
    (h : ∀ x : ZMod n, ∃! a : ZMod n × ZMod n,
      a.1 ∈ A ∧ a.2 ∈ T ∧ a.1 + a.2 = x)
    (hpow : ¬ p ^ 2 ∣ n) :
    ¬ (p ∣ A.card ∧ p ∣ T.card) := by
  rintro ⟨hA, hT⟩
  apply hpow
  have hc : A.card * T.card = n := by
    simpa only [ZMod.card] using card_mul_of_unique_add A T h
  rw [← hc, pow_two]
  exact Nat.mul_dvd_mul hA hT

end FugledeP2Q2R
