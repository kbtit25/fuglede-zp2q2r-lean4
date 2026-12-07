module

public import MainStatement
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Abel

/-! A basic lifting lemma. This does not establish that the projection is spectral. -/

public section

namespace FugledeP2Q2R

theorem unique_add_with_preimage_of_injOn
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (A : Finset G) (T : Finset H)
    (hA : Set.InjOn f (↑A : Set G))
    (hT : ∀ x : H, ∃! p : H × H, p.1 ∈ A.image f ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    ∀ x : G, ∃! p : G × G, p.1 ∈ A ∧
      p.2 ∈ Finset.univ.filter (fun g => f g ∈ T) ∧ p.1 + p.2 = x := by
  intro x
  obtain ⟨⟨b, t⟩, ⟨hb, ht, hbadd⟩, hu⟩ := hT (f x)
  change b + t = f x at hbadd
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
  have hft : f (x - a) = t := by
    rw [map_sub, hab, ← hbadd]
    abel
  refine ⟨(a, x - a), ⟨ha, ?_, ?_⟩, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hft.symm ▸ ht⟩
  · change a + (x - a) = x
    abel
  · rintro ⟨a', t'⟩ ⟨ha', ht', hsum⟩
    change a' + t' = x at hsum
    have heq : (f a', f t') = (b, t) := by
      apply hu
      exact ⟨Finset.mem_image_of_mem f ha', (Finset.mem_filter.mp ht').2,
        by rw [← map_add, hsum]⟩
    have hfa' : f a' = f a := (congrArg Prod.fst heq).trans hab.symm
    have ha'a : a' = a := hA ha' ha hfa'
    subst a'
    congr 1
    rw [← hsum]
    abel

theorem tiles_lift_of_injOn
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (A : Finset G) (T : Finset H)
    (hA : Set.InjOn f (↑A : Set G))
    (hT : ∀ x : H, ∃! p : H × H, p.1 ∈ A.image f ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    ∃ S : Finset G, ∀ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ S ∧ p.1 + p.2 = x :=
  ⟨Finset.univ.filter (fun g => f g ∈ T), unique_add_with_preimage_of_injOn f A T hA hT⟩

theorem unique_add_comm {G : Type*} [AddCommGroup G] (A T : Finset G)
    (h : ∀ x : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    ∀ x : G, ∃! p : G × G, p.1 ∈ T ∧ p.2 ∈ A ∧ p.1 + p.2 = x := by
  intro x
  obtain ⟨p, hp, hu⟩ := h x
  refine ⟨p.swap, ⟨hp.2.1, hp.1, (add_comm _ _).trans hp.2.2⟩, ?_⟩
  intro q hq
  have hqp := hu q.swap ⟨hq.2.1, hq.1, (add_comm _ _).trans hq.2.2⟩
  exact congrArg Prod.swap hqp

end FugledeP2Q2R
