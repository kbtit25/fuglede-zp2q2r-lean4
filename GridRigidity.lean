module

public import MainStatement
public import Mathlib.Data.Finset.Prod

/-! Elementary grid facts used in the proper-coset and layer-cap reductions. -/

public section

namespace FugledeP2Q2R

theorem single_coordinate_of_intersecting {α β : Type*} (S : Set (α × β))
    (hn : S.Nonempty)
    (h : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 ∨ a.2 = b.2) :
    (∃ x, ∀ a ∈ S, a.1 = x) ∨ (∃ y, ∀ a ∈ S, a.2 = y) := by
  classical
  obtain ⟨a, ha⟩ := hn
  by_cases hx : ∀ b ∈ S, b.1 = a.1
  · exact Or.inl ⟨a.1, hx⟩
  · push Not at hx
    obtain ⟨b, hb, hab⟩ := hx
    have hba : b.2 = a.2 := (h b hb a ha).resolve_left hab
    refine Or.inr ⟨a.2, ?_⟩
    intro c hc
    rcases h c hc a ha with ca | ca
    · exact ((h c hc b hb).resolve_left (fun cb => hab (cb.symm.trans ca))).trans hba
    · exact ca

theorem card_le_max_of_intersecting {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset (α × β))
    (h : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 ∨ a.2 = b.2) :
    S.card ≤ max (Fintype.card α) (Fintype.card β) := by
  classical
  by_cases hn : S.Nonempty
  · have hset : (↑S : Set (α × β)).Nonempty := by simpa using hn
    rcases single_coordinate_of_intersecting (↑S : Set (α × β)) hset
      (by simpa using h) with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hs : S ⊆ {x} ×ˢ (Finset.univ : Finset β) := by
        intro a ha
        exact Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr (hx a (Finset.mem_coe.mpr ha)), Finset.mem_univ a.2⟩
      exact (Finset.card_le_card hs).trans (by simp)
    · have hs : S ⊆ (Finset.univ : Finset α) ×ˢ {y} := by
        intro a ha
        exact Finset.mem_product.mpr
          ⟨Finset.mem_univ a.1, Finset.mem_singleton.mpr (hy a (Finset.mem_coe.mpr ha))⟩
      exact (Finset.card_le_card hs).trans (by simp)
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hz]


/-- A point in a distinct layer confines a cross-compatible slice to its row
or column. The common point is counted only once. -/
theorem card_add_one_le_of_cross {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset (α × β)) (a : α × β)
    (h : ∀ b ∈ S, b.1 = a.1 ∨ b.2 = a.2) :
    S.card + 1 ≤ Fintype.card α + Fintype.card β := by
  classical
  let row : Finset (α × β) := {a.1} ×ˢ Finset.univ
  let col : Finset (α × β) := Finset.univ ×ˢ {a.2}
  have hsub : S ⊆ row ∪ col := by
    intro b hb
    rcases h b hb with hx | hy
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr hx, Finset.mem_univ b.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_univ b.1, Finset.mem_singleton.mpr hy⟩)
  have hpt : a ∈ row ∩ col := by
    apply Finset.mem_inter.mpr
    constructor <;> exact Finset.mem_product.mpr (by simp)
  have hpos : 1 ≤ (row ∩ col).card := Finset.card_pos.mpr ⟨a, hpt⟩
  have heq := Finset.card_union_add_card_inter row col
  have hrc : row.card + col.card = Fintype.card α + Fintype.card β := by
    dsimp [row, col]
    simp [Nat.add_comm]
  calc
    S.card + 1 ≤ (row ∪ col).card + (row ∩ col).card :=
      Nat.add_le_add (Finset.card_le_card hsub) hpos
    _ = Fintype.card α + Fintype.card β := heq.trans hrc

end FugledeP2Q2R
