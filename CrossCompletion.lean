module

public import BothTopLowSignatures

/-! The final counting obstruction for a three-arm cross once each occupied
off-center pair is known to contain exactly one prime line. -/

public section

namespace FugledeP2Q2R

/-- A cross with every arm present cannot have uniform first-coordinate
fibers if all occupied noncentral pairs in the first two coordinates have
the same mass. The third coordinate is only used to separate the arms. -/
theorem cross_incompatible_uniform_first {D I J K : Type*}
    (A : Finset D) (f : D → I) (g : D → J) (h : D → K)
    (i₀ : I) (j₀ : J) (k₀ : K)
    (hshape : ∀ a ∈ A, (f a = i₀ ∧ g a = j₀) ∨
      (f a = i₀ ∧ h a = k₀) ∨ (g a = j₀ ∧ h a = k₀))
    (hI : ∃ a ∈ A, f a ≠ i₀) (hJ : ∃ a ∈ A, g a ≠ j₀)
    (hK : ∃ a ∈ A, h a ≠ k₀)
    [DecidableEq I] [DecidableEq J]
    (s : ℕ)
    (hcell : ∀ a ∈ A, (f a ≠ i₀ ∨ g a ≠ j₀) →
      (A.filter (fun b => f b = f a ∧ g b = g a)).card = s)
    (hunif : ∀ i i' : I, (A.filter (fun a => f a = i)).card =
      (A.filter (fun a => f a = i')).card) : False := by
  classical
  obtain ⟨a, ha, hai⟩ := hI
  obtain ⟨b, hb, hbj⟩ := hJ
  obtain ⟨c, hc, hck⟩ := hK
  have haj : g a = j₀ := ((hshape a ha).resolve_left (fun hh => hai hh.1)
    |>.resolve_left (fun hh => hai hh.1)).1
  have hbi : f b = i₀ := ((hshape b hb).resolve_left (fun hh => hbj hh.2)
    |>.resolve_right (fun hh => hbj hh.1)).1
  have hcc : f c = i₀ ∧ g c = j₀ := (hshape c hc).resolve_right
    (fun hh => hck (hh.elim And.right And.right))
  have hfiber : (A.filter (fun u => f u = f a)) =
      A.filter (fun u => f u = f a ∧ g u = g a) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · intro hz
      have hn : f z ≠ i₀ := fun he => hai (hz.2.symm.trans he)
      have hg : g z = j₀ := ((hshape z hz.1).resolve_left (fun hh => hn hh.1)
        |>.resolve_left (fun hh => hn hh.1)).1
      exact ⟨hz.1, hz.2, hg.trans haj.symm⟩
    · intro hz
      exact ⟨hz.1,hz.2.1⟩
  have hmass : (A.filter (fun u => f u = i₀)).card = s := by
    rw [hunif i₀ (f a), hfiber]
    exact hcell a ha (Or.inl hai)
  let C := A.filter (fun u => f u = f b ∧ g u = g b)
  have hsub : C ⊆ A.filter (fun u => f u = i₀) := by
    intro u hu
    have hmem := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hmem.1,hmem.2.1.trans hbi⟩
  have hEq : C = A.filter (fun u => f u = i₀) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hmass, show C.card = s from hcell b hb (Or.inr hbj)]
  have hcmem : c ∈ C := hEq.symm ▸ Finset.mem_filter.mpr ⟨hc,hcc.1⟩
  exact hbj ((Finset.mem_filter.mp hcmem).2.2.symm.trans hcc.2)

end FugledeP2Q2R
