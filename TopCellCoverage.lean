module

public import TopMixedOrder
public import PrimeEquidistribution

/-! In the both-top-nonvanishing argument, a cross or tetrahedron supplies
a low pair with one singleton residue and cannot have both pure low zeros. -/

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private theorem positive_sum_exceeds_card {p q m a b : ℕ}
    (hm : 0 < m) (hp : 2 ≤ p) (hq : 2 ≤ q) (hne : p ≠ q)
    (ha : m = p * a) (hb : m = q * b) : a + b < m := by
  have hlarge : 3 ≤ p ∨ 3 ≤ q := by omega
  have h2a := Nat.mul_le_mul_right a hp
  have h2b := Nat.mul_le_mul_right b hq
  rcases hlarge with h | h
  · have h3a := Nat.mul_le_mul_right a h
    omega
  · have h3b := Nat.mul_le_mul_right b h
    omega

theorem low_square_modes_not_both_of_cross {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] [NeZero P] [NeZero Q]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hA : A.Nonempty)
    (hcross : IsType1Cross (lowTriple P Q R '' (↑A : Set _))) :
    ¬ ((cyclotomic P ℤ ∣ maskPolynomial A) ∧ (cyclotomic Q ℤ ∣ maskPolynomial A)) := by
  classical
  obtain ⟨c, hc⟩ := hcross
  rintro ⟨hp,hq⟩
  let S := A.filter (fun a => (lowTriple P Q R a).1 = c.1)
  let T := A.filter (fun a => (lowTriple P Q R a).2.1 = c.2.1)
  have hcover : A ⊆ S ∪ T := by
    intro a ha
    have hh := hc (lowTriple P Q R a) ⟨a,ha,rfl⟩
    rcases hh with hh | hh | hh
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hh.1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hh.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hh.1⟩)
  have hcP : A.card = P * S.card := card_eq_prime_mul_residueCount hP A _ hp c.1
  have hcQ : A.card = Q * T.card := card_eq_prime_mul_residueCount hQ A _ hq c.2.1
  have hlt := positive_sum_exceeds_card (Finset.card_pos.mpr hA) hP.two_le hQ.two_le hPQ hcP hcQ
  exact (not_lt_of_ge ((Finset.card_le_card hcover).trans (Finset.card_union_le S T))) hlt

theorem exists_unique_singleton_fiber_of_cross {P Q R : ℕ}
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hcross : IsType1Cross (lowTriple P Q R '' (↑A : Set _)))
    (hna : NoCoordPlane (lowTriple P Q R '' (↑A : Set _))) :
    ∃ a ∈ A, ∀ b ∈ A,
      (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2 := by
  obtain ⟨c,hc⟩ := hcross
  obtain ⟨a',⟨a,ha,rfl⟩,hna'⟩ := hna.1 c.1
  refine ⟨a,ha,?_⟩
  have haz := ((hc _ ⟨a,ha,rfl⟩).resolve_left (fun h => hna' h.1)).resolve_left
    (fun h => hna' h.1) |>.2
  intro b hb hba _
  have hnb : (lowTriple P Q R b).1 ≠ c.1 := hba ▸ hna'
  have hbz := ((hc _ ⟨b,hb,rfl⟩).resolve_left (fun h => hnb h.1)).resolve_left
    (fun h => hnb h.1) |>.2
  exact hbz.trans haz.symm

theorem singleton_coordinate_unique_in_tetrahedron {I J K : Type*}
    (S : Set (I × J × K)) (ht : IsType2Tetrahedron S)
    (a b : I × J × K) (ha : a ∈ S) (hb : b ∈ S)
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) :
    a.2.2 = b.2.2 := by
  obtain ⟨x₀,x₁,y₀,y₁,z₀,z₁,hx,hy,_,h⟩ := ht
  rcases h a ha with rfl | rfl | rfl | rfl <;>
    rcases h b hb with rfl | rfl | rfl | rfl <;>
    simp_all

theorem exists_unique_singleton_fiber_of_top_geometry {P Q R : ℕ}
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hA : A.Nonempty)
    (hna : NoCoordPlane (lowTriple P Q R '' (↑A : Set _)))
    (hshape : IsType1Cross (lowTriple P Q R '' (↑A : Set _)) ∨
      IsType2Tetrahedron (lowTriple P Q R '' (↑A : Set _))) :
    ∃ a ∈ A, ∀ b ∈ A,
      (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2 := by
  rcases hshape with hcross | htetra
  · exact exists_unique_singleton_fiber_of_cross A hcross hna
  · obtain ⟨a,ha⟩ := hA
    refine ⟨a,ha,?_⟩
    intro b hb h1 h2
    exact singleton_coordinate_unique_in_tetrahedron _ htetra _ _
      ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩ h1 h2

private theorem prime_eq_two_of_two_value_coverage {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (a b : ZMod p) (h : ∀ x : ZMod p, x = a ∨ x = b) :
    p = 2 := by
  classical
  have hsub : (Finset.univ : Finset (ZMod p)) ⊆ {a,b} := by
    intro x _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h x
  have hcap : ({a,b} : Finset (ZMod p)).card ≤ 2 := by
    by_cases he : a = b
    · simp [he]
    · simp [Finset.card_insert_of_notMem, he]
  have hh := (Finset.card_le_card hsub).trans hcap
  rw [Finset.card_univ, ZMod.card] at hh
  exact le_antisymm hh hp.two_le

theorem tetrahedron_low_prime_zero_implies_eq_two {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] [NeZero P] [NeZero Q]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hA : A.Nonempty)
    (ht : IsType2Tetrahedron (lowTriple P Q R '' (↑A : Set _))) :
    ((cyclotomic P ℤ ∣ maskPolynomial A) → P = 2) ∧
      ((cyclotomic Q ℤ ∣ maskPolynomial A) → Q = 2) := by
  classical
  obtain ⟨x₀,x₁,y₀,y₁,z₀,z₁,_,_,_,h⟩ := ht
  constructor
  · intro hz
    apply prime_eq_two_of_two_value_coverage hP x₀ x₁
    intro a
    obtain ⟨b,hb,he⟩ := prime_mode_hits_every_residue hP A hA _ hz a
    have he' : (lowTriple P Q R b).1 = a := he
    have hpos := h _ ⟨b,hb,rfl⟩
    rcases hpos with hc | hc | hc | hc
    all_goals rw [hc] at he'
    · exact Or.inl he'.symm
    · exact Or.inl he'.symm
    · exact Or.inr he'.symm
    · exact Or.inr he'.symm
  · intro hz
    apply prime_eq_two_of_two_value_coverage hQ y₀ y₁
    intro a
    obtain ⟨b,hb,he⟩ := prime_mode_hits_every_residue hQ A hA _ hz a
    have he' : (lowTriple P Q R b).2.1 = a := he
    have hpos := h _ ⟨b,hb,rfl⟩
    rcases hpos with hc | hc | hc | hc
    all_goals rw [hc] at he'
    · exact Or.inl he'.symm
    · exact Or.inr he'.symm
    · exact Or.inl he'.symm
    · exact Or.inr he'.symm

end FugledeP2Q2R
