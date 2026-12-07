module

public import SingletonTwoCoprimeClosure
public import SingletonTwoCellMass
public import SingletonTwoPeriodicSplit

public section
open Polynomial
namespace FugledeP2Q2R

/-- Top-zero singleton-two cannot have odd cardinality PQk with
coprime excess k>1. The only inherited inputs are the two smaller
spectral-to-tiling conclusions used in a purely periodic case. -/
theorem no_odd_coprime_excess_at_singleton_two_top_zero {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k) (ho : ¬2 ∣ A.card)
    (hk : 1 < k) (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (hTop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    False := by
  have hQ2 := hP2.trans hPQ
  have hOdd : Odd A.card := Nat.not_even_iff_odd.mp (fun hE => ho (even_iff_two_dvd.mp hE))
  have hB2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial B := by
    intro hz
    apply ho
    rw [← h.1]
    exact prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two B (by simpa using hz)
  obtain ⟨D,E,hDE,hU,hDp,hEq⟩ :=
    singleton_two_odd_top_zero_periodic_split hP hQ hP2 hQ2 A B h hOdd hTop
  obtain ⟨_,hm⟩ := singleton_two_odd_coprime_size_pack_and_mode hP hQ hPQ hP2
    A B h hs ho hk hkP hkQ
  apply no_odd_coprime_size_of_actual_prime_split hP hQ hPQ hP2 A B D E h hs ho hk
    hkP hkQ hDE hU hDp hEq _ hPlower hQlower
  intro hp hq x y
  exact singleton_two_joint_cell_mass_dvd hP hQ hPQ.ne hP2.ne' hQ2.ne' hp hq A B h hm hB2 x y

/-- At the balanced odd size PQ, the top-zero side is actually periodic:
two nonempty parts would each need at least PQ frequencies. -/
theorem odd_balanced_singleton_two_top_zero_is_periodic {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : 2 < P) (hQ2 : 2 < Q)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q) (ho : Odd A.card)
    (hTop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B) :
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*2), P • t = 0 → b + t ∈ B) ∨
      (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*2), Q • t = 0 → b + t ∈ B) := by
  obtain ⟨D,E,hDE,hu,hDp,hEq⟩ :=
    singleton_two_odd_top_zero_periodic_split hP hQ hP2 hQ2 A B h ho hTop
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · exfalso
      have hPn : P ∣ P^2*Q^2*2 := ⟨P*Q^2*2,by ring⟩
      have hQn : Q ∣ P^2*Q^2*2 := ⟨P^2*Q*2,by ring⟩
      obtain ⟨h1,h2⟩ := both_prime_parts_dvd_of_periodic_split hP hQ hPQ hPn hQn
        A B D E h hd he hDE hu hDp hEq
      have hd' := Nat.le_of_dvd (Finset.card_pos.mpr hd) h1
      have he' := Nat.le_of_dvd (Finset.card_pos.mpr he) h2
      have heq := Finset.card_union_of_disjoint hDE
      rw [hu,h.1,hs] at heq
      have hpos := Nat.mul_pos hP.pos hQ.pos
      omega
    · have hb : D = B := by
        rwa [Finset.not_nonempty_iff_eq_empty.mp he,Finset.union_empty] at hu
      exact Or.inl (hb ▸ hDp)
  · have hb : E = B := by
      rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hu
    exact Or.inr (hb ▸ hEq)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_odd_coprime_excess_at_singleton_two_top_zero
#print axioms FugledeP2Q2R.odd_balanced_singleton_two_top_zero_is_periodic
