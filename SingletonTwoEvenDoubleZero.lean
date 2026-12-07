module
public import SingletonTwoEvenMixedRank
public import SingletonTwoBothPrimitiveAndDoubleZeroSplit

public section
open Polynomial
namespace FugledeP2Q2R

/-- In the balanced even regime at singleton two, one nonzero order-two
mode suffices when its own double-square mode is zero and both tops vanish. -/
theorem tiles_both_singleton_two_even_balanced_of_double_zero {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : 2 < P) (hQ2 : 2 < Q)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*2)
    (hAtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hAsquare : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  let n := P^2*Q^2*2
  have hb := h.1.trans hs
  have one (C D F G : Finset (ZMod n)) (hCD : IsSpectrum _ C D)
      (hc : C.card = P*Q*2)
      (hFG : Disjoint F G) (hu : F ∪ G = C)
      (hF : ∀ b ∈ F, ∀ u : ZMod n, P • u = 0 → b+u ∈ F)
      (hG : ∀ b ∈ G, ∀ u : ZMod n, Q • u = 0 → b+u ∈ G) :
      (Tiles _ C ∧ Tiles _ D) ∨ MixedPrimeParts P Q C := by
    by_cases hf : F.Nonempty
    · by_cases hg : G.Nonempty
      · exact Or.inr ⟨F,G,hf,hg,hFG,hu,hF,hG⟩
      · have he : F = C := by rwa [Finset.not_nonempty_iff_eq_empty.mp hg,Finset.union_empty] at hu
        exact Or.inl (tiles_both_even_balanced_of_period hP hQ hP2 hQ2.ne' hPQ
          (show n = (P*(Q^2*2))*P by dsimp [n]; ring) C D hCD (hc.trans (by ring)) (he ▸ hF))
    · have he : G = C := by rwa [Finset.not_nonempty_iff_eq_empty.mp hf,Finset.empty_union] at hu
      exact Or.inl (tiles_both_even_balanced_of_period hQ hP hQ2 hP2.ne' hPQ.symm
        (show n = (Q*(P^2*2))*Q by dsimp [n]; ring) C D hCD (hc.trans (by ring)) (he ▸ hG))
  obtain ⟨F,G,hFG,hu,hF,hG⟩ :=
    singleton_two_periodic_split_of_top_and_double_square_zero hP hQ A hAsquare hAtop
  rcases one A B F G h hs hFG hu hF hG with hT | hmA
  · exact hT
  obtain ⟨U,V,hUV,hUVu,hU,hV⟩ :=
    singleton_two_top_zero_periodic_split hP hQ hP2 hQ2 A B h hBtop hA2
  rcases one B A U V (isSpectrum_swap h) hb hUV hUVu hU hV with hT | hmB
  · exact hT.symm
  · exact (singleton_two_even_balanced_not_both_mixed hP hQ hPQ hP2.ne' hQ2.ne'
      A B h hs hA2 hmA hmB).elim
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_singleton_two_even_balanced_of_double_zero
