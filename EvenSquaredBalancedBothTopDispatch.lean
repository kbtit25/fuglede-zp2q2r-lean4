module
public import EvenSquaredForwardDispatch
public import BalancedBothTopPure
public import BalancedLowZerosSmallSingleton
import all OddBalancedSameLow

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- When the second member has no genuine checkerboard, its uniform
low-Q marginal rules out every Q-periodic part at balanced size. -/
theorem even_squared_balanced_uniform_Q_no_genuine_board_R_periodic
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hBQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hnob : ¬ EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2.ne' hR2.ne' hQR) B) :
    ∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → b+t ∈ B := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let n := 2^2*Q^2*R
  have hqn : n = (2^2*Q*R)*Q := by dsimp [n]; ring
  have hq2d : Q*Q ∣ n := ⟨2^2 * R, by dsimp [n]; ring⟩
  have hqd : Q ∣ n := (dvd_mul_right Q Q).trans hq2d
  let f := ZMod.castHom hqd (ZMod Q)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ := even_square_no_genuine_board_periodic_split
    hQ hR hQ2.ne' hR2.ne' hQR A B h hBt hA2 hnob
  intro b hb t ht
  have hb' : b ∈ D ∪ E := hu.symm ▸ hb
  rcases Finset.mem_union.mp hb' with hbD | hbE
  · exfalso
    let v := f b
    let C := B.filter fun x => f x = v
    let DC := D.filter fun x => f x = v
    let EC := E.filter fun x => f x = v
    have heq : DC ∪ EC = C := by
      ext x
      simp only [DC,EC,C,Finset.mem_union,Finset.mem_filter,← hu,or_and_right]
    have hdJE : Disjoint DC EC := hDE.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hmass := Finset.card_union_of_disjoint hdJE
    rw [heq] at hmass
    have hCv : C.card = 2*R := by
      have hc : B.card = Q*C.card := card_eq_prime_mul_residueCount hQ B hqd hBQ v
      rw [h.1, hs, show 2*Q*R = Q*(2*R) by ring] at hc
      exact Nat.eq_of_mul_eq_mul_left hQ.pos hc.symm
    have hd : Q ∣ DC.card := dvd_card_of_torsion_closed_cyclic hqn hQ.pos DC (by
      intro x hx s hs
      obtain ⟨hxD,hxv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨hD x hxD s hs, by rw [map_add, small_torsion_maps_to_zero hQ hq2d s hs, add_zero, hxv]⟩)
    have hcop := (Nat.coprime_primes hQ hR).mpr hQR
    have he : R ∣ EC.card := dvd_card_of_torsion_closed_cyclic rfl hR.pos EC (by
      intro x hx s hs
      obtain ⟨hxE,hxv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨hE x hxE s hs, by rw [map_add, coprime_torsion_maps_to_zero f hcop.symm s hs, add_zero, hxv]⟩)
    have hz := same_low_count_arithmetic (hCv.symm.trans hmass) hcop hQ2 hR.pos hd he
    exact (Finset.notMem_empty b) (Finset.card_eq_zero.mp hz ▸
      Finset.mem_filter.mpr ⟨hbD,rfl⟩)
  · exact hu ▸ Finset.mem_union_right _ (hE b hbE t ht)

/-- With both R and both primitive modes zero, the all-low and same
missing Q signatures are already discharged. Only pairs admitting an
orientation with missing low two are passed on to the cell analysis. -/
theorem tiles_both_even_squared_both_top_two_low_dispatch
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hAt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (lower : EvenSquaredForwardInputs Q R) :
    (Tiles _ A ∧ Tiles _ B) ∨
      (¬cyclotomic 2 ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic 2 ℤ ∣ maskPolynomial B) := by
  classical
  have allLow (C D : Finset (ZMod (2^2*Q^2*R))) (hc : IsSpectrum _ C D)
      (hs : C.card = 2*Q*R) (h2 : cyclotomic 2 ℤ ∣ maskPolynomial C)
      (hq : cyclotomic Q ℤ ∣ maskPolynomial C) (hr : cyclotomic R ℤ ∣ maskPolynomial C)
      (ht : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial C) : Tiles _ C ∧ Tiles _ D := by
    rcases hQR.lt_or_gt with hlt | hlt
    · exact tiles_both_balanced_pure_lows_and_top Nat.prime_two hQ hR
        hQ2 hlt C D hc hs h2 hq hr ht lower.periodR
    · exact tiles_both_balanced_small_singleton_low_odd_zeros_and_top Nat.prime_two hQ hR
        hQ2 hR2.ne hlt C D hc hs h2 hq ht lower.omitR
  by_cases h2A : cyclotomic 2 ℤ ∣ maskPolynomial A
  · by_cases h2B : cyclotomic 2 ℤ ∣ maskPolynomial B
    · by_cases hQA : cyclotomic Q ℤ ∣ maskPolynomial A
      · exact Or.inl (allLow A B h hs h2A hQA hAR hAt)
      · by_cases hQB : cyclotomic Q ℤ ∣ maskPolynomial B
        · exact Or.inl (allLow B A (isSpectrum_swap h) (h.1.trans hs) h2B hQB hBR hBt).symm
        · exact Or.inl (tiles_both_balanced_same_missing_large Nat.prime_two hQ hR
            hQ2 hR2.ne hQR hQ2 A B h hs h2A hQA hQB hBt
            lower.periodTwo lower.periodR lower.periodQ.spectralTile)
    · exact Or.inr (Or.inr h2B)
  · exact Or.inr (Or.inl h2A)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_squared_balanced_uniform_Q_no_genuine_board_R_periodic
#print axioms FugledeP2Q2R.tiles_both_even_squared_both_top_two_low_dispatch
