module
public import OddBalancedBothTopOneSingletonDoubleZero
public import OddSingletonActualSplit
public import BalancedBothTopPure
public import SingletonPeriodicModes
public import SingletonTwoPartSizes

public section
open Polynomial
namespace FugledeP2Q2R

private theorem absent_square_at_balanced_size {P Q R : ℕ} (hP : Nat.Prime P)
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPQ : P ≠ Q) (hPR : P ≠ R) :
    ¬P^2 ∣ P*Q*R := by
  rw [pow_two,mul_assoc P Q R]
  intro he
  exact hP.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right ((Nat.coprime_primes hP hR).mpr hPR))
    (Nat.dvd_of_mul_dvd_mul_left hP.pos he)

private theorem square_mode_forbidden_by_low {n p : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod n)) (hval : ¬p^2 ∣ A.card)
    (hmode : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (p^2) ℤ ∣ maskPolynomial A := by
  intro hhi
  have hd := card_dvd_of_prime_power_modes hp A ({0,1} : Finset ℕ) (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa only [zero_add,pow_one] using hmode
    · exact hhi)
  exact hval (by simpa using hd)

/-- In the mixed-line branch, the odd Q direction forces the R-period
even when the other squared prime is two. The mate already has a CRT
rectangle complement; for the R-quotient no common-complement input
is needed. -/
theorem tiles_both_balanced_two_tops_of_nonzero_singleton_and_double_square_right_odd
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hQodd : 2 < Q) (hRodd : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : ¬cyclotomic R ℤ ∣ maskPolynomial A)
    (hAd : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  let n := P^2*Q^2*R
  have hPn : P ∣ n := ⟨P*Q^2*R,by dsimp [n]; ring⟩
  have hQn : Q ∣ n := ⟨P^2*Q*R,by dsimp [n]; ring⟩
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    periodic_parts_of_primitive_zero_and_missing_odd_singleton hP hQ hR A B h hRodd hAR hBt
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · have hp := opposite_pure_mode_of_nonempty_prime_part hP hPn A B D h
        (hu ▸ Finset.subset_union_left) hd hD
      have hq := opposite_pure_mode_of_nonempty_prime_part hQ hQn A B E h
        (hu ▸ Finset.subset_union_right) he hE
      have hPval := absent_square_at_balanced_size hP hQ hR hPQ hPR
      have hQval : ¬Q^2 ∣ P*Q*R := by
        rw [mul_comm P Q]
        exact absent_square_at_balanced_size hQ hP hR hPQ.symm hQR
      obtain ⟨T,hT,hPT,hQT,htile⟩ := balanced_low_digit_rectangle_complement
        hP hQ hR hPQ hPR hQR A B h hs
        (square_mode_forbidden_by_low hP A (hs.symm ▸ hPval) hp)
        (square_mode_forbidden_by_low hQ A (hs.symm ▸ hQval) hq) hAd
      have hpT : ¬P^2 ∣ T.card := by
        intro hz
        rw [hT] at hz
        exact hPval (dvd_mul_of_dvd_left hz R)
      have hqT : ¬Q^2 ∣ T.card := by
        intro hz
        rw [hT] at hz
        exact hQval (dvd_mul_of_dvd_left hz R)
      have hPB2 := (tile_or_complement_has_divisor_mode B T htile
        ((Nat.dvd_mul_right (P^2) (Q^2)).trans (Nat.dvd_mul_right _ R))
        (show 1 < P^2 by nlinarith [hP.two_le])).resolve_right
        (square_mode_forbidden_by_low hP T hpT hPT)
      have hQB2 := (tile_or_complement_has_divisor_mode B T htile
        ((Nat.dvd_mul_left (Q^2) (P^2)).trans (Nat.dvd_mul_right _ R))
        (show 1 < Q^2 by nlinarith [hQ.two_le])).resolve_right
        (square_mode_forbidden_by_low hQ T hqT hQT)
      have hpB : ¬cyclotomic P ℤ ∣ maskPolynomial B := fun hp =>
        square_mode_forbidden_by_low hP B ((h.1.trans hs).symm ▸ hPval) hp hPB2
      have hqB : ¬cyclotomic Q ℤ ∣ maskPolynomial B := fun hq =>
        square_mode_forbidden_by_low hQ B ((h.1.trans hs).symm ▸ hQval) hq hQB2
      let t : ZMod n := (n/P : ℕ)
      have ht : addOrderOf t = P := addOrderOf_cast_cofactor hPn
      have ht0 : P • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
      have hper : ∀ a ∈ A, ∀ s : ZMod n, R • s = 0 → a+s ∈ A := by
        intro a ha s hss
        have hnot : a+t ∉ A := by
          intro hat
          have hneq : a+t ≠ a := by
            intro he
            have hz : t = 0 := add_left_cancel (he.trans (add_zero a).symm)
            rw [hz,addOrderOf_zero] at ht
            exact hP.ne_one ht.symm
          exact hpB (by simpa only [add_sub_cancel_left,ht] using
            isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) (a+t) hat a ha hneq)
        have he := top_zero_missing_odd_prime_implies_rectangle hP hQ hR
          (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) hQodd B A (isSpectrum_swap h) hAt hqB t s ht0 hss a
        rw [add_right_comm a t s,add_comm (indicator A (a+t))] at he
        exact member_shift_of_binary_rectangle_forbidden_opposite A a s t ha hnot he
      let m := P^2*Q^2
      let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hQ.ne_zero)⟩
      let : NeZero R := ⟨hR.ne_zero⟩
      let C := A.image (ZMod.castHom (Nat.dvd_mul_right m R) (ZMod m))
      have hC : C.Nonempty := hA.image _
      have hCA : A = fiberPreimage (k := R) C := eq_fiberPreimage_of_torsion_closure A hper
      have h' : IsSpectrum (m*R) (fiberPreimage (k := R) C) B := hCA ▸ h
      have hSC : Spectral m C :=
        ⟨actualSlice B 0, isSpectrum_swap (isSpectrum_actual_periodic_slice C B hC h' 0)⟩
      exact ⟨hCA.symm ▸ tiles_fiberPreimage (k := R) C (hRlow C hC hSC),⟨T,htile⟩⟩
    · have he : D = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp he,Finset.union_empty] at hu
      exact (tiles_both_of_torsion_closure_of_eq hP.pos
        (show n = (P*Q^2*R)*P by dsimp [n]; ring) B A hB (isSpectrum_swap h) (he ▸ hD)
        hPlow.spectralTile hPlow.commonComplement).symm
  · have he : E = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hu
    exact (tiles_both_of_torsion_closure_of_eq hQ.pos
      (show n = (P^2*Q*R)*Q by dsimp [n]; ring) B A hB (isSpectrum_swap h) (he ▸ hE)
      hQlow.spectralTile hQlow.commonComplement).symm

/-- The complete balanced signature with two primitive zeros and at
least one nonzero singleton mode, allowing the P-square to be even.
The R-quotient only needs spectral-to-tiling: in that branch the
opposite member is tiled by the explicit digit rectangle. -/
theorem tiles_both_balanced_two_tops_with_nonzero_singleton_right_odd
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hQodd : 2 < Q) (hRodd : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hOne : (¬cyclotomic R ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic R ℤ ∣ maskPolynomial B))
    (hPlow : PeriodicDescentInputs (P*Q^2*R))
    (hQlow : PeriodicDescentInputs (P^2*Q*R))
    (hRlow : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have one (C D : Finset (ZMod (P^2*Q^2*R))) (hc : IsSpectrum _ C D)
      (hcard : C.card = P*Q*R) (hCt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial C)
      (hDt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial D)
      (hCR : ¬cyclotomic R ℤ ∣ maskPolynomial C) :
      Tiles _ C ∧ Tiles _ D := by
    by_cases hCd : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial C
    · exact tiles_both_balanced_both_primitive_zero_nonzero_singleton_and_double_zero
        hP hQ hR hPQ hPR hQR hRodd C D hc hcard hCt hDt hCR hCd
        hPlow.spectralTile hQlow.spectralTile hPlow.commonComplement hQlow.commonComplement
    · exact tiles_both_balanced_two_tops_of_nonzero_singleton_and_double_square_right_odd
        hP hQ hR hPQ hPR hQR hQodd hRodd C D hc hcard hCt hDt hCR hCd
        hPlow hQlow hRlow
  rcases hOne with hAR | hBR
  · exact one A B h hs hAt hBt hAR
  · exact (one B A (isSpectrum_swap h) (h.1.trans hs) hBt hAt hBR).symm

/-- Balanced size 2QR in 4Q²R, when both primitive modes vanish and at
least one singleton coefficient is nonzero. -/
theorem tiles_both_even_squared_balanced_both_top_one_singleton
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQR : Q ≠ R) (hQ2 : 2 < Q) (hR2 : 2 < R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hAt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hOne : (¬cyclotomic R ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic R ℤ ∣ maskPolynomial B))
    (hPlow : PeriodicDescentInputs (2*Q^2*R))
    (hQlow : PeriodicDescentInputs (2^2*Q*R))
    (hRlow : ∀ C : Finset (ZMod (2^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B :=
  tiles_both_balanced_two_tops_with_nonzero_singleton_right_odd
    Nat.prime_two hQ hR hQ2.ne hR2.ne hQR hQ2 hR2
    A B h hs hAt hBt hOne hPlow hQlow hRlow

end FugledeP2Q2R
#print axioms FugledeP2Q2R.tiles_both_balanced_two_tops_of_nonzero_singleton_and_double_square_right_odd
#print axioms FugledeP2Q2R.tiles_both_balanced_two_tops_with_nonzero_singleton_right_odd
#print axioms FugledeP2Q2R.tiles_both_even_squared_balanced_both_top_one_singleton
