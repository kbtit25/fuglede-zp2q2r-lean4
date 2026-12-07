module

public import LoneTopActualLines
public import TopCellCoverage
public import BothFullSingletonClosure
public import LoneTopLargeMissingPrime
public import SwappedPrimeCoordinates

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- For a tetrahedral low image the actual singleton step is forbidden
at every occupied B point. A zero of B at the primitive order and an
odd missing pure mode on A make the perpendicular rectangle force
periodicity in the other squared direction. -/
theorem tetrahedral_top_zero_forces_period_of_missing_square_low
    {P Q R p r : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPR : P ≠ R) (hQR : Q ≠ R)
    (hd : (p = P ∧ r = Q) ∨ (p = Q ∧ r = P)) (hr3 : 3 ≤ r)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hmiss : ¬cyclotomic r ℤ ∣ maskPolynomial A)
    (htetra : IsType2Tetrahedron (lowTriple P Q R '' (↑B : Set _))) :
    ∀ a ∈ B, ∀ s : ZMod (P^2*Q^2*R), p • s = 0 → a+s ∈ B := by
  let n := P^2*Q^2*R
  let w : ZMod n := (P^2*Q^2 : ℕ)
  have hw : addOrderOf w = R := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left R (P^2*Q^2))
    rw [Nat.mul_div_cancel _ hR.pos] at he
    exact he
  have hw0 : R • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw])
  have hwP : (lowTriple P Q R w).1 = 0 := by
    simp only [lowTriple,w,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,map_natCast,
      ZMod.natCast_self,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hwQ : (lowTriple P Q R w).2.1 = 0 := by
    simp only [lowTriple,w,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,map_natCast,
      ZMod.natCast_self,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hwR : (lowTriple P Q R w).2.2 ≠ 0 := by
    intro hz
    have hdv : R ∣ P^2*Q^2 := (ZMod.natCast_eq_zero_iff _ R).mp
      (by simpa only [lowTriple,w,map_natCast] using hz)
    rcases hR.dvd_mul.mp hdv with hRP | hRQ
    · exact hPR (((Nat.dvd_prime hP).mp (hR.dvd_of_dvd_pow hRP)).resolve_left hR.ne_one).symm
    · exact hQR (((Nat.dvd_prime hQ).mp (hR.dvd_of_dvd_pow hRQ)).resolve_left hR.ne_one).symm
  intro a ha s hs
  have hwrong : a+w ∉ B := by
    intro haw
    have hp : (lowTriple P Q R (a+w)).1 = (lowTriple P Q R a).1 := by
      rw [lowTriple_add,Prod.fst_add,hwP,add_zero]
    have hq : (lowTriple P Q R (a+w)).2.1 = (lowTriple P Q R a).2.1 := by
      rw [lowTriple_add,Prod.snd_add,Prod.fst_add,hwQ,add_zero]
    have he := singleton_coordinate_unique_in_tetrahedron
      (lowTriple P Q R '' (↑B : Set _)) htetra (lowTriple P Q R (a+w)) (lowTriple P Q R a)
      ⟨a+w,haw,rfl⟩ ⟨a,ha,rfl⟩ hp hq
    apply hwR
    rw [lowTriple_add, Prod.snd_add, Prod.snd_add] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hdirs : (p = P ∧ R = Q ∧ r = R) ∨ (p = P ∧ R = R ∧ r = Q) ∨
      (p = Q ∧ R = R ∧ r = P) :=
    hd.elim (fun hp => Or.inr (Or.inl ⟨hp.1,rfl,hp.2⟩))
      (fun hp => Or.inr (Or.inr ⟨hp.1,rfl,hp.2⟩))
  exact member_shift_of_binary_rectangle_forbidden_opposite B a s w ha hwrong
    (top_zero_missing_odd_prime_implies_rectangle hP hQ hR hdirs hr3 A B h hTopB hmiss
      s w hs hw0 a)

/-- At balanced odd size, the missing-low-P signature allows no
non-planar cross: its sharper line bound is already below PQR. Thus
the remaining tetrahedral alternative is Q-periodic. -/
theorem Q_period_of_balanced_lone_top_missing_P
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hR3 : 3 ≤ R) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hcard : A.card = P*Q*R)
    (hTopA : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hmissP : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    ∀ a ∈ B, ∀ s : ZMod (P^2*Q^2*R), Q • s = 0 → a+s ∈ B := by
  have hBcard : B.card = P*Q*R := h.1.trans hcard
  have hB : B.Nonempty := Finset.card_pos.mp
    (hBcard.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  rcases (lowTriple_geometry_of_missing_top hP hQ hR A B h hTopA hB).resolve_left
    (fun hn => hn hplane) with hcross | htetra
  · have hvQ : ¬Q^2 ∣ A.card := by
      rw [hcard,pow_two,show P*Q*R = Q*(P*R) by ring]
      intro hdiv
      have he := (Nat.mul_dvd_mul_iff_left hQ.pos).mp hdiv
      rcases hQ.dvd_mul.mp he with hh | hh
      · exact hPQ (((Nat.dvd_prime hP).mp hh).resolve_left hQ.ne_one).symm
      · exact hQR (((Nat.dvd_prime hR).mp hh).resolve_left hQ.ne_one)
    have hcap := spectral_cross_card_le_of_missing_P hP hQ hR hP3 hPQ hPR hQR
      A B h hvQ hmissP hTopB hplane hcross
    have hbound : R+2*P-1 < P*R := by
      have hp : 1 + (P-1) = P := by omega
      have he : P*R = R + (P-1)*R := by
        calc
          P*R = (1+(P-1))*R := congrArg (fun x : ℕ => x*R) hp.symm
          _ = _ := by rw [add_mul, one_mul]
      have hlt := Nat.mul_le_mul_left (P-1) hR3
      omega
    have hh := Nat.mul_lt_mul_of_pos_left hbound hQ.pos
    rw [show Q*(P*R) = P*Q*R by ring, ← hBcard] at hh
    exact (hh.not_ge hcap).elim
  · exact tetrahedral_top_zero_forces_period_of_missing_square_low hP hQ hR hPR hQR
      (Or.inr ⟨rfl,rfl⟩) hP3 A B h hTopB hmissP htetra

theorem transportCyclicSet_torsion_period_iff {m n : ℕ} (hm : m = n)
    (B : Finset (ZMod m)) (p : ℕ) :
    (∀ b ∈ B, ∀ s : ZMod m, p • s = 0 → b+s ∈ B) ↔
    (∀ b ∈ transportCyclicSet hm B, ∀ s : ZMod n,
      p • s = 0 → b+s ∈ transportCyclicSet hm B) := by
  subst n
  simp only [transportCyclicSet_rfl]

theorem P_period_of_balanced_lone_top_missing_Q
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ3 : 3 ≤ Q) (hR3 : 3 ≤ R) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hcard : A.card = P*Q*R)
    (hTopA : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hmissQ : ¬cyclotomic Q ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    ∀ a ∈ B, ∀ s : ZMod (P^2*Q^2*R), P • s = 0 → a+s ∈ B := by
  have he : P^2*Q^2*R = Q^2*P^2*R := by ring
  let : NeZero (Q^2*P^2*R) := ⟨fun hz => (NeZero.ne (P^2*Q^2*R)) (he.trans hz)⟩
  apply (transportCyclicSet_torsion_period_iff he B P).mpr
  exact Q_period_of_balanced_lone_top_missing_P hQ hP hR hQ3 hR3 hPQ.symm hQR hPR
    (transportCyclicSet he A) (transportCyclicSet he B)
    ((transportCyclicSet_spectrum he A B).mpr h)
    (by simpa only [transportCyclicSet_card,mul_comm Q P] using hcard)
    (by simpa only [transportCyclicSet_mask,← he] using hTopA)
    (by simpa only [transportCyclicSet_mask,← he] using hTopB)
    (by simpa only [transportCyclicSet_mask] using hmissQ)
    (noPlane_swap_squared_primes B he hplane)

/-- For either missing pure squared-prime mode, the balanced
odd lone-top signature reduces to a true subgroup period. The
two conditional inputs are exact lower-group packets. -/
theorem tiles_both_balanced_lone_top_missing_a_pure_square_low
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hQ3 : 3 ≤ Q) (hR3 : 3 ≤ R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hcard : A.card = P*Q*R)
    (hTopA : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hmissing : (¬cyclotomic P ℤ ∣ maskPolynomial A) ∨ (¬cyclotomic Q ℤ ∣ maskPolynomial A))
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hPlower : PeriodicDescentInputs (P*Q^2*R))
    (hQlower : PeriodicDescentInputs (P^2*Q*R)) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  have hB : B.Nonempty := Finset.card_pos.mp
    ((h.1.trans hcard).symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  rcases hmissing with hp | hq
  · have hper := Q_period_of_balanced_lone_top_missing_P hP hQ hR hP3 hR3 hPQ hPR hQR
      A B h hcard hTopA hTopB hp hplane
    exact (tiles_both_of_torsion_closure_of_eq hQ.pos (by ring) B A hB (isSpectrum_swap h)
      hper hQlower.spectralTile hQlower.commonComplement).symm
  · have hper := P_period_of_balanced_lone_top_missing_Q hP hQ hR hQ3 hR3 hPQ hPR hQR
      A B h hcard hTopA hTopB hq hplane
    exact (tiles_both_of_torsion_closure_of_eq hP.pos (by ring) B A hB (isSpectrum_swap h)
      hper hPlower.spectralTile hPlower.commonComplement).symm

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tetrahedral_top_zero_forces_period_of_missing_square_low

#print axioms FugledeP2Q2R.Q_period_of_balanced_lone_top_missing_P

#print axioms FugledeP2Q2R.P_period_of_balanced_lone_top_missing_Q
#print axioms FugledeP2Q2R.tiles_both_balanced_lone_top_missing_a_pure_square_low
