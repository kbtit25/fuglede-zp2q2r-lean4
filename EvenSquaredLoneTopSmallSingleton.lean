module

public import OddBalancedSmallSingletonLoneTop
public import OddBalancedLargestSingletonZeroSide
public import OddSingletonBalancedTrace
public import OddSingletonActualSplit
public import LoneTopTetraPeriodic

/-! Balanced low-two-zero lone-top at the squared-two coordinate,
with the singleton prime smaller than the other squared prime. -/

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

private theorem exists_not_two_values {U : Type*} [Fintype U]
    (hU : 2 < Fintype.card U) (x y : U) : ∃ z : U, z ≠ x ∧ z ≠ y := by
  classical
  by_contra! h
  have hh : (Finset.univ : Finset U) ⊆ {x,y} := by
    intro z _
    by_cases hz : z = x
    · exact Finset.mem_insert.mpr (Or.inl hz)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h z hz)))
  have hle := Finset.card_le_card hh
  have hc : ({x,y} : Finset U).card ≤ 2 := by
    by_cases he : x=y
    · simp [he]
    · simp [he]
  rw [Finset.card_univ] at hle
  exact hU.not_ge (hle.trans hc)

/-- For a balanced lone-top pair outside low coordinate planes, nonzero
singleton mode on A forces nonzero singleton mode on B as well. A
hypothetical uniform singleton marginal on B would fill the noncentral
layers of its cross, giving an actual singleton difference in B. -/
theorem balanced_lone_top_nonzero_singleton_forces_partner_nonzero_singleton
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hR3 : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAt : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hAR : ¬cyclotomic R ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    ¬cyclotomic R ℤ ∣ maskPolynomial B := by
  classical
  intro hBR
  let : NeZero R := ⟨hR.ne_zero⟩
  let n := P^2*Q^2*R
  have hcard := h.1.trans hs
  have hB : B.Nonempty := Finset.card_pos.mp
    (hcard.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hOcc (z : ZMod R) : ∃ b ∈ B, (lowTriple P Q R b).2.2 = z := by
    let hr : R ∣ n := Nat.dvd_mul_left _ _
    let F := B.filter (fun b => (lowTriple P Q R b).2.2 = z)
    have hc := card_eq_prime_mul_residueCount hR B hr hBR z
    change B.card = R*F.card at hc
    rw [hcard,mul_comm (P*Q) R] at hc
    have hF : F.card = P*Q := (Nat.eq_of_mul_eq_mul_left hR.pos hc).symm
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (hF.symm ▸ Nat.mul_pos hP.pos hQ.pos)
    exact ⟨b,(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2⟩
  have hRcard : 2 < Fintype.card (ZMod R) := by rw [ZMod.card]; omega
  rcases (lowTriple_geometry_of_missing_top hP hQ hR A B h hAt hB).resolve_left
    (fun h => h hplane) with ⟨c,hc⟩ | htet
  · have hcross b (hb : b ∈ B) := hc (lowTriple P Q R b) ⟨b,hb,rfl⟩
    let w : ZMod n := (P^2*Q^2 : ℕ)
    have hw : addOrderOf w = R := by
      have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left R (P^2*Q^2))
      rw [Nat.mul_div_cancel _ hR.pos] at he
      exact he
    have hwP : (lowTriple P Q R w).1 = 0 := by
      simp only [lowTriple,w,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,map_natCast,
        ZMod.natCast_self,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    have hwQ : (lowTriple P Q R w).2.1 = 0 := by
      simp only [lowTriple,w,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,map_natCast,
        ZMod.natCast_self,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    obtain ⟨z,hz0,hz1⟩ := exists_not_two_values hRcard c.2.2
      (c.2.2-(lowTriple P Q R w).2.2)
    obtain ⟨b,hb,hbz⟩ := hOcc z
    have hbr : (lowTriple P Q R b).2.2 ≠ c.2.2 := hbz.symm ▸ hz0
    have hpair := (hcross b hb).resolve_right (fun h => h.elim
      (fun hp => hbr hp.2) (fun hq => hbr hq.2))
    have hyP : (lowTriple P Q R (b+w)).1 = c.1 := by
      rw [lowTriple_add,Prod.fst_add,hwP,add_zero,hpair.1]
    have hyQ : (lowTriple P Q R (b+w)).2.1 = c.2.1 := by
      rw [lowTriple_add,Prod.snd_add,Prod.fst_add,hwQ,add_zero,hpair.2]
    have hyR : (lowTriple P Q R (b+w)).2.2 ≠ c.2.2 := by
      rw [lowTriple_add,Prod.snd_add,Prod.snd_add,hbz]
      exact fun hx => hz1 (eq_sub_of_add_eq hx)
    have hy := balanced_cross_singleton_zero_fills_noncentral_layers hP hQ hR hPQ hPR hQR
      B hcard hBR c hcross (b+w) hyP hyQ hyR
    have hne : b+w ≠ b := by
      intro he
      have hw0 : w = 0 := add_left_cancel (he.trans (add_zero b).symm)
      rw [hw0,addOrderOf_zero] at hw
      exact hR.ne_one hw.symm
    exact hAR (by
      simpa only [add_sub_cancel_left,hw] using
        isSpectrum_difference_forces_cyclotomic A B h (b+w) hy b hb hne)
  · obtain ⟨p₀,p₁,q₀,q₁,r₀,r₁,_,_,_,ht⟩ := htet
    obtain ⟨z,hz0,hz1⟩ := exists_not_two_values hRcard r₀ r₁
    obtain ⟨b,hb,hbz⟩ := hOcc z
    rcases ht (lowTriple P Q R b) ⟨b,hb,rfl⟩ with h0 | h1 | h2 | h3
    · exact hz0 (hbz.symm.trans (congrArg (fun u : ZMod P × ZMod Q × ZMod R => u.2.2) h0))
    · exact hz1 (hbz.symm.trans (congrArg (fun u : ZMod P × ZMod Q × ZMod R => u.2.2) h1))
    · exact hz1 (hbz.symm.trans (congrArg (fun u : ZMod P × ZMod Q × ZMod R => u.2.2) h2))
    · exact hz0 (hbz.symm.trans (congrArg (fun u : ZMod P × ZMod Q × ZMod R => u.2.2) h3))

/-- The balanced lone-top nonzero-singleton case outside coordinate
planes has an actual P or Q period on B, with no ordering restriction. -/
theorem balanced_lone_top_nonzero_singleton_has_prime_period
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hR3 : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAt : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : ¬cyclotomic R ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → b+t ∈ B) ∨
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), Q • t = 0 → b+t ∈ B) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hB : B.Nonempty := Finset.card_pos.mp
    ((h.1.trans hs).symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hBR := balanced_lone_top_nonzero_singleton_forces_partner_nonzero_singleton
    hP hQ hR hPQ hPR hQR hR3 A B h hs hAt hAR hplane
  have hAmix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
    rcases double_square_mode_or_low_coordinate_plane hP hQ hR A B h hB hAt with hm | ⟨u,hu⟩ | ⟨v,hv⟩
    · exact hm
    · obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hplane.1 u
      exact (hne (hu b hb)).elim
    · obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hplane.2.1 v
      exact (hne (hv b hb)).elim
  obtain ⟨D,E,hDE,hU,hDp,hEq⟩ :=
    periodic_parts_of_primitive_zero_and_missing_odd_singleton hP hQ hR A B h hR3 hAR hBt
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · exfalso
      have hp : P ∣ P^2*Q^2*R := ⟨P*Q^2*R,by ring⟩
      have hq : Q ∣ P^2*Q^2*R := ⟨P^2*Q*R,by ring⟩
      exact no_mixed_prime_parts_of_balanced_odd_singleton_nonzero hP hQ hR hPQ hPR hQR hp hq
        A B D E h hs hd he hDE hU hDp hEq hAmix hBR
    · have hD : D = B := by simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hU
      exact Or.inl (hD ▸ hDp)
  · have hE : E = B := by simpa [Finset.not_nonempty_iff_eq_empty.mp hd] using hU
    exact Or.inr (hE ▸ hEq)

/-- All balanced lone-top squared-two signatures with A[2] zero and
R<Q reduce to the named lower tiling and periodic descent inputs. -/
theorem tiles_both_even_squared_balanced_lone_top_zero_two_small_singleton
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hR2 : 2 < R) (hRQ : R < Q)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hAt : ¬cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : cyclotomic 2 ℤ ∣ maskPolynomial A)
    (h2low : PeriodicDescentInputs (2*Q^2*R))
    (hQlow : PeriodicDescentInputs (2^2*Q*R))
    (hRlow : ∀ C : Finset (ZMod (2^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have hQ2 := hR2.trans hRQ
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hQ.pos) hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  by_cases hplane : NoCoordPlane (lowTriple 2 Q R '' (↑B : Set _))
  · by_cases hAR : cyclotomic R ℤ ∣ maskPolynomial A
    · by_cases hAQ : cyclotomic Q ℤ ∣ maskPolynomial A
      · exact tiles_both_balanced_small_singleton_lone_top_low_zeros Nat.prime_two hQ hR
          hQ2.ne hR2.ne hRQ A B h hs hA2 hAQ hAt h2low.spectralTile hQlow.spectralTile
      · have hp := P_period_of_balanced_lone_top_missing_Q Nat.prime_two hQ hR
          hQ2 hR2 hQ2.ne hR2.ne hRQ.ne.symm A B h hs hAt hBt hAQ hplane
        exact (tiles_both_of_torsion_closure_of_eq (by decide : 0 < 2)
          (show 2^2*Q^2*R = (2*Q^2*R)*2 by ring) B A hB (isSpectrum_swap h)
          hp h2low.spectralTile h2low.commonComplement).symm
    · rcases balanced_lone_top_nonzero_singleton_has_prime_period Nat.prime_two hQ hR
        hQ2.ne hR2.ne hRQ.ne.symm hR2 A B h hs hAt hBt hAR hplane with hp | hq
      · exact (tiles_both_of_torsion_closure_of_eq (by decide : 0 < 2)
          (show 2^2*Q^2*R = (2*Q^2*R)*2 by ring) B A hB (isSpectrum_swap h)
          hp h2low.spectralTile h2low.commonComplement).symm
      · exact (tiles_both_of_torsion_closure_of_eq hQ.pos
          (show 2^2*Q^2*R = (2^2*Q*R)*Q by ring) B A hB (isSpectrum_swap h)
          hq hQlow.spectralTile hQlow.commonComplement).symm
  · exact tiles_both_of_one_low_plane Nat.prime_two hQ hR A B hA h hplane
      h2low.spectralTile hQlow.spectralTile hRlow

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_lone_top_nonzero_singleton_forces_partner_nonzero_singleton
#print axioms FugledeP2Q2R.balanced_lone_top_nonzero_singleton_has_prime_period
#print axioms FugledeP2Q2R.tiles_both_even_squared_balanced_lone_top_zero_two_small_singleton
