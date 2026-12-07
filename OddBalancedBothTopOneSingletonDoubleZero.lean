module

public import OddSingletonJointLineHomogeneity
public import OddSingletonBalancedTrace
public import LoneTopPeriodicClosure

/-! The balanced both-primitive-zero signature with a nonzero singleton
mode and a zero double-square mode on the same member. -/

public section
open Polynomial

namespace FugledeP2Q2R

/-- Each actual low cell of the opposite member has prime-divisible mass.
In the nonempty cell, opposing line parts cannot both occur, including
when their chosen representatives have different singleton coordinates. -/
theorem joint_square_low_cell_mass_dvd_of_actual_odd_singleton_split {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hp : P ∣ P^2*Q^2*R) (hq : Q ∣ P^2*Q^2*R)
    (A B D E : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hAR : ¬cyclotomic R ℤ ∣ maskPolynomial A)
    (hDE : Disjoint D E) (hU : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → b+t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod (P^2*Q^2*R), Q • t = 0 → b+t ∈ E)
    (x : ZMod P) (y : ZMod Q) :
    let z := (B.filter fun b => ZMod.castHom hp (ZMod P) b = x ∧
      ZMod.castHom hq (ZMod Q) b = y).card
    P ∣ z ∨ Q ∣ z := by
  classical
  let n := P^2*Q^2*R
  let f := ZMod.castHom hp (ZMod P)
  let g := ZMod.castHom hq (ZMod Q)
  have hD : D ⊆ B := hU ▸ Finset.subset_union_left
  have hE : E ⊆ B := hU ▸ Finset.subset_union_right
  have hQ2 : Q^2 ∣ n := ⟨P^2*R,by dsimp [n]; ring⟩
  have hP2 : P^2 ∣ n := ⟨Q^2*R,by dsimp [n]; ring⟩
  by_cases he : ∃ b ∈ E, f b = x ∧ g b = y
  · right
    obtain ⟨b0,hb0,hx0,hy0⟩ := he
    apply single_square_joint_cell_dvd_of_t_line hP hQ hPQ hp hq hQ2 B x y
    intro b hb hx hy t ht
    have hbE : b ∈ E := (Finset.mem_union.mp (hU.symm ▸ hb)).resolve_left (fun hbD =>
      odd_singleton_native_parts_do_not_share_cell hP hQ hR hPQ hPR hQR hp hq
        A B D E h hAR hD hE hDE hDp hEq hbD hb0 (hx0.trans hx.symm) (hy0.trans hy.symm))
    exact hE (hEq b hbE t ht)
  · left
    have hdiv : P ∣ (B.filter fun b => g b = y ∧ f b = x).card := by
      apply single_square_joint_cell_dvd_of_t_line hQ hP hPQ.symm hq hp hP2 B y x
      intro b hb hy hx t ht
      have hbD : b ∈ D := (Finset.mem_union.mp (hU.symm ▸ hb)).resolve_right
        (fun hbE => he ⟨b,hbE,hx,hy⟩)
      exact hD (hDp b hbD t ht)
    simpa only [f,g,and_comm] using hdiv

/-- An arbitrary geometrically prime-divisible cell grid cannot be the
opposite member of a mixed balanced periodic split. Rank integrality
supplies R-divisibility at every actual cell. -/
theorem no_balanced_mixed_prime_parts_of_prime_divisible_cells {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] [NeZero P] [NeZero Q]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hp : P ∣ P^2*Q^2*R) (hq : Q ∣ P^2*Q^2*R)
    (A B D E : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hd : D.Nonempty) (he : E.Nonempty) (hDE : Disjoint D E) (hU : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → b+t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod (P^2*Q^2*R), Q • t = 0 → b+t ∈ E)
    (hcell : ∀ (x : ZMod P) (y : ZMod Q),
      let z := (A.filter fun b => ZMod.castHom hp (ZMod P) b = x ∧
        ZMod.castHom hq (ZMod Q) b = y).card
      P ∣ z ∨ Q ∣ z) : False := by
  classical
  have hD : D ⊆ B := hU ▸ Finset.subset_union_left
  have hE : E ⊆ B := hU ▸ Finset.subset_union_right
  have hcomp : B \ D = E := by rw [← hU,Finset.union_sdiff_cancel_left hDE]
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  obtain ⟨c,hc⟩ := (both_prime_parts_dvd_of_periodic_split hP hQ hPQ hp hq
    A B D E h hd he hDE hU hDp hEq).1
  have hc0 : 0 < c := by
    by_contra! hn
    have hc' : c = 0 := Nat.eq_zero_of_le_zero hn
    exact (Finset.card_pos.mpr hd).ne' (by rw [hc,hc',mul_zero])
  have hc_lt : c < R := by
    have hsum : D.card + E.card = P*Q*R := by
      rw [← Finset.card_union_of_disjoint hDE,hU,h.1,hs]
    have hlt : D.card < P*Q*R := hsum ▸ Nat.lt_add_of_pos_right (Finset.card_pos.mpr he)
    rw [hc] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hPc := opposite_pure_mode_of_nonempty_prime_part hP hp A B D h hD hd hDp
  have hQc := opposite_pure_mode_of_nonempty_prime_part hQ hq A B E h hE he hEq
  have hcR : R.Coprime c := hR.coprime_iff_not_dvd.mpr
    (fun hdvd => hc_lt.not_ge (Nat.le_of_dvd hc0 hdvd))
  apply no_actual_scaled_prime_grid (d := R) (g := 1) hP hQ hPQ hp hq hR.pos
    ((Nat.coprime_primes hP hR).mpr hPR) ((Nat.coprime_primes hQ hR).mpr hQR)
    hQ.one_lt (fun he => hP.ne_one (Nat.dvd_one.mp he)) A (hs.trans (by ring)) hPc hQc
  intro x y
  have hr := joint_prime_cell_rank_divisibility hp hq A B D h hA hD hDp
    (by simpa only [hcomp] using hEq) x y
  rw [hc,hs] at hr
  exact ⟨hcell x y,hcR.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left
    (Nat.mul_pos hP.pos hQ.pos) (by simpa only [mul_assoc] using hr))⟩

/-- With both primitive zeros and with A[R] nonzero but its double-square
mode zero, at least one of the actual members has a genuine P or Q period. -/
theorem balanced_both_primitive_zero_nonzero_singleton_and_double_zero_has_period
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hR3 : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : ¬ cyclotomic R ℤ ∣ maskPolynomial A)
    (hAmix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    (∀ a ∈ A, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → a+t ∈ A) ∨
    (∀ a ∈ A, ∀ t : ZMod (P^2*Q^2*R), Q • t = 0 → a+t ∈ A) ∨
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → b+t ∈ B) ∨
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), Q • t = 0 → b+t ∈ B) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  have hp : P ∣ P^2*Q^2*R := ⟨P*Q^2*R,by ring⟩
  have hq : Q ∣ P^2*Q^2*R := ⟨P^2*Q*R,by ring⟩
  obtain ⟨D,E,hDE,hU,hDp,hEq⟩ :=
    periodic_parts_of_primitive_and_double_square_zero hP hQ hR A hAmix hAt
  obtain ⟨F,G,hFG,hV,hFp,hGq⟩ :=
    periodic_parts_of_primitive_zero_and_missing_odd_singleton hP hQ hR A B h hR3 hAR hBt
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · by_cases hf : F.Nonempty
      · by_cases hg : G.Nonempty
        · exfalso
          exact no_balanced_mixed_prime_parts_of_prime_divisible_cells hP hQ hR hPQ hPR hQR hp hq
            B A D E (isSpectrum_swap h) (h.1.trans hs) hd he hDE hU hDp hEq
            (joint_square_low_cell_mass_dvd_of_actual_odd_singleton_split
              hP hQ hR hPQ hPR hQR hp hq A B F G h hAR hFG hV hFp hGq)
        · have hF : F = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp hg,Finset.union_empty] at hV
          exact Or.inr (Or.inr (Or.inl (hF ▸ hFp)))
      · have hG : G = B := by rwa [Finset.not_nonempty_iff_eq_empty.mp hf,Finset.empty_union] at hV
        exact Or.inr (Or.inr (Or.inr (hG ▸ hGq)))
    · have hD : D = A := by rwa [Finset.not_nonempty_iff_eq_empty.mp he,Finset.union_empty] at hU
      exact Or.inl (hD ▸ hDp)
  · have hE : E = A := by rwa [Finset.not_nonempty_iff_eq_empty.mp hd,Finset.empty_union] at hU
    exact Or.inr (Or.inl (hE ▸ hEq))

/-- This actual period gives bilateral tiling relative to the two exact
lower tiling and common-complement packages, with no R-quotient input. -/
theorem tiles_both_balanced_both_primitive_zero_nonzero_singleton_and_double_zero
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hR3 : 3 ≤ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hAt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAR : ¬ cyclotomic R ℤ ∣ maskPolynomial A)
    (hAmix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hPcommon : ∀ C : Finset (ZMod (P*Q^2*R)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (P*Q^2*R)), ∀ S : Finset (ZMod (P*Q^2*R)), IsSpectrum _ S C →
        ∀ x : ZMod (P*Q^2*R), ∃! p : ZMod (P*Q^2*R) × ZMod (P*Q^2*R),
          p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2=x)
    (hQcommon : ∀ C : Finset (ZMod (P^2*Q*R)), C.Nonempty → Spectral _ C →
      ∃ T : Finset (ZMod (P^2*Q*R)), ∀ S : Finset (ZMod (P^2*Q*R)), IsSpectrum _ S C →
        ∀ x : ZMod (P^2*Q*R), ∃! p : ZMod (P^2*Q*R) × ZMod (P^2*Q*R),
          p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2=x) :
    Tiles _ A ∧ Tiles _ B := by
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have enP : P^2*Q^2*R = (P*Q^2*R)*P := by ring
  have enQ : P^2*Q^2*R = (P^2*Q*R)*Q := by ring
  rcases balanced_both_primitive_zero_nonzero_singleton_and_double_zero_has_period
      hP hQ hR hPQ hPR hQR hR3 A B h hs hAt hBt hAR hAmix with hp | hq | hp | hq
  · exact tiles_both_of_torsion_closure_of_eq hP.pos enP A B hA h hp hPlower hPcommon
  · exact tiles_both_of_torsion_closure_of_eq hQ.pos enQ A B hA h hq hQlower hQcommon
  · exact (tiles_both_of_torsion_closure_of_eq hP.pos enP B A hB (isSpectrum_swap h)
      hp hPlower hPcommon).symm
  · exact (tiles_both_of_torsion_closure_of_eq hQ.pos enQ B A hB (isSpectrum_swap h)
      hq hQlower hQcommon).symm

end FugledeP2Q2R

#print axioms FugledeP2Q2R.joint_square_low_cell_mass_dvd_of_actual_odd_singleton_split
#print axioms FugledeP2Q2R.no_balanced_mixed_prime_parts_of_prime_divisible_cells
#print axioms FugledeP2Q2R.balanced_both_primitive_zero_nonzero_singleton_and_double_zero_has_period
#print axioms FugledeP2Q2R.tiles_both_balanced_both_primitive_zero_nonzero_singleton_and_double_zero
