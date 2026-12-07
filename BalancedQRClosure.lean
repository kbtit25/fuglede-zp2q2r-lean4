module

public import BalancedForceQRWeighted
public import BalancedMarginalPeriod
public import TopMixedOrder
public import BothTopClosed

public section

open scoped BigOperators
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- In the balanced ordered case, the three pure low marks and the primitive
mark forbid the square-square mark on the same side. -/
theorem balanced_pure_low_and_top_forbid_own_square_square {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A :=
  balanced_QR_marginal_forces_square_square_nonzero hP hQ hR hPQ (hPQ.trans hQR).ne
    A hs hP0 hQ0 hR0 (balanced_QR_zero_of_Q hP hQ hR hPQ hQR A B h hs hQ0) hTop

/-- The prime and mixed marks force a uniform weighted QR marginal. -/
private theorem balanced_uniform_marked_QR {n P Q R : ℕ} [NeZero n] [NeZero (Q*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hd : Q*R ∣ n)
    (A : Finset (ZMod n)) (hs : A.card = P*Q*R)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hQR0 : cyclotomic (Q*R) ℤ ∣ maskPolynomial A) :
    ∀ x : ZMod (Q*R), residueCount hd A x = P := by
  have hvan (d : ℕ) (hdd : d ∣ Q*R) (h1 : d ≠ 1) :
      cyclotomic d ℤ ∣ maskPolynomial A := by
    obtain ⟨u,v,hu,hv,rfl⟩ := dvd_mul.mp hdd
    rcases (Nat.dvd_prime hQ).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hR).mp hv with rfl | rfl <;>
      (try simp only [one_mul,mul_one] at h1 ⊢) <;>
      first | exact (h1 rfl).elim | exact hQ0 | exact hR0 | exact hQR0
  intro x
  have hc := card_eq_quotient_mul_residueCount hd A hvan x
  rw [hs,show P*Q*R = (Q*R)*P by ring] at hc
  exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hQ.pos hR.pos) hc).symm

/-- A balanced ordered spectral member with all three pure lows forces the
square-square mark in its partner. Otherwise every singleton layer lies on
one low coordinate line; uniform QR forces its orientation, and uniform P
then contradicts P not dividing R. The primitive mark is not needed. -/
theorem balanced_pure_lows_force_partner_square_square {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A) :
    cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial B := by
  classical
  by_contra hmiss
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (Q*R) := ⟨mul_ne_zero hQ.ne_zero hR.ne_zero⟩
  let c := ZMod.chineseRemainder ((Nat.coprime_primes hQ hR).mpr hQR.ne)
  let hd : Q*R ∣ n := ⟨P^2*Q, by dsimp [n]; ring⟩
  let hdP : P ∣ n := ⟨P*Q^2*R, by dsimp [n]; rw [pow_two]; ring⟩
  let g := ZMod.castHom hd (ZMod (Q*R))
  let p (a : ZMod n) := (lowTriple P Q R a).1
  let q (a : ZMod n) := (lowTriple P Q R a).2.1
  let r (a : ZMod n) := (lowTriple P Q R a).2.2
  have hp (a : ZMod n) : p a = ZMod.castHom hdP (ZMod P) a := rfl
  have hc (a : ZMod n) : c (g a) = (q a,r a) := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
    change _ = (ZMod.castHom _ (ZMod Q) _, ZMod.castHom _ (ZMod R) _)
    rw [map_natCast, map_natCast]
    rfl
  let C (z : ZMod R) := A.filter (fun a => r a = z)
  have hqr (y : ZMod Q) (z : ZMod R) : ((C z).filter (fun a => q a = y)).card = P := by
    rw [← balanced_uniform_marked_QR hQ hR hd A hs hQ0 hR0
      (balanced_QR_zero_of_Q hP hQ hR hPQ hQR A B h hs hQ0) (c.symm (y,z))]
    apply congrArg Finset.card
    ext a
    change a ∈ (A.filter (fun a => r a = z)).filter _ ↔ a ∈ A.filter (fun a => g a = _)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, ← c.injective.eq_iff,
      c.apply_symm_apply, hc, Prod.ext_iff]
    tauto
  have hhit (y : ZMod Q) (z : ZMod R) : ∃ a ∈ C z, q a = y := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp ((hqr y z).symm ▸ hP.pos)
    exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have hC (z : ZMod R) : (C z).card = P*Q := by
    calc
      _ = ∑ y : ZMod Q, ((C z).filter (fun a => q a = y)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = _ := by simp [hqr, ZMod.card, mul_comm]
  have hrow (z : ZMod R) : ∃ x : ZMod P, ∀ a ∈ C z, p a = x := by
    let fp := fun a => (p a,q a)
    let S := fp '' (↑(C z) : Set (ZMod n))
    have hS : S.Nonempty := by
      obtain ⟨a,ha,_⟩ := hhit 0 z
      exact ⟨fp a,⟨a,ha,rfl⟩⟩
    have hpair : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 ∨ x.2 = y.2 := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      obtain ⟨haA,haz⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA,hbz⟩ := Finset.mem_filter.mp hb
      by_contra! hne
      change p a ≠ p b ∧ q a ≠ q b at hne
      have hr : r a = r b := haz.trans hbz.symm
      have ho := double_square_order_of_low_coordinates hP hQ hR (a-b)
        (by simpa only [p, @lowTriple_sub P Q R a b, Prod.fst_sub] using sub_ne_zero.mpr hne.1)
        (by simpa only [q, @lowTriple_sub P Q R a b, Prod.snd_sub, Prod.fst_sub] using sub_ne_zero.mpr hne.2)
        (by simpa only [r, @lowTriple_sub P Q R a b, Prod.snd_sub] using sub_eq_zero.mpr hr)
      have hab : a ≠ b := fun hh => hne.1 (congrArg p hh)
      exact hmiss (by simpa only [ho] using
        isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) a haA b hbA hab)
    rcases single_coordinate_of_intersecting S hS hpair with ⟨x,hx⟩ | ⟨y,hy⟩
    · exact ⟨x,fun a ha => hx (fp a) ⟨a,ha,rfl⟩⟩
    · have hyn : y+1 ≠ y := by
        intro he
        have hz : (1 : ZMod Q) = 0 := add_left_cancel (he.trans (add_zero y).symm)
        exact hQ.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 Q).mp (by simpa using hz))
      obtain ⟨a,ha,hay⟩ := hhit (y+1) z
      exact (hyn (hay.symm.trans (hy (fp a) ⟨a,ha,rfl⟩))).elim
  let D := A.filter (fun a => p a = 0)
  have hD : D.card = Q*R := by
    have hc := card_eq_prime_mul_residueCount hP A hdP hP0 0
    change A.card = P*D.card at hc
    rw [hs,show P*Q*R = P*(Q*R) by ring] at hc
    exact (Nat.eq_of_mul_eq_mul_left hP.pos hc).symm
  have hdiv : P*Q ∣ D.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := r) (fun _ _ => Finset.mem_univ _)]
    apply Finset.dvd_sum
    intro z _
    obtain ⟨x,hx⟩ := hrow z
    by_cases h0 : x = 0
    · have he : D.filter (fun a => r a = z) = C z := by
        ext a
        simp only [D,C,Finset.mem_filter]
        constructor
        · tauto
        · intro ha
          exact ⟨⟨ha.1,(hx a (Finset.mem_filter.mpr ha)).trans h0⟩,ha.2⟩
      rw [he,hC]
    · have he : D.filter (fun a => r a = z) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨⟨haA,hap⟩,har⟩ := Finset.mem_filter.mp ha |>.imp_left Finset.mem_filter.mp
        exact h0 ((hx a (Finset.mem_filter.mpr ⟨haA,har⟩)).symm.trans hap)
      rw [he,Finset.card_empty]
      exact dvd_zero _
  rw [hD, mul_comm P Q] at hdiv
  have hd' := (Nat.mul_dvd_mul_iff_left hQ.pos).mp hdiv
  exact (hPQ.trans hQR).ne (((Nat.dvd_prime hR).mp hd').resolve_left hP.ne_one)

/-- One primitive mark and all six pure lows are incompatible at
balanced ordered size (even when P=2). -/
theorem balanced_all_pure_lows_with_one_top_impossible {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hRA : cyclotomic R ℤ ∣ maskPolynomial A)
    (hPB : cyclotomic P ℤ ∣ maskPolynomial B)
    (hQB : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hRB : cyclotomic R ℤ ∣ maskPolynomial B)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) : False :=
  balanced_pure_low_and_top_forbid_own_square_square hP hQ hR hPQ hQR B A
    (isSpectrum_swap h) (h.1.trans hs) hPB hQB hRB hTopB
    (balanced_pure_lows_force_partner_square_square hP hQ hR hPQ hQR A B h hs hPA hQA hRA)

theorem no_low_plane_of_pure_lows {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P^2*Q^2*R))) (hA : A.Nonempty)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A) :
    NoCoordPlane (lowTriple P Q R '' (↑A : Set _)) := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  have hne (m : ℕ) (hm : Nat.Prime m) (x : ZMod m) : x+1 ≠ x := by
    intro he
    have hz : (1 : ZMod m) = 0 := add_left_cancel (he.trans (add_zero x).symm)
    exact hm.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using hz))
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ha,he⟩ := prime_mode_hits_every_residue hP A hA
      ((dvd_pow_self P (by decide)).trans ((Nat.dvd_mul_right (P^2) (Q^2)).trans
        (Nat.dvd_mul_right (P^2*Q^2) R))) hP0 (x+1)
    exact ⟨lowTriple P Q R a,⟨a,ha,rfl⟩,he.trans_ne (hne P hP x)⟩
  · intro x
    obtain ⟨a,ha,he⟩ := prime_mode_hits_every_residue hQ A hA
      ((dvd_pow_self Q (by decide)).trans ((Nat.dvd_mul_left (Q^2) (P^2)).trans
        (Nat.dvd_mul_right (P^2*Q^2) R))) hQ0 (x+1)
    exact ⟨lowTriple P Q R a,⟨a,ha,rfl⟩,he.trans_ne (hne Q hQ x)⟩
  · intro x
    obtain ⟨a,ha,he⟩ := prime_mode_hits_every_residue hR A hA
      (Nat.dvd_mul_left R (P^2*Q^2)) hR0 (x+1)
    exact ⟨lowTriple P Q R a,⟨a,ha,rfl⟩,he.trans_ne (hne R hR x)⟩

/-- There is no ordered balanced spectral pair with all six pure low marks,
with no assumptions on either primitive mark. -/
theorem balanced_all_six_pure_lows_impossible {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hRA : cyclotomic R ℤ ∣ maskPolynomial A)
    (hPB : cyclotomic P ℤ ∣ maskPolynomial B)
    (hQB : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hRB : cyclotomic R ℤ ∣ maskPolynomial B) : False := by
  have ha : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  rcases full_mode_or_low_plane hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne A B h ha
    with ht | ht | ht | ht
  · exact balanced_all_pure_lows_with_one_top_impossible hP hQ hR hPQ hQR B A
      (isSpectrum_swap h) (h.1.trans hs) hPB hQB hRB hPA hQA hRA ht
  · exact balanced_all_pure_lows_with_one_top_impossible hP hQ hR hPQ hQR A B
      h hs hPA hQA hRA hPB hQB hRB ht
  · exact ht (no_low_plane_of_pure_lows hP hQ hR A ha hPA hQA hRA)
  · exact ht (no_low_plane_of_pure_lows hP hQ hR B hb hPB hQB hRB)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_pure_low_and_top_forbid_own_square_square
#print axioms FugledeP2Q2R.balanced_pure_lows_force_partner_square_square
#print axioms FugledeP2Q2R.balanced_all_pure_lows_with_one_top_impossible
#print axioms FugledeP2Q2R.balanced_all_six_pure_lows_impossible
