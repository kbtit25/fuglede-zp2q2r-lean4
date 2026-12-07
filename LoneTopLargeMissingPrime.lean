module

public import LoneTopLargePacking
import all LoneTopLargePacking
import all LoneTopCenter

public section

open scoped BigOperators Finset
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- When order P is missing in A, the genuine Q/R lines forced by top
vanishing of B give a sharpened cross cap. -/
theorem spectral_cross_card_le_of_missing_P {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hP3 : 3 ≤ P)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hvQ : ¬Q ^ 2 ∣ A.card)
    (hmissP : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _)))
    (hcross : IsType1Cross (lowTriple P Q R '' (↑B : Set _))) :
    B.card ≤ Q * (R + 2 * P - 1) := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := centerCRT hP hQ hR hPQ hPR hQR
  let px (a : ZMod n) := (e a).1.1
  let qy (a : ZMod n) := (e a).1.2
  let rz (a : ZMod n) := (e a).2
  let dp := cyclicDigits P P
  let dq := cyclicDigits Q Q
  let lp (a : ZMod n) := (dp (px a)).1
  let lq (a : ZMod n) := (dq (qy a)).1
  let ip (a : ZMod n) := (dp (px a)).2
  let iq (a : ZMod n) := (dq (qy a)).2
  let mk (x : ZMod (P * P)) (y : ZMod (Q * Q)) (z : ZMod R) := e.symm ((x,y),z)
  have hmk (x : ZMod (P * P)) (y : ZMod (Q * Q)) (z : ZMod R) :
      px (mk x y z) = x ∧ qy (mk x y z) = y ∧ rz (mk x y z) = z := by
    simp [px, qy, rz, mk]
  have hcoord {a b : ZMod n} (hx : px a = px b) (hy : qy a = qy b)
      (hz : rz a = rz b) : a = b := e.injective (Prod.ext (Prod.ext hx hy) hz)
  have hself (a : ZMod n) : mk (px a) (qy a) (rz a) = a :=
    hcoord (hmk _ _ _).1 (hmk _ _ _).2.1 (hmk _ _ _).2.2
  have hlo (a : ZMod n) : lowTriple P Q R a = (lp a,lq a,rz a) :=
    lowTriple_eq_CRT hP hQ hR hPQ hPR hQR a
  have horder (a b : ZMod n) : addOrderOf (a - b) = Nat.lcm
      (Nat.lcm (addOrderOf (px a - px b)) (addOrderOf (qy a - qy b)))
      (addOrderOf (rz a - rz b)) := order_diff_centerCRT hP hQ hR hPQ hPR hQR a b
  have hPx {a b : ZMod n} (ha : a ∈ B) (hb : b ∈ B)
      (hpl : lp a = lp b) (hqy : qy a = qy b) (hrz : rz a = rz b) : px a = px b := by
    by_contra hne
    have hpord : addOrderOf (px a - px b) = P := by
      change (cyclicDigits P P (px a)).1 = (cyclicDigits P P (px b)).1 at hpl
      rw [primeSquare_order_of_digits hP, ite_eq_right hne, ite_eq_left hpl]
    have ho := horder a b
    simp only [hpord, hqy, hrz, sub_self, addOrderOf_zero, Nat.lcm_one_right] at ho
    have hd := isSpectrum_difference_forces_cyclotomic A B h a ha b hb
      (fun he => hne (congrArg px he))
    rw [ho] at hd
    exact hmissP hd
  have hQt (a : ZMod n) (y : ZMod (Q * Q)) (hy : (dq y).1 = lq a) :
      Q • (mk (px a) y (rz a) - a) = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    simp only [horder, (hmk _ _ _).1, (hmk _ _ _).2.1, (hmk _ _ _).2.2,
      sub_self, addOrderOf_zero, Nat.lcm_one_left, Nat.lcm_one_right]
    change (cyclicDigits Q Q y).1 = (cyclicDigits Q Q (qy a)).1 at hy
    rw [primeSquare_order_of_digits hQ, ite_eq_left hy]
    by_cases he : y = qy a <;> simp [he]
  have hRt (a : ZMod n) (z : ZMod R) : R • (mk (px a) (qy a) z - a) = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    simp only [horder, (hmk _ _ _).1, (hmk _ _ _).2.1, (hmk _ _ _).2.2,
      sub_self, addOrderOf_zero, Nat.lcm_one_left]
    by_cases he : z = rz a
    · simp [he]
    · rw [prime_order_of_neq hR he]
  let QLine (a : ZMod n) :=
    ∀ y : ZMod (Q * Q), (dq y).1 = lq a → mk (px a) y (rz a) ∈ B
  let RLine (a : ZMod n) := ∀ z : ZMod R, mk (px a) (qy a) z ∈ B
  have hlines (a : ZMod n) (ha : a ∈ B) : QLine a ∨ RLine a := by
    by_cases hr : RLine a
    · exact Or.inr hr
    · left
      change ¬∀ z : ZMod R, mk (px a) (qy a) z ∈ B at hr
      push Not at hr
      obtain ⟨z,hz⟩ := hr
      intro y hy
      let s := mk (px a) y (rz a) - a
      let t := mk (px a) (qy a) z - a
      have hae : a + t = mk (px a) (qy a) z := by dsimp [t]; abel
      have hse : a + s = mk (px a) y (rz a) := by dsimp [s]; abel
      rw [← hse]
      exact member_shift_of_binary_rectangle_forbidden_opposite B a s t ha (fun hm => hz (hae ▸ hm))
        (top_zero_missing_odd_prime_implies_rectangle hP hQ hR
          (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) hP3 A B h hBtop hmissP s t (hQt a y hy) (hRt a z) a)
  obtain ⟨c,hc⟩ := hcross
  have hc' (a : ZMod n) (ha : a ∈ B) : (lp a = c.1 ∧ lq a = c.2.1) ∨
      (lp a = c.1 ∧ rz a = c.2.2) ∨ (lq a = c.2.1 ∧ rz a = c.2.2) := by
    have hs := hc (lowTriple P Q R a) ⟨a,ha,rfl⟩
    rw [hlo] at hs
    exact hs
  have hQmiss {a b : ZMod n} (ha : a ∈ B) (hb : b ∈ B) (hm : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial A)
      (hpx : px a = px b) (hrz : rz a = rz b) : lq a = lq b := by
    by_contra hne
    have hyne : qy a ≠ qy b := fun he => hne (congrArg (fun y => (dq y).1) he)
    have hqord : addOrderOf (qy a - qy b) = Q ^ 2 := by
      change (cyclicDigits Q Q (qy a)).1 ≠ (cyclicDigits Q Q (qy b)).1 at hne
      rw [primeSquare_order_of_digits hQ, ite_eq_right hyne, ite_eq_right hne]
    have ho := horder a b
    simp only [hqord, hpx, hrz, sub_self, addOrderOf_zero, Nat.lcm_one_left, Nat.lcm_one_right] at ho
    have hd := isSpectrum_difference_forces_cyclotomic A B h a ha b hb
      (fun he => hne (congrArg lq he))
    rw [ho] at hd
    exact hm hd
  have hfirst (a : ZMod n) (ha : a ∈ B) (hap : lp a ≠ c.1) :
      lq a = c.2.1 ∧ rz a = c.2.2 :=
    ((hc' a ha).resolve_left (fun hh => hap hh.1)).resolve_left (fun hh => hap hh.1)
  have hsecond (a : ZMod n) (ha : a ∈ B) (haq : lq a ≠ c.2.1) :
      lp a = c.1 ∧ rz a = c.2.2 :=
    ((hc' a ha).resolve_left (fun hh => haq hh.2)).resolve_right (fun hh => haq hh.1)
  have hfirstQ (a : ZMod n) (ha : a ∈ B) (hap : lp a ≠ c.1) : QLine a := by
    apply (hlines a ha).resolve_right
    intro hra
    let : Nontrivial (ZMod R) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa only [ZMod.card] using hR.one_lt)
    obtain ⟨z,hz⟩ := exists_ne c.2.2
    have hbne : lp (mk (px a) (qy a) z) ≠ c.1 := by
      simpa only [lp,(hmk (px a) (qy a) z).1] using hap
    exact hz ((hmk _ _ _).2.2.symm.trans (hfirst _ (hra z) hbne).2)
  obtain ⟨_, ⟨a,ha,rfl⟩, haP⟩ := hplane.1 c.1
  have haP' : lp a ≠ c.1 := by simpa only [hlo] using haP
  have hlQ : cyclotomic Q ℤ ∣ maskPolynomial A := by
    let : Nontrivial (Fin Q) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa only [Fintype.card_fin] using hQ.one_lt)
    obtain ⟨j,hj⟩ := exists_ne (iq a)
    let y := dq.symm (lq a,j)
    have hy : dq y = (lq a,j) := dq.apply_symm_apply _
    have hyne : y ≠ qy a := by
      intro he
      apply hj
      exact ((congrArg (fun z => (dq z).2) he).symm.trans (congrArg Prod.snd hy)).symm
    let b := mk (px a) y (rz a)
    have helow := congrArg Prod.fst hy
    have hb : b ∈ B := hfirstQ a ha haP' y helow
    have hneq : b ≠ a := fun he => hyne ((hmk (px a) y (rz a)).2.1.symm.trans (congrArg qy he))
    have hqo : addOrderOf (y - qy a) = Q := by
      have hlow : (cyclicDigits Q Q y).1 = (cyclicDigits Q Q (qy a)).1 :=
        helow
      rw [primeSquare_order_of_digits hQ, ite_eq_right hyne, ite_eq_left hlow]
    have ho := horder b a
    change addOrderOf (b-a) = _ at ho
    simp only [show px b = px a from (hmk _ _ _).1, show qy b = y from (hmk _ _ _).2.1,
      show rz b = rz a from (hmk _ _ _).2.2, hqo, sub_self,
      addOrderOf_zero, Nat.lcm_one_left, Nat.lcm_one_right] at ho
    simpa only [ho] using isSpectrum_difference_forces_cyclotomic A B h b hb a ha hneq
  have hQhigh := no_high_of_low_and_square_not_dvd hQ A hvQ hlQ
  have hcover : B ⊆ crossCenterColumn B c ∪ (crossFirstArm B c ∪ crossSecondArm B c) := by
    intro b hb
    by_cases hp : (lowTriple P Q R b).1 = c.1
    · by_cases hq : (lowTriple P Q R b).2.1 = c.2.1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hp,hq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,hq⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hp⟩))
  have hcenter : (crossCenterColumn B c).card ≤ Q * R := by
    have hi : Set.InjOn (fun b => (iq b,rz b)) (↑(crossCenterColumn B c) : Set _) := by
      intro b hb d hd he
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hd' := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      rw [hlo] at hb' hd'
      have hy := dq.injective (Prod.ext (hb'.2.2.trans hd'.2.2.symm) (congrArg Prod.fst he))
      have hz := congrArg Prod.snd he
      exact hcoord (hPx hb'.1 hd'.1 (hb'.2.1.trans hd'.2.1.symm) hy hz) hy hz
    simpa only [Fintype.card_fin,ZMod.card] using
      arm_card_of_digit_injective (crossCenterColumn B c) iq rz hi
  have hA1 : (crossFirstArm B c).card ≤ (P - 1) * Q := by
    let f (b : ZMod n) := (lp b, iq b)
    have hf : Set.MapsTo f (↑(crossFirstArm B c) : Set _)
        (↑((Finset.univ.erase c.1).product (Finset.univ : Finset (Fin Q))) : Set _) := by
      intro b hb
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      rw [hlo] at hb'
      simp [f,hb'.2]
    have hi : Set.InjOn f (↑(crossFirstArm B c) : Set _) := by
      intro b hb d hd he
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hd' := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      rw [hlo] at hb' hd'
      have hb'' := hfirst b hb'.1 hb'.2
      have hd'' := hfirst d hd'.1 hd'.2
      have hiq := congrArg (fun t : ZMod P × Fin Q => t.2) he
      have hlp := congrArg (fun t : ZMod P × Fin Q => t.1) he
      have hy := dq.injective (Prod.ext (hb''.1.trans hd''.1.symm) hiq)
      have hz := hb''.2.trans hd''.2.symm
      exact hcoord (hPx hb'.1 hd'.1 hlp hy hz) hy hz
    have hfcard := Finset.card_le_card_of_injOn f hf hi
    change (crossFirstArm B c).card ≤
      ((Finset.univ.erase c.1) ×ˢ (Finset.univ : Finset (Fin Q))).card at hfcard
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, ZMod.card] at hfcard
    exact hfcard
  have hA2 : (crossSecondArm B c).card ≤ P * Q := by
    have hi : Set.InjOn (fun b => (ip b,iq b)) (↑(crossSecondArm B c) : Set _) := by
      intro b hb d hd he
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hd' := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      rw [hlo] at hb' hd'
      have hb'' := hsecond b hb'.1 hb'.2
      have hd'' := hsecond d hd'.1 hd'.2
      have hx := dp.injective (Prod.ext (hb''.1.trans hd''.1.symm) (congrArg Prod.fst he))
      have hz := hb''.2.trans hd''.2.symm
      have hiq := congrArg (fun t : Fin P × Fin Q => t.2) he
      have hy := dq.injective (Prod.ext (hQmiss hb'.1 hd'.1 hQhigh hx hz) hiq)
      exact hcoord hx hy hz
    simpa only [Fintype.card_fin] using
      arm_card_of_digit_injective (crossSecondArm B c) ip iq hi
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hs := Finset.card_union_le (crossFirstArm B c) (crossSecondArm B c)
  have ht : Q * (R + 2 * P - 1) = Q * R + (P - 1) * Q + P * Q := by
    have he : R + 2 * P - 1 = R + (P - 1) + P := by omega
    rw [he]
    ring
  rw [ht]
  omega

/-- A large odd lone-top pair cannot miss the pure order P on the
primitive-nonvanishing member when the other member has no low plane. -/
theorem not_large_lone_top_of_missing_P {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hR3 : 3 ≤ R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hvQ : ¬Q ^ 2 ∣ A.card)
    (hcard : 2 * (P * Q * R) ≤ A.card)
    (hAtop : ¬cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hmissP : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) : False := by
  have hcb : 2 * (P * Q * R) ≤ B.card := h.1.symm ▸ hcard
  have hB : B.Nonempty := Finset.card_pos.mp
    ((Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)).trans_le hcb)
  rcases (lowTriple_geometry_of_missing_top hP hQ hR A B h hAtop hB).resolve_left
    (fun hn => hn hplane) with hcross | ht
  · have hcap := spectral_cross_card_le_of_missing_P hP hQ hR hP3 hPQ hPR hQR A B h
      hvQ hmissP hBtop hplane hcross
    have hlt₁ : R < P * R := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hP.one_lt hR.pos
    have hle₂ : 2 * P ≤ P * R := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left P hR.two_le
    have hlt : R + 2 * P - 1 < 2 * (P * R) := by omega
    have hh := Nat.mul_lt_mul_of_pos_left hlt hQ.pos
    have he : Q * (2 * (P * R)) = 2 * (P * Q * R) := by ring
    rw [he] at hh
    exact hh.not_ge (hcb.trans hcap)
  · have hcap := card_le_four_lowTriple_fibers_of_tetrahedron hP hQ hR hPQ hPR hQR B ht
    have hlt : 4 < 2 * R := by omega
    have hh := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hP.pos hQ.pos)
    have he : 2 * R * (P * Q) = 2 * (P * Q * R) := by ring
    rw [he] at hh
    exact hh.not_ge (hcb.trans hcap)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.spectral_cross_card_le_of_missing_P
#print axioms FugledeP2Q2R.not_large_lone_top_of_missing_P
