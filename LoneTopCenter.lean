module

public import TopOrderGeometry
public import GridRigidity
public import PrimeSquareFiberBound

/-! Counting the arms and center column of the spectral cross when its
dual misses the primitive mode. All counts concern actual finite sets. -/

public section

open scoped BigOperators
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private def centerCRT {P Q R : ℕ} (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P ^ 2 * Q ^ 2 * R) ≃+* ((ZMod (P * P) × ZMod (Q * Q)) × ZMod R) :=
  let hPq : (P * P).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  let hPr : (P * P).Coprime R := by
    simpa only [pow_two,pow_one] using Nat.coprime_pow_primes 2 1 hP hR hPR
  let hQr : (Q * Q).Coprime R := by
    simpa only [pow_two,pow_one] using Nat.coprime_pow_primes 2 1 hQ hR hQR
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans ((ZMod.chineseRemainder
    (hPr.mul_left hQr)).trans ((ZMod.chineseRemainder hPq).prodCongr (RingEquiv.refl _)))

private theorem lowTriple_eq_CRT {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] [NeZero P] [NeZero Q] [NeZero R]
    [NeZero (P * P)] [NeZero (Q * Q)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
    let y := centerCRT hP hQ hR hPQ hPR hQR x
    lowTriple P Q R x = ((cyclicDigits P P y.1.1).1, (cyclicDigits Q Q y.1.2).1, y.2) := by
  dsimp only
  rw [cyclicDigits_fst, cyclicDigits_fst, ← ZMod.natCast_zmod_val x]
  simp only [lowTriple, map_natCast]
  apply Prod.ext
  · change (x.val : ZMod P) = ZMod.castHom _ (ZMod P) (x.val : ZMod (P * P))
    rw [map_natCast]
  · apply Prod.ext
    · change (x.val : ZMod Q) = ZMod.castHom _ (ZMod Q) (x.val : ZMod (Q * Q))
      rw [map_natCast]
    · rfl

private theorem primeSquare_order_of_digits {p : ℕ} [NeZero p] [NeZero (p * p)]
    (hp : Nat.Prime p) (x y : ZMod (p * p)) :
    addOrderOf (x - y) =
      if x = y then 1 else if (cyclicDigits p p x).1 = (cyclicDigits p p y).1 then p else p ^ 2 := by
  by_cases hxy : x = y
  · simp only [hxy, sub_self, addOrderOf_zero, ite_true]
  simp only [hxy, ite_false]
  rcases primeSquare_order_ne_zero hp (sub_ne_zero.mpr hxy) with ho | ho
  · have hd : addOrderOf (x - y) ∣ p := by rw [ho]
    have hcast := primeSquare_cast_eq_zero_of_small_order (p := p) hd
    rw [map_sub, sub_eq_zero] at hcast
    rw [cyclicDigits_fst, cyclicDigits_fst, ite_eq_left hcast]
    exact ho
  · have hne : (cyclicDigits p p x).1 ≠ (cyclicDigits p p y).1 := by
      rw [cyclicDigits_fst, cyclicDigits_fst]
      intro he
      have hz : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (x - y) = 0 := by
        rw [map_sub, he, sub_self]
      have hd := addOrderOf_dvd_right_factor_of_cast_eq_zero (x - y) hz
      rw [ho] at hd
      have hle := Nat.le_of_dvd hp.pos hd
      have hlt : p < p ^ 2 := by
        rw [pow_two]
        have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
        simpa only [mul_one] using hh
      omega
    rw [ite_eq_right hne]
    exact ho

private theorem prime_order_of_neq {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    {x y : ZMod p} (hxy : x ≠ y) : addOrderOf (x - y) = p := by
  have h0 : p • (x - y) = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact ((Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)).resolve_left
    (fun he => hxy (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp he)))

private theorem no_square_mode_of_low_and_balanced {p n q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (A : Finset (ZMod n)) (hc : A.card = p * q * r)
    (hl : cyclotomic p ℤ ∣ maskPolynomial A) :
    ¬ cyclotomic (p ^ 2) ℤ ∣ maskPolynomial A := by
  intro hh
  have h := card_dvd_of_prime_power_modes hp A {0, 1} (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hl
    · simpa using hh)
  have h' : p ^ 2 ∣ A.card := by simpa using h
  rw [hc, pow_two, mul_assoc, Nat.mul_dvd_mul_iff_left hp.pos] at h'
  exact (hp.dvd_mul.mp h').elim
    (fun hd => hpq (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one))
    (fun hd => hpr (((Nat.dvd_prime hr).mp hd).resolve_left hp.ne_one))

/-- The central low pair: both squared-prime residues are fixed while
the singleton coordinate remains unrestricted. -/
def crossCenterColumn {P Q R : ℕ} (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (c : ZMod P × ZMod Q × ZMod R) : Finset (ZMod (P ^ 2 * Q ^ 2 * R)) :=
  B.filter (fun b => (lowTriple P Q R b).1 = c.1 ∧ (lowTriple P Q R b).2.1 = c.2.1)

/-- First arm, strictly outside the central `P` residue. -/
def crossFirstArm {P Q R : ℕ} (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (c : ZMod P × ZMod Q × ZMod R) : Finset (ZMod (P ^ 2 * Q ^ 2 * R)) :=
  B.filter (fun b => (lowTriple P Q R b).1 ≠ c.1)

/-- Second arm, strictly outside the central `Q` residue. -/
def crossSecondArm {P Q R : ℕ} (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (c : ZMod P × ZMod Q × ZMod R) : Finset (ZMod (P ^ 2 * Q ^ 2 * R)) :=
  B.filter (fun b => (lowTriple P Q R b).2.1 ≠ c.2.1)


private theorem arm_card_of_digit_injective {D I J : Type*} [Fintype I] [Fintype J]
    (S : Finset D) (f : D → I) (g : D → J)
    (hinj : Set.InjOn (fun d => (f d,g d)) (↑S : Set D)) :
    S.card ≤ Fintype.card I * Fintype.card J := by
  classical
  rw [← Finset.card_image_of_injOn hinj]
  simpa only [Fintype.card_prod] using (Finset.card_le_univ (S.image (fun d => (f d,g d))))

private theorem order_diff_centerCRT {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (x y : ZMod (P ^ 2 * Q ^ 2 * R)) :
    let e := centerCRT hP hQ hR hPQ hPR hQR
    addOrderOf (x - y) = Nat.lcm
      (Nat.lcm (addOrderOf ((e x).1.1 - (e y).1.1)) (addOrderOf ((e x).1.2 - (e y).1.2)))
      (addOrderOf ((e x).2 - (e y).2)) := by
  dsimp only
  let e := centerCRT hP hQ hR hPQ hPR hQR
  rw [← e.toAddEquiv.addOrderOf_eq (x - y)]
  change addOrderOf (e (x - y)) = _
  rw [map_sub, Prod.addOrderOf, Prod.addOrderOf]
  rfl

/-- The two noncentral arms have at most `P*Q` points each. Here the
given center is merely a witness to the low-coordinate cross geometry.
The absence of the two square modes is enough for this bound. -/
theorem spectral_cross_arm_caps {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hmP : ¬cyclotomic (P ^ 2) ℤ ∣ maskPolynomial A)
    (hmQ : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial A)
    (c : ZMod P × ZMod Q × ZMod R)
    (hcross : ∀ b ∈ B, (lowTriple P Q R b).1 = c.1 ∧ (lowTriple P Q R b).2.1 = c.2.1 ∨
      (lowTriple P Q R b).1 = c.1 ∧ (lowTriple P Q R b).2.2 = c.2.2 ∨
      (lowTriple P Q R b).2.1 = c.2.1 ∧ (lowTriple P Q R b).2.2 = c.2.2) :
    (crossFirstArm B c).card ≤ P * Q ∧ (crossSecondArm B c).card ≤ P * Q := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := centerCRT hP hQ hR hPQ hPR hQR
  let dP := fun x => cyclicDigits P P (e x).1.1
  let dQ := fun x => cyclicDigits Q Q (e x).1.2
  have hlow (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
      lowTriple P Q R x = ((dP x).1,(dQ x).1,(e x).2) :=
    lowTriple_eq_CRT hP hQ hR hPQ hPR hQR x
  have hinj {x y : ZMod (P ^ 2 * Q ^ 2 * R)}
      (hx : dP x = dP y) (hy : dQ x = dQ y) (hz : (e x).2 = (e y).2) : x = y := by
    apply e.injective
    exact Prod.ext (Prod.ext ((cyclicDigits P P).injective hx)
      ((cyclicDigits Q Q).injective hy)) hz
  have hPshape x (hx : x ∈ crossFirstArm B c) :
      (dQ x).1 = c.2.1 ∧ (e x).2 = c.2.2 := by
    have hm := Finset.mem_filter.mp hx
    have hc := hcross x hm.1
    rw [hlow] at hc hm
    exact (hc.resolve_left (fun hh => hm.2 hh.1)).resolve_left (fun hh => hm.2 hh.1)
  have hQshape x (hx : x ∈ crossSecondArm B c) :
      (dP x).1 = c.1 ∧ (e x).2 = c.2.2 := by
    have hm := Finset.mem_filter.mp hx
    have hc := hcross x hm.1
    rw [hlow] at hc hm
    exact (hc.resolve_left (fun hh => hm.2 hh.2)).resolve_right (fun hh => hm.2 hh.1)
  have horder (x y : ZMod (P ^ 2 * Q ^ 2 * R)) :
      addOrderOf (x - y) = Nat.lcm
        (Nat.lcm (addOrderOf ((e x).1.1 - (e y).1.1)) (addOrderOf ((e x).1.2 - (e y).1.2)))
        (addOrderOf ((e x).2 - (e y).2)) := order_diff_centerCRT hP hQ hR hPQ hPR hQR x y
  constructor
  · have hi : Set.InjOn (fun x => ((dP x).2,(dQ x).2)) (↑(crossFirstArm B c) : Set _) := by
      intro x hx y hy he
      have hx' := hPshape x (Finset.mem_coe.mp hx)
      have hy' := hPshape y (Finset.mem_coe.mp hy)
      have hz := hx'.2.trans hy'.2.symm
      have hq := Prod.ext (hx'.1.trans hy'.1.symm) (congrArg (fun z : Fin P × Fin Q => z.2) he)
      apply hinj _ hq hz
      have ht : (dP x).2 = (dP y).2 := congrArg (fun z : Fin P × Fin Q => z.1) he
      refine Prod.ext ?_ ht
      by_contra hne
      change (cyclicDigits P P (e x).1.1).1 ≠ (cyclicDigits P P (e y).1.1).1 at hne
      have hbig : addOrderOf ((e x).1.1 - (e y).1.1) = P ^ 2 := by
        have hne' : (e x).1.1 ≠ (e y).1.1 := fun hz => hne (congrArg (fun b => (cyclicDigits P P b).1) hz)
        simpa only [ite_eq_right hne', ite_eq_right hne] using primeSquare_order_of_digits hP (e x).1.1 (e y).1.1
      have ho := horder x y
      simp only [hbig, (cyclicDigits Q Q).injective hq, hz, sub_self, addOrderOf_zero,
        Nat.lcm_one_right] at ho
      have hxy : x ≠ y := fun he => hne (congrArg (fun x => (dP x).1) he)
      exact hmP (by simpa only [ho] using (isSpectrum_difference_forces_cyclotomic A B h
        x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 hxy))
    simpa only [Fintype.card_fin] using arm_card_of_digit_injective _ _ _ hi
  · have hi : Set.InjOn (fun x => ((dP x).2,(dQ x).2)) (↑(crossSecondArm B c) : Set _) := by
      intro x hx y hy he
      have hx' := hQshape x (Finset.mem_coe.mp hx)
      have hy' := hQshape y (Finset.mem_coe.mp hy)
      have hz := hx'.2.trans hy'.2.symm
      have hp := Prod.ext (hx'.1.trans hy'.1.symm) (congrArg (fun z : Fin P × Fin Q => z.1) he)
      apply hinj hp _ hz
      have ht : (dQ x).2 = (dQ y).2 := congrArg (fun z : Fin P × Fin Q => z.2) he
      refine Prod.ext ?_ ht
      by_contra hne
      change (cyclicDigits Q Q (e x).1.2).1 ≠ (cyclicDigits Q Q (e y).1.2).1 at hne
      have hbig : addOrderOf ((e x).1.2 - (e y).1.2) = Q ^ 2 := by
        have hne' : (e x).1.2 ≠ (e y).1.2 := fun hz => hne (congrArg (fun b => (cyclicDigits Q Q b).1) hz)
        simpa only [ite_eq_right hne', ite_eq_right hne] using primeSquare_order_of_digits hQ (e x).1.2 (e y).1.2
      have ho := horder x y
      simp only [hbig, (cyclicDigits P P).injective hp, hz, sub_self, addOrderOf_zero,
        Nat.lcm_one_left, Nat.lcm_one_right] at ho
      have hxy : x ≠ y := fun he => hne (congrArg (fun x => (dQ x).1) he)
      exact hmQ (by simpa only [ho] using (isSpectrum_difference_forces_cyclotomic A B h
        x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 hxy))
    simpa only [Fintype.card_fin] using arm_card_of_digit_injective _ _ _ hi

/-- At balanced mass the two arm caps leave at least `(R−2)*P*Q`
points in the center. The square-mode exclusions are derived from the
pure low zeros, not hypothesized as additional inputs. -/
theorem spectral_cross_center_lower_bound {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hcard : A.card = P * Q * R)
    (hlP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hlQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (c : ZMod P × ZMod Q × ZMod R)
    (hcross : ∀ b ∈ B, (lowTriple P Q R b).1 = c.1 ∧ (lowTriple P Q R b).2.1 = c.2.1 ∨
      (lowTriple P Q R b).1 = c.1 ∧ (lowTriple P Q R b).2.2 = c.2.2 ∨
      (lowTriple P Q R b).2.1 = c.2.1 ∧ (lowTriple P Q R b).2.2 = c.2.2) :
    (R - 2) * (P * Q) ≤ (crossCenterColumn B c).card := by
  classical
  have hb : B.card = P * Q * R := h.1.trans hcard
  have hmP := no_square_mode_of_low_and_balanced hP hQ hR hPQ hPR A hcard hlP
  have hmQ := no_square_mode_of_low_and_balanced hQ hP hR hPQ.symm hQR A
    (by simpa only [mul_comm Q P] using hcard) hlQ
  have ⟨hp,hq⟩ := spectral_cross_arm_caps hP hQ hR hPQ hPR hQR A B h hmP hmQ c hcross
  have hcover : B ⊆ crossCenterColumn B c ∪ (crossFirstArm B c ∪ crossSecondArm B c) := by
    intro b hb
    by_cases p : (lowTriple P Q R b).1 = c.1 <;> by_cases q : (lowTriple P Q R b).2.1 = c.2.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,p,q⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,q⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,p⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,p⟩))
  have hbound := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsum := Finset.card_union_le (crossFirstArm B c) (crossSecondArm B c)
  have hrewrite : (R - 2) * (P * Q) + 2 * (P * Q) = P * Q * R := by
    rw [← add_mul, Nat.sub_add_cancel hR.two_le, mul_comm R]
  rw [hb, ← hrewrite] at hbound
  omega


/-- A fiber whose two free coordinates form an intersecting grid has at
most the larger coordinate cardinality. Summing over the fixed
coordinate gives the stated total capacity. -/
theorem card_le_of_intersecting_grid_fibers {D I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] (S : Finset D)
    (f : D → I) (g : D → J) (k : D → K)
    (hinj : Set.InjOn (fun d => (f d,g d,k d)) (↑S : Set D))
    (h : ∀ x ∈ S, ∀ y ∈ S, k x = k y → f x = f y ∨ g x = g y) :
    S.card ≤ Fintype.card K * max (Fintype.card I) (Fintype.card J) := by
  classical
  have hf (z : K) : (S.filter (fun d => k d = z)).card ≤ max (Fintype.card I) (Fintype.card J) := by
    let T := S.filter (fun d => k d = z)
    let p := fun d => (f d,g d)
    have hi : Set.InjOn p (↑T : Set D) := by
      intro x hx y hy he
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hf : f x = f y := congrArg (fun z : I × J => z.1) he
      have hg : g x = g y := congrArg (fun z : I × J => z.2) he
      exact hinj hx'.1 hy'.1 (Prod.ext hf (Prod.ext hg (hx'.2.trans hy'.2.symm)))
    change T.card ≤ _
    rw [← Finset.card_image_of_injOn hi]
    apply card_le_max_of_intersecting
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x,hx,rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y,hy,rfl⟩
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact h x hx'.1 y hy'.1 (hx'.2.trans hy'.2.symm)
  calc
    S.card = ∑ z : K, (S.filter (fun d => k d = z)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : K, max (Fintype.card I) (Fintype.card J) :=
      Finset.sum_le_sum (fun z _ => hf z)
    _ = _ := by simp

/-- If no two points differ in all three coordinates, a slice with a
point in a different slice is confined to one row and one column. -/
theorem card_le_of_cross_compatible_grid_layers {D I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] (S : Finset D)
    (f : D → I) (g : D → J) (k : D → K)
    (hinj : Set.InjOn (fun d => (f d,g d,k d)) (↑S : Set D))
    (hlarge : Fintype.card I * Fintype.card J < S.card)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ∨ g x = g y ∨ k x = k y) :
    S.card ≤ Fintype.card K * (Fintype.card I + Fintype.card J - 1) := by
  classical
  have hf (z : K) :
      (S.filter (fun d => k d = z)).card ≤ Fintype.card I + Fintype.card J - 1 := by
    have hout : ∃ x ∈ S, k x ≠ z := by
      by_contra! hn
      have hi : Set.InjOn (fun x => (f x,g x)) (↑S : Set D) := by
        intro x hx y hy he
        have hf : f x = f y := congrArg (fun z : I × J => z.1) he
        have hg : g x = g y := congrArg (fun z : I × J => z.2) he
        exact hinj hx hy (Prod.ext hf (Prod.ext hg ((hn x hx).trans (hn y hy).symm)))
      exact (arm_card_of_digit_injective S f g hi).not_gt hlarge
    obtain ⟨a,ha,ha'⟩ := hout
    let T := S.filter (fun d => k d = z)
    let p := fun d => (f d,g d)
    have hi : Set.InjOn p (↑T : Set D) := by
      intro x hx y hy he
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hf : f x = f y := congrArg (fun z : I × J => z.1) he
      have hg : g x = g y := congrArg (fun z : I × J => z.2) he
      exact hinj hx'.1 hy'.1 (Prod.ext hf (Prod.ext hg (hx'.2.trans hy'.2.symm)))
    have hc : (T.image p).card + 1 ≤ Fintype.card I + Fintype.card J := by
      apply card_add_one_le_of_cross (T.image p) (p a)
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨x,hx,rfl⟩
      have hx' := Finset.mem_filter.mp hx
      exact (h x hx'.1 a ha).imp_right (fun hh =>
        hh.resolve_right (fun hz => ha' (hz.symm.trans hx'.2)))
    rw [Finset.card_image_of_injOn hi] at hc
    change T.card ≤ _
    omega
  calc
    S.card = ∑ z : K, (S.filter (fun d => k d = z)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : K, (Fintype.card I + Fintype.card J - 1) :=
      Finset.sum_le_sum (fun z _ => hf z)
    _ = _ := by simp

private theorem two_eq_flip_inj {D I J K : Type*} (S : Finset D)
    (f : D → I) (g : D → J) (k : D → K)
    (hinj : Set.InjOn (fun d => (f d,g d,k d)) (↑S : Set D)) :
    Set.InjOn (fun d => (f d,k d,g d)) (↑S : Set D) ∧
      Set.InjOn (fun d => (g d,k d,f d)) (↑S : Set D) := by
  constructor
  · intro x hx y hy he
    exact hinj hx hy (congrArg (fun (z : I × K × J) => (z.1,z.2.2,z.2.1)) he)
  · intro x hx y hy he
    exact hinj hx hy (congrArg (fun (z : J × K × I) => (z.2.2,z.1,z.2.1)) he)

/-- In the balanced ordered regime, the large center forces each of
all four mixed low cyclotomic zeros of the dual. -/
theorem spectral_cross_center_forces_mixed_low_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (c : ZMod P × ZMod Q × ZMod R)
    (hmass : (R - 2) * (P * Q) ≤ (crossCenterColumn B c).card) :
    (cyclotomic (P * Q) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (Q * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial A) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  have hPR := hPQ.trans hQR
  let e := centerCRT hP hQ hR hPQ.ne hPR.ne hQR.ne
  let dP := fun x => cyclicDigits P P (e x).1.1
  let dQ := fun x => cyclicDigits Q Q (e x).1.2
  let S := crossCenterColumn B c
  let f := fun x => (dP x).2
  let g := fun x => (dQ x).2
  let k := fun x => (e x).2
  have hlow (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
      lowTriple P Q R x = ((dP x).1,(dQ x).1,k x) :=
    lowTriple_eq_CRT hP hQ hR hPQ.ne hPR.ne hQR.ne x
  have hS x (hx : x ∈ S) : x ∈ B ∧ (dP x).1 = c.1 ∧ (dQ x).1 = c.2.1 := by
    have he := Finset.mem_filter.mp hx
    rwa [hlow] at he
  have hi : Set.InjOn (fun x => (f x,g x,k x)) (↑S : Set _) := by
    intro x hx y hy he
    have hx' := hS x (Finset.mem_coe.mp hx)
    have hy' := hS y (Finset.mem_coe.mp hy)
    apply e.injective
    have hf : f x = f y := congrArg (fun z : Fin P × Fin Q × ZMod R => z.1) he
    have hg : g x = g y := congrArg (fun z : Fin P × Fin Q × ZMod R => z.2.1) he
    have hk : k x = k y := congrArg (fun z : Fin P × Fin Q × ZMod R => z.2.2) he
    exact Prod.ext (Prod.ext ((cyclicDigits P P).injective (Prod.ext (hx'.2.1.trans hy'.2.1.symm) hf))
      ((cyclicDigits Q Q).injective (Prod.ext (hx'.2.2.trans hy'.2.2.symm) hg))) hk
  have ⟨hix,hiy⟩ := two_eq_flip_inj S f g k hi
  have hord x y (hx : x ∈ S) (hy : y ∈ S) :
      addOrderOf (x - y) = Nat.lcm (Nat.lcm (if f x = f y then 1 else P)
        (if g x = g y then 1 else Q)) (if k x = k y then 1 else R) := by
    have hx' := hS x hx
    have hy' := hS y hy
    have hxp : (dP x).1 = (dP y).1 := hx'.2.1.trans hy'.2.1.symm
    have hyq : (dQ x).1 = (dQ y).1 := hx'.2.2.trans hy'.2.2.symm
    have hp' : addOrderOf ((e x).1.1 - (e y).1.1) = (if f x = f y then 1 else P) := by
      rw [primeSquare_order_of_digits hP]
      change (if (e x).1.1 = (e y).1.1 then 1 else if (dP x).1 = (dP y).1 then P else P ^ 2) = _
      rw [ite_eq_left hxp]
      by_cases hh : f x = f y
      · rw [ite_eq_left hh, ite_eq_left ((cyclicDigits P P).injective (Prod.ext hxp hh))]
      · have hh' : (e x).1.1 ≠ (e y).1.1 := fun he => hh (congrArg (fun a => (cyclicDigits P P a).2) he)
        rw [ite_eq_right hh, ite_eq_right hh']
    have hq' : addOrderOf ((e x).1.2 - (e y).1.2) = (if g x = g y then 1 else Q) := by
      rw [primeSquare_order_of_digits hQ]
      change (if (e x).1.2 = (e y).1.2 then 1 else if (dQ x).1 = (dQ y).1 then Q else Q ^ 2) = _
      rw [ite_eq_left hyq]
      by_cases hh : g x = g y
      · rw [ite_eq_left hh, ite_eq_left ((cyclicDigits Q Q).injective (Prod.ext hyq hh))]
      · have hh' : (e x).1.2 ≠ (e y).1.2 := fun he => hh (congrArg (fun a => (cyclicDigits Q Q a).2) he)
        rw [ite_eq_right hh, ite_eq_right hh']
    have hr' : addOrderOf ((e x).2 - (e y).2) = (if k x = k y then 1 else R) := by
      by_cases hh : k x = k y
      · change addOrderOf (k x - k y) = _
        rw [hh, sub_self, addOrderOf_zero, ite_eq_left rfl]
      · exact (prime_order_of_neq hR hh).trans (ite_eq_right hh).symm
    have hd := order_diff_centerCRT hP hQ hR hPQ.ne hPR.ne hQR.ne x y
    change addOrderOf (x - y) = Nat.lcm
      (Nat.lcm (addOrderOf ((e x).1.1 - (e y).1.1)) (addOrderOf ((e x).1.2 - (e y).1.2)))
      (addOrderOf ((e x).2 - (e y).2)) at hd
    rw [hp',hq',hr'] at hd
    exact hd
  have hsize : R * Q < S.card := by
    have hlt : R < (R - 2) * P := by
      have h1 := Nat.mul_le_mul_left (R - 2) hP3
      have hR5 : 5 ≤ R := by omega
      omega
    have hlt' := Nat.mul_lt_mul_of_pos_right hlt hQ.pos
    rw [mul_assoc] at hlt'
    exact hlt'.trans_le hmass
  have hsize' : P * R < S.card := by
    have hh := Nat.mul_le_mul_left R hPQ.le
    rw [mul_comm R P] at hh
    exact hh.trans_lt hsize
  have hget {x y : ZMod (P ^ 2 * Q ^ 2 * R)} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
      {d : ℕ} (ho : addOrderOf (x - y) = d) : cyclotomic d ℤ ∣ maskPolynomial A := by
    simpa only [ho] using isSpectrum_difference_forces_cyclotomic A B h
      x (hS x hx).1 y (hS y hy).1 hne
  have hPQ' := (Nat.coprime_primes hP hQ).mpr hPQ.ne
  have hPR' := (Nat.coprime_primes hP hR).mpr hPR.ne
  have hQR' := (Nat.coprime_primes hQ hR).mpr hQR.ne
  refine ⟨?_,?_,?_,?_⟩
  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) (he : k x = k y) :
        f x = f y ∨ g x = g y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg f hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2, ite_eq_left he,
        Nat.lcm_one_right, hPQ'.lcm_eq_mul] using hord x y hx hy
    have hh := card_le_of_intersecting_grid_fibers S f g k hi hno
    rw [Fintype.card_fin,Fintype.card_fin,ZMod.card,max_eq_right hPQ.le] at hh
    omega
  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) (he : g x = g y) :
        f x = f y ∨ k x = k y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg f hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2, ite_eq_left he,
        Nat.lcm_one_right, hPR'.lcm_eq_mul] using hord x y hx hy
    have hh := card_le_of_intersecting_grid_fibers S f k g hix hno
    rw [Fintype.card_fin,Fintype.card_fin,ZMod.card,max_eq_right hPR.le,mul_comm Q R] at hh
    omega
  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) (he : f x = f y) :
        g x = g y ∨ k x = k y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg g hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2, ite_eq_left he,
        Nat.lcm_one_left, hQR'.lcm_eq_mul] using hord x y hx hy
    have hh := card_le_of_intersecting_grid_fibers S g k f hiy hno
    rw [Fintype.card_fin,Fintype.card_fin,ZMod.card,max_eq_right hQR.le] at hh
    omega

  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) :
        f x = f y ∨ g x = g y ∨ k x = k y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg f hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2.1, ite_eq_right hn.2.2,
        hPQ'.lcm_eq_mul, (hPR'.mul_left hQR').lcm_eq_mul] using hord x y hx hy
    have hlarge : Fintype.card (Fin P) * Fintype.card (Fin Q) < S.card := by
      rw [Fintype.card_fin,Fintype.card_fin]
      exact (Nat.mul_le_mul_right Q hPR.le).trans_lt hsize
    have hh := card_le_of_cross_compatible_grid_layers S f g k hi hlarge hno
    rw [Fintype.card_fin,Fintype.card_fin,ZMod.card] at hh
    have hQ5 : 5 ≤ Q := by
      have h4 : Q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hQ)
      omega
    have hsmall : 2 * (P + Q - 1) < P * Q := by
      have h₁ : 1 ≤ P - 2 := by omega
      have h₂ : 3 ≤ Q - 2 := by omega
      have hh := Nat.mul_le_mul h₁ h₂
      have hexp : P * Q = (P - 2) * (Q - 2) + 2 * (P - 2) + 2 * (Q - 2) + 4 := by
        calc
          P * Q = (P - 2 + 2) * (Q - 2 + 2) := by
            rw [Nat.sub_add_cancel hP.two_le, Nat.sub_add_cancel hQ.two_le]
          _ = _ := by ring
      omega
    have hRbound : R ≤ (R - 2) * 2 := by omega
    have hbound := Nat.mul_le_mul_right (P + Q - 1) hRbound
    rw [mul_assoc] at hbound
    have hstrict := Nat.mul_lt_mul_of_pos_left hsmall (by omega : 0 < R - 2)
    exact ((hh.trans hbound).trans_lt hstrict).not_ge hmass


/-- The balanced low-positive cross forces all mixed low modes. The
center mass and both square-mode exclusions have been derived inside
the proof. -/
theorem balanced_spectral_cross_forces_mixed_low_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hcard : A.card = P * Q * R)
    (hlP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hlQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hcross : IsType1Cross (lowTriple P Q R '' (↑B : Set _))) :
    (cyclotomic (P * Q) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (Q * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial A) := by
  obtain ⟨c,hc⟩ := hcross
  refine spectral_cross_center_forces_mixed_low_modes hP hQ hR hP3 hPQ hQR A B h c ?_
  exact spectral_cross_center_lower_bound hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne
    A B h hcard hlP hlQ c (fun b hb => hc _ ⟨b,hb,rfl⟩)


/-- Fixing the three low coordinates leaves at most `P*Q` actual
points, indexed by the remaining two high digits. -/
theorem card_le_lowTriple_fiber {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (c : ZMod P × ZMod Q × ZMod R) :
    (B.filter (fun x => lowTriple P Q R x = c)).card ≤ P * Q := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := centerCRT hP hQ hR hPQ hPR hQR
  let f := fun x => (cyclicDigits P P (e x).1.1).2
  let g := fun x => (cyclicDigits Q Q (e x).1.2).2
  have hi : Set.InjOn (fun d => (f d,g d)) (↑(B.filter (fun x => lowTriple P Q R x = c)) : Set _) := by
    intro x hx y hy he
    have hxy := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm
    rw [lowTriple_eq_CRT hP hQ hR hPQ hPR hQR x, lowTriple_eq_CRT hP hQ hR hPQ hPR hQR y] at hxy
    have hp := congrArg (fun z : ZMod P × ZMod Q × ZMod R => z.1) hxy
    have hq := congrArg (fun z : ZMod P × ZMod Q × ZMod R => z.2.1) hxy
    have hr := congrArg (fun z : ZMod P × ZMod Q × ZMod R => z.2.2) hxy
    have hf : f x = f y := congrArg (fun z : Fin P × Fin Q => z.1) he
    have hg : g x = g y := congrArg (fun z : Fin P × Fin Q => z.2) he
    apply e.injective
    exact Prod.ext (Prod.ext ((cyclicDigits P P).injective (Prod.ext hp hf))
      ((cyclicDigits Q Q).injective (Prod.ext hq hg))) hr
  simpa only [Fintype.card_fin] using arm_card_of_digit_injective _ _ _ hi

theorem card_le_four_lowTriple_fibers_of_tetrahedron {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (htet : IsType2Tetrahedron (lowTriple P Q R '' (↑B : Set _))) :
    B.card ≤ 4 * (P * Q) := by
  classical
  obtain ⟨x₀,x₁,y₀,y₁,z₀,z₁,_,_,_,h⟩ := htet
  let S₀ := B.filter (fun x => lowTriple P Q R x = (x₀,y₀,z₀))
  let S₁ := B.filter (fun x => lowTriple P Q R x = (x₀,y₁,z₁))
  let S₂ := B.filter (fun x => lowTriple P Q R x = (x₁,y₀,z₁))
  let S₃ := B.filter (fun x => lowTriple P Q R x = (x₁,y₁,z₀))
  have hcover : B ⊆ (S₀ ∪ S₁) ∪ (S₂ ∪ S₃) := by
    intro b hb
    rcases h (lowTriple P Q R b) ⟨b,hb,rfl⟩ with ha | ha | ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,ha⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,ha⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,ha⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,ha⟩))
  have h₀ : S₀.card ≤ P * Q := card_le_lowTriple_fiber hP hQ hR hPQ hPR hQR B _
  have h₁ : S₁.card ≤ P * Q := card_le_lowTriple_fiber hP hQ hR hPQ hPR hQR B _
  have h₂ : S₂.card ≤ P * Q := card_le_lowTriple_fiber hP hQ hR hPQ hPR hQR B _
  have h₃ : S₃.card ≤ P * Q := card_le_lowTriple_fiber hP hQ hR hPQ hPR hQR B _
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h₀₁ := Finset.card_union_le S₀ S₁
  have h₂₃ := Finset.card_union_le S₂ S₃
  omega

/-- In the ordered odd balanced branch with missing primitive order in
`A`, the no-plane hypothesis and the balanced size derive the cross
shape of `B` and all four mixed low zeros of `A`. -/
theorem balanced_missing_top_no_plane_forces_mixed_low_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hcard : A.card = P * Q * R)
    (hlP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hlQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    IsType1Cross (lowTriple P Q R '' (↑B : Set _)) ∧
    (cyclotomic (P * Q) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (Q * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial A) := by
  have hbcard : B.card = P * Q * R := h.1.trans hcard
  have hB : B.Nonempty := Finset.card_pos.mp (hbcard.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hgeom := (lowTriple_geometry_of_missing_top hP hQ hR A B h hTop hB).resolve_left
    (fun hh => hh hplane)
  have hcross : IsType1Cross (lowTriple P Q R '' (↑B : Set _)) := by
    apply hgeom.resolve_right
    intro htet
    have hcap := card_le_four_lowTriple_fibers_of_tetrahedron hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne
      B htet
    have hr' : 4 < R := by omega
    have hlo := Nat.mul_lt_mul_of_pos_right hr' (Nat.mul_pos hP.pos hQ.pos)
    rw [mul_comm R, ← hbcard] at hlo
    exact hlo.not_ge hcap
  exact ⟨hcross, balanced_spectral_cross_forces_mixed_low_modes hP hQ hR hP3 hPQ hQR A B h
    hcard hlP hlQ hcross⟩

end FugledeP2Q2R
