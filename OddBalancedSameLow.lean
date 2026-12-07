module

public import OddBalancedCrossed
public import BalancedMarginalPeriod
public import EvenSquaredBalanced
public import LowPlaneClosure

public section
open Polynomial
open scoped BigOperators

namespace FugledeP2Q2R

private theorem coprime_torsion_maps_to_zero {n q r : ℕ} (f : ZMod n →+* ZMod q)
    (hc : r.Coprime q) (s : ZMod n) (hs : r • s = 0) : f s = 0 := by
  have hzero := congrArg f hs
  simp only [nsmul_eq_mul, map_mul, map_natCast, map_zero] at hzero
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime r q).mpr hc
  rw [← hu] at hzero
  have he := congrArg (fun a : ZMod q => (↑(u⁻¹) : ZMod q) * a) hzero
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using he

private theorem small_torsion_maps_to_zero {n q : ℕ} [NeZero n] [NeZero q]
    (hq : Nat.Prime q) (hd : q*q ∣ n) (s : ZMod n) (hs : q • s = 0) :
    ZMod.castHom ((dvd_mul_right q q).trans hd) (ZMod q) s = 0 := by
  let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let f := ZMod.castHom hd (ZMod (q*q))
  have hsmall : q • f s = 0 := by rw [← map_nsmul, hs, map_zero]
  have hz := primeSquare_cast_eq_zero_of_small_order
    ((addOrderOf_dvd_iff_nsmul_eq_zero).mpr hsmall)
  change ZMod.castHom (Nat.dvd_mul_right q q) (ZMod q)
    (ZMod.castHom hd (ZMod (q*q)) s) = 0 at hz
  rw [← ZMod.natCast_zmod_val s, map_natCast, map_natCast] at hz
  rw [← ZMod.natCast_zmod_val s, map_natCast]
  exact hz

private theorem same_low_count_arithmetic {p q r d e : ℕ}
    (h : p*r = d+e) (hqr : q.Coprime r) (hpq : p < q)
    (hr : 0 < r) (hqd : q ∣ d) (hre : r ∣ e) : d = 0 := by
  have hrd : r ∣ d := (Nat.dvd_add_iff_left hre).mpr (h ▸ Nat.dvd_mul_left r p)
  have hbig : q*r ∣ d := hqr.mul_dvd_of_dvd_of_dvd hqd hrd
  by_contra! hd
  have hn : q*r ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hbig
  have hlt : p*r < q*r := Nat.mul_lt_mul_of_pos_right hpq hr
  omega

/-- A vanishing top mode and a uniform low-Q marginal on the same
member force an actual singleton-prime period if the opposite member
is missing the low-P zero. No outside smaller Fuglede input is used. -/
theorem balanced_same_small_missing_low_R_periodic
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q ≠ R) (hPodd : 3 ≤ P)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) :
    ∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), R • t = 0 → b+t ∈ B := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let n := P^2*Q^2*R
  have hqn : n = (P^2*Q*R)*Q := by dsimp [n]; ring
  have hrn : n = (P^2*Q^2)*R := rfl
  have hq2d : Q*Q ∣ n := ⟨P^2 * R, by dsimp [n]; ring⟩
  have hqd : Q ∣ n := (dvd_mul_right Q Q).trans hq2d
  let f := ZMod.castHom hqd (ZMod Q)
  let D := B \ oddCrossedRPart R B
  let E := oddCrossedRPart R B
  have hDB : D ⊆ B := Finset.sdiff_subset
  have hEB : E ⊆ B := oddCrossedRPart_subset R B
  have hD := odd_crossed_Q_part_periodic hP hQ hR hPodd A B h hTopB hPA
  have hE := oddCrossedRPart_periodic R B
  intro b hb t ht
  suffices hbE : b ∈ oddCrossedRPart R B from ((mem_oddCrossedRPart R B b).mp hbE).2 t ht
  by_contra! hbe
  let v := f b
  let C := B.filter fun x => f x = v
  let DC := D.filter fun x => f x = v
  let EC := E.filter fun x => f x = v
  have hCD : DC ⊆ C := by
    intro x hx
    obtain ⟨hxD,hxv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hDB hxD,hxv⟩
  have hCE : EC ⊆ C := by
    intro x hx
    obtain ⟨hxE,hxv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hEB hxE,hxv⟩
  have hpart : C \ EC = DC := by
    ext x
    simp only [C, DC, EC, D, E, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hmass := Finset.card_sdiff_add_card_eq_card hCE
  rw [hpart] at hmass
  have hCv : C.card = P*R := by
    have hc : B.card = Q*C.card := card_eq_prime_mul_residueCount hQ B hqd hQB v
    rw [h.1, hs, show P*Q*R = Q*(P*R) by ring] at hc
    exact Nat.eq_of_mul_eq_mul_left hQ.pos hc.symm
  have hd : Q ∣ DC.card := dvd_card_of_torsion_closed_cyclic hqn hQ.pos DC (by
    intro x hx s hs
    obtain ⟨hxD,hxv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr
      ⟨hD x hxD s hs, by rw [map_add, small_torsion_maps_to_zero hQ hq2d s hs, add_zero, hxv]⟩)
  have hcop := (Nat.coprime_primes hQ hR).mpr hQR
  have he : R ∣ EC.card := dvd_card_of_torsion_closed_cyclic hrn hR.pos EC (by
    intro x hx s hs
    obtain ⟨hxE,hxv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr
      ⟨hE x hxE s hs, by rw [map_add, coprime_torsion_maps_to_zero f hcop.symm s hs, add_zero, hxv]⟩)
  have hz := same_low_count_arithmetic (hCv.symm.trans hmass.symm) hcop hPQ hR.pos hd he
  exact (Finset.notMem_empty b) (Finset.card_eq_zero.mp hz ▸
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbe⟩, rfl⟩)

/-- At the balanced total, a family of counts each divisible by one
of two coprime periods cannot have positive contributions of both types
after partitioning. This is the arithmetic of the same-large-low case. -/
theorem balanced_period_count_homogeneous {ι : Type*} [DecidableEq ι] {p r : ℕ}
    (hpr : p.Coprime r) (S : Finset ι) (c : ι → ℕ)
    (htotal : ∑ a ∈ S, c a = p*r)
    (h : ∀ a ∈ S, p ∣ c a ∨ r ∣ c a) :
    (∀ a ∈ S, p ∣ c a) ∨ (∀ a ∈ S, r ∣ c a) := by
  classical
  let D := S.filter fun a => p ∣ c a
  let E := S.filter fun a => ¬ p ∣ c a
  let d := ∑ a ∈ D, c a
  let e := ∑ a ∈ E, c a
  have hsum : d+e = p*r := by
    rw [← htotal]
    exact Finset.sum_filter_add_sum_filter_not S _ c
  have hd : p ∣ d := Finset.dvd_sum (fun a ha => (Finset.mem_filter.mp ha).2)
  have he : r ∣ e := Finset.dvd_sum (fun a ha =>
    ((h a (Finset.mem_filter.mp ha).1).resolve_left (Finset.mem_filter.mp ha).2))
  by_cases hd0 : d = 0
  · right
    intro a ha
    by_cases ha' : p ∣ c a
    · have hlow : c a ≤ d := Finset.single_le_sum (fun _ _ => Nat.zero_le _) 
        (Finset.mem_filter.mpr ⟨ha, ha'⟩)
      rw [hd0] at hlow
      simp [Nat.eq_zero_of_le_zero hlow]
    · exact (h a ha).resolve_left ha'
  · left
    have hrD : r ∣ d := (Nat.dvd_add_iff_left he).mpr (hsum.symm ▸ Nat.dvd_mul_left r p)
    have hle : p*r ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0)
      (hpr.mul_dvd_of_dvd_of_dvd hd hrD)
    have he0 : e = 0 := by omega
    intro a ha
    by_contra! ha'
    have hlow : c a ≤ e := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨ha, ha'⟩)
    rw [he0] at hlow
    exact ha' (by simp [Nat.eq_zero_of_le_zero hlow])

/-- Bilateral tiling, conditional only on the independently stated
periodic descent input for the smaller group. -/
theorem tiles_both_balanced_same_small_missing_low
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q ≠ R) (hPodd : 3 ≤ P)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (lower : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  have hB : B.Nonempty := Finset.card_pos.mp (by
    rw [h.1, hs]
    exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  exact (tiles_both_of_torsion_closure_of_eq hR.pos rfl B A hB (isSpectrum_swap h)
    (balanced_same_small_missing_low_R_periodic hP hQ hR hPQ hQR hPodd A B h hs hPA hQB hTopB)
    lower.spectralTile lower.commonComplement).symm

private def sameLowCrt {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P^2*Q^2*R) ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R :=
  let h₁ : ((P*P)*(Q*Q)).Coprime R := by
    simpa only [pow_two,pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  let h₂ : (P*P).Coprime (Q*Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod R))))

/-- If the opposite spectrum forbids differences of order P², the genuine
P-periodic and R-periodic frequency parts cannot meet the same full Q²
slice. This gives the geometric half of the balanced same-large branch. -/
theorem disjoint_full_Qsquare_slices_of_complementary_parts
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B D E : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hDB : D ⊆ B) (hEB : E ⊆ B) (hDE : Disjoint D E)
    (hD : ∀ a ∈ D, ∀ t, P • t = 0 → a+t ∈ D)
    (hE : ∀ a ∈ E, ∀ t, R • t = 0 → a+t ∈ E)
    (hQd : Q*Q ∣ P^2*Q^2*R) (d e : ZMod (P^2*Q^2*R))
    (hd : d ∈ D) (he : e ∈ E) :
    ZMod.castHom hQd (ZMod (Q*Q)) d ≠ ZMod.castHom hQd (ZMod (Q*Q)) e := by
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let u := sameLowCrt hP hQ hR hPQ hPR hQR
  let f := ZMod.castHom hQd (ZMod (Q*Q))
  have hcast (a : ZMod n) : (u a).1.2 = f a := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
    rfl
  intro hy
  have hy' : (u d).1.2 = (u e).1.2 := by rw [hcast, hcast]; exact hy
  let t := u.symm ((0,0),(u d).2-(u e).2)
  have ht : R • t = 0 := by
    apply u.injective
    rw [map_nsmul, RingEquiv.apply_symm_apply, map_zero]
    simp [nsmul_eq_mul]
  have he' := hE e he t ht
  have hz : u ((e+t)-d) = (((u e).1.1-(u d).1.1,0),0) := by
    rw [map_sub, map_add]
    change u e + u (u.symm ((0,0), (u d).2 - (u e).2)) - u d = _
    rw [RingEquiv.apply_symm_apply]
    apply Prod.ext
    · exact Prod.ext (by simp) (by simpa using (sub_eq_zero.mpr hy'.symm))
    · change (u e).2+((u d).2-(u e).2)-(u d).2 = 0
      abel
  have hne : e+t ≠ d := by
    intro heq
    exact (Finset.disjoint_left.mp hDE hd) (heq ▸ he')
  have ho : addOrderOf ((e+t)-d) = addOrderOf ((u e).1.1-(u d).1.1) := by
    rw [← AddEquiv.addOrderOf_eq u.toAddEquiv ((e+t)-d)]
    change addOrderOf (u ((e+t)-d)) = _
    rw [hz, Prod.addOrderOf, Prod.addOrderOf, addOrderOf_zero, addOrderOf_zero,
      Nat.lcm_one_right, Nat.lcm_one_right]
  have hx : ((u e).1.1-(u d).1.1) ≠ 0 := by
    intro hzero
    rw [hzero, addOrderOf_zero] at ho
    exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp ho))
  rcases primeSquare_order_ne_zero hP hx with hsmall | hlarge
  · have hkill : P • ((e+t)-d) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ho,hsmall])
    have hd' := hD d hd ((e+t)-d) hkill
    have hcalc : d+((e+t)-d) = e+t := by abel
    rw [hcalc] at hd'
    exact (Finset.disjoint_left.mp hDE hd') he'
  · exact hP2 (by simpa only [ho,hlarge] using
      isSpectrum_difference_forces_cyclotomic A B h _ (hEB he') _ (hDB hd) hne)

private theorem count_in_low_Qsquare_class {n q : ℕ} [NeZero n] [NeZero q] [NeZero (q*q)]
    (hqd : q*q ∣ n) (B : Finset (ZMod n)) (y : ZMod (q*q))
    (hcount : ∀ z, qLow q z = qLow q y → residueCount hqd B z = residueCount hqd B y) :
    (B.filter (fun x => qLow q (ZMod.castHom hqd (ZMod (q*q)) x) = qLow q y)).card =
      q * residueCount hqd B y := by
  classical
  let f := ZMod.castHom hqd (ZMod (q*q))
  let C := B.filter fun x => qLow q (f x) = qLow q y
  let Y := Finset.univ.filter fun z : ZMod (q*q) => qLow q z = qLow q y
  have hY' : Y = fiberPreimage (k := q) {qLow q y} := by
    rw [fiberPreimage_eq_filter]
    ext z
    change z ∈ (Finset.univ.filter fun x : ZMod (q*q) => qLow q x = qLow q y) ↔
      z ∈ (Finset.univ.filter fun x : ZMod (q*q) =>
        qLow q x ∈ ({qLow q y} : Finset (ZMod q)))
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
  have hY : Y.card = q := by rw [hY', card_fiberPreimage]; simp
  have hsum := Finset.card_eq_sum_card_fiberwise (s := C) (t := Y) (f := f) (by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  change C.card = _
  calc
    C.card = ∑ z ∈ Y, (C.filter fun x => f x = z).card := hsum
    _ = ∑ _z ∈ Y, residueCount hqd B y := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      have heq : (C.filter fun x => f x = z) = B.filter (fun x => f x = z) := by
        ext x
        simp only [C, Finset.mem_filter]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · exact fun h => ⟨⟨h.1, (congrArg (qLow q) h.2).trans hz'⟩, h.2⟩
      rw [heq]
      exact hcount z hz'
    _ = _ := by simp [hY]

/-- Balanced same-large geometry plus its actual unsigned Q² marginal:
either the set has an actual P- or R-period, or it is confined to a
single low-Q class. The cyclotomic modes are genuine mask divisibilities. -/
theorem balanced_same_large_period_or_low_class
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hQodd : 3 ≤ Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hQA : ¬cyclotomic Q ℤ ∣ maskPolynomial A)
    (hP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hQ2 : cyclotomic (Q^2) ℤ ∣ maskPolynomial B)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) :
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → b+t ∈ B) ∨
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), R • t = 0 → b+t ∈ B) ∨
    ∃ v : ZMod Q, ∀ b ∈ B, ZMod.castHom
      ((dvd_mul_right Q Q).trans (show Q*Q ∣ P^2*Q^2*R from ⟨P^2*R, by ring⟩))
      (ZMod Q) b = v := by
  classical
  let n := P^2*Q^2*R
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let E := oddCrossedRPart R B
  let D := B \ E
  let hqd : Q*Q ∣ n := ⟨P^2*R, by dsimp [n]; ring⟩
  let hq : Q ∣ n := (Nat.dvd_mul_right Q Q).trans hqd
  let f := ZMod.castHom hqd (ZMod (Q*Q))
  let g := ZMod.castHom hq (ZMod Q)
  have hg (x : ZMod n) : qLow Q (f x) = g x := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hpn : n = (P*Q^2*R)*P := by dsimp [n]; ring
  have hrn : n = (P^2*Q^2)*R := rfl
  have hDB : D ⊆ B := Finset.sdiff_subset
  have hEB : E ⊆ B := oddCrossedRPart_subset R B
  have hDE : Disjoint D E := Finset.sdiff_disjoint
  have hD := odd_crossed_P_part_periodic hP hQ hR hQodd B A (isSpectrum_swap h) hTopB hQA
  have hE := oddCrossedRPart_periodic R B
  have hpart : D ∪ E = B := Finset.sdiff_union_of_subset hEB
  have hsize : B.card = P*Q*R := h.1.trans hs
  have huniform (a b : ZMod (Q*Q)) (hab : qLow Q a = qLow Q b) :
      residueCount hqd B a = residueCount hqd B b :=
    square_mode_uniform_high_residueCount hQ B hqd hQ2 a b hab
  let fs (F : Finset (ZMod n)) (y : ZMod (Q*Q)) := F.filter fun x => f x = y
  have hslice_D (y : ZMod (Q*Q)) : P ∣ (fs D y).card :=
    dvd_card_of_torsion_closed_cyclic hpn hP.pos _ (by
      intro x hx t ht
      obtain ⟨hxD,hxy⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hD x hxD t ht, by
        rw [map_add, coprime_torsion_maps_to_zero f
          (by simpa [pow_two] using Nat.coprime_pow_primes 1 2 hP hQ hPQ) t ht,
          add_zero,hxy]⟩)
  have hslice_E (y : ZMod (Q*Q)) : R ∣ (fs E y).card :=
    dvd_card_of_torsion_closed_cyclic hrn hR.pos _ (by
      intro x hx t ht
      obtain ⟨hxE,hxy⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hE x hxE t ht, by
        rw [map_add, coprime_torsion_maps_to_zero f
          (by simpa [pow_two] using Nat.coprime_pow_primes 1 2 hR hQ hQR.symm) t ht,
          add_zero,hxy]⟩)
  have hsD {d : ZMod n} (hd : d ∈ D) : fs B (f d) = fs D (f d) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxB,hx⟩ := Finset.mem_filter.mp hx
      have hxE : x ∉ E := fun he =>
        disjoint_full_Qsquare_slices_of_complementary_parts hP hQ hR hPQ hPR hQR
          A B D E h hP2 hDB hEB hDE hD hE hqd d x hd he hx.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxB,hxE⟩,hx⟩
    · intro hx
      exact Finset.mem_filter.mpr ⟨hDB (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have hsE {e : ZMod n} (he : e ∈ E) : fs B (f e) = fs E (f e) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxB,hx⟩ := Finset.mem_filter.mp hx
      have hxD : x ∉ D := fun hd =>
        disjoint_full_Qsquare_slices_of_complementary_parts hP hQ hR hPQ hPR hQR
          A B D E h hP2 hDB hEB hDE hD hE hqd x e hd he hx
      exact Finset.mem_filter.mpr ⟨
        (Finset.mem_union.mp (hpart.symm ▸ hxB)).resolve_left hxD, hx⟩
    · intro hx
      exact Finset.mem_filter.mpr ⟨hEB (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have hcountLow (d : ZMod n) :
      (B.filter fun x => g x = g d).card = Q * residueCount hqd B (f d) := by
    have hc := count_in_low_Qsquare_class hqd B (f d) (fun z hz => huniform z _ hz)
    change (B.filter (fun x => qLow Q (f x) = qLow Q (f d))).card =
      Q * residueCount hqd B (f d) at hc
    simpa only [hg] using hc
  by_cases hmeet : ∃ d ∈ D, ∃ e ∈ E, g d = g e
  · right; right
    obtain ⟨d, hd, e, he, hde⟩ := hmeet
    have hsame : residueCount hqd B (f d) = residueCount hqd B (f e) :=
      huniform _ _ (by rw [hg, hg]; exact hde)
    have hp : P ∣ residueCount hqd B (f d) := by
      change P ∣ (fs B (f d)).card
      rw [hsD hd]
      exact hslice_D _
    have hr : R ∣ residueCount hqd B (f d) := by
      rw [hsame]
      change R ∣ (fs B (f e)).card
      rw [hsE he]
      exact hslice_E _
    have hpos : 0 < residueCount hqd B (f d) :=
      Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hDB hd, rfl⟩⟩
    have hl := Nat.le_of_dvd hpos (((Nat.coprime_primes hP hR).mpr hPR).mul_dvd_of_dvd_of_dvd hp hr)
    have hCL : B ⊆ B.filter fun x => g x = g d := by
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ B)
        (by rw [hsize, hcountLow, show P*Q*R = Q*(P*R) by ring]; exact Nat.mul_le_mul_left Q hl)
      exact heq.symm ▸ Finset.Subset.rfl
    exact ⟨g d,fun b hb => (Finset.mem_filter.mp (hCL hb)).2⟩
  · have hqdD : Q ∣ D.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (by simp)]
      apply Finset.dvd_sum
      intro v _
      by_cases hf : (D.filter fun x => g x = v).Nonempty
      · obtain ⟨d,hd⟩ := hf
        obtain ⟨hd,hv⟩ := Finset.mem_filter.mp hd
        have hfil : (D.filter fun x => g x = v) = B.filter fun x => g x = g d := by
          ext x
          simp only [Finset.mem_filter, hv]
          constructor
          · exact fun hx => ⟨hDB hx.1,hx.2⟩
          · intro hx
            exact ⟨Finset.mem_sdiff.mpr ⟨hx.1,fun hxE =>
              hmeet ⟨d,hd,x,hxE,hv.trans hx.2.symm⟩⟩,hx.2⟩
        rw [hfil, hcountLow]
        exact Nat.dvd_mul_right _ _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty]
        exact dvd_zero _
    have hqdE : Q ∣ E.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (by simp)]
      apply Finset.dvd_sum
      intro v _
      by_cases hf : (E.filter fun x => g x = v).Nonempty
      · obtain ⟨e,he⟩ := hf
        obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
        have hfil : (E.filter fun x => g x = v) = B.filter fun x => g x = g e := by
          ext x
          simp only [Finset.mem_filter, hv]
          constructor
          · exact fun hx => ⟨hEB hx.1,hx.2⟩
          · intro hx
            have hxD : x ∉ D := fun h => hmeet ⟨x,h,e,he,hx.2.trans hv.symm⟩
            exact ⟨(Finset.mem_union.mp (hpart.symm ▸ hx.1)).resolve_left hxD,hx.2⟩
        rw [hfil, hcountLow]
        exact Nat.dvd_mul_right _ _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty]
        exact dvd_zero _
    have hsum := Finset.card_sdiff_add_card_eq_card hEB
    change D.card + E.card = B.card at hsum
    by_cases hd : D = ∅
    · right; left
      have he : B = E := by simpa [hd] using hpart.symm
      intro x hx t ht
      rw [he] at hx ⊢
      exact hE x hx t ht
    · left
      have hpD := dvd_card_of_torsion_closed_cyclic hpn hP.pos D hD
      have hrE := dvd_card_of_torsion_closed_cyclic hrn hR.pos E hE
      have hrD := (Nat.dvd_add_iff_left hrE).mpr
        (hsum.symm ▸ hsize.symm ▸ Nat.dvd_mul_left R (P*Q))
      have hfull := ((Nat.coprime_primes hP hQ).mpr hPQ).mul_dvd_of_dvd_of_dvd hpD hqdD
      have hcop := ((Nat.coprime_primes hP hR).mpr hPR).mul_left
        ((Nat.coprime_primes hQ hR).mpr hQR)
      have hDpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hd)
      have hle := Nat.le_of_dvd hDpos (hcop.mul_dvd_of_dvd_of_dvd hfull hrD)
      rw [hsize] at hsum
      have hEd : E.card = 0 := by omega
      have hBD : B = D := by simpa [Finset.card_eq_zero.mp hEd] using hpart.symm
      intro x hx t ht
      rw [hBD] at hx ⊢
      exact hD x hx t ht

private theorem balanced_Qsquare_mode_of_missing_Q
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B) :
    cyclotomic (Q^2) ℤ ∣ maskPolynomial B := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let n := P^2*Q^2*R
  let u := sameLowCrt hP hQ hR hPQ.ne hPR hQR
  let f (x : ZMod n) := ((u x).1.1, (u x).2)
  by_contra hQ2
  have hfi : Set.InjOn f (↑A : Set _) := by
    intro a ha b hb hab
    by_contra hne
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    have hu : u (a-b) = ((0,(u a).1.2-(u b).1.2),0) := by
      rw [map_sub]
      apply Prod.ext
      · exact Prod.ext (sub_eq_zero.mpr h1) rfl
      · exact sub_eq_zero.mpr h2
    have hord : addOrderOf (a-b) = addOrderOf ((u a).1.2-(u b).1.2) := by
      rw [← AddEquiv.addOrderOf_eq u.toAddEquiv (a-b)]
      change addOrderOf (u (a-b)) = _
      rw [hu, Prod.addOrderOf, Prod.addOrderOf, addOrderOf_zero, addOrderOf_zero,
        Nat.lcm_one_left, Nat.lcm_one_right]
    have hnn : (u a).1.2-(u b).1.2 ≠ 0 := by
      intro hh
      rw [hh, addOrderOf_zero] at hord
      exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hord))
    have hm := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h)
      a ha b hb hne
    rw [hord] at hm
    rcases primeSquare_order_ne_zero hQ hnn with he | he
    · rw [he] at hm
      exact hQB hm
    · rw [he] at hm
      exact hQ2 hm
  have hle : A.card ≤ P*P*R := by
    rw [← Finset.card_image_of_injOn hfi]
    have hh := Finset.card_le_univ (A.image f)
    simpa only [Fintype.card_prod, ZMod.card] using hh
  rw [hs] at hle
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left hPQ hP.pos) hR.pos)) hle

private theorem balanced_Psquare_mode_absent_of_P
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R)
    (A : Finset (ZMod (P^2*Q^2*R))) (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A := by
  intro hP2
  have hh := card_dvd_of_prime_power_modes hP A {0,1} (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hPA
    · simpa using hP2)
  have hd : P^2 ∣ P*Q*R := by
    simpa [hs] using hh
  rw [pow_two, show P*Q*R = P*(Q*R) by ring] at hd
  exact (hP.coprime_iff_not_dvd.mp (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right
    ((Nat.coprime_primes hP hR).mpr hPR))) ((Nat.mul_dvd_mul_iff_left hP.pos).mp hd)

/-- Same missing large-prime signature with actual balanced size and a
vanishing primitive mode. The listed period or proper-coset outcomes
are intrinsic, with no lower-group theorem or cancellation hypothesis. -/
theorem balanced_same_missing_large_reduce
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hQodd : 3 ≤ Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : ¬cyclotomic Q ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B) :
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), P • t = 0 → b+t ∈ B) ∨
    (∀ b ∈ B, ∀ t : ZMod (P^2*Q^2*R), R • t = 0 → b+t ∈ B) ∨
    ∃ v : ZMod Q, ∀ b ∈ B, ZMod.castHom
      ((dvd_mul_right Q Q).trans (show Q*Q ∣ P^2*Q^2*R from ⟨P^2*R, by ring⟩))
      (ZMod Q) b = v :=
  balanced_same_large_period_or_low_class hP hQ hR hPQ.ne hPR hQR hQodd A B h hs hQA
    (balanced_Psquare_mode_absent_of_P hP hQ hR hPQ.ne hPR A hs hPA)
    (balanced_Qsquare_mode_of_missing_Q hP hQ hR hPQ hPR hQR A B h hs hQB) hTopB

/-- Bilateral same-large tiling using only the three explicitly identified
lower-group interfaces for the two periods and the proper coset. -/
theorem tiles_both_balanced_same_missing_large
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hQodd : 3 ≤ Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : ¬cyclotomic Q ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (lowerP : PeriodicDescentInputs (P*Q^2*R))
    (lowerR : PeriodicDescentInputs (P^2*Q^2))
    (lowerQ : ∀ S : Finset (ZMod (P^2*Q*R)), S.Nonempty → Spectral _ S → Tiles _ S) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  have hA : A.Nonempty := Finset.card_pos.mp (by
    rw [hs]
    exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  rcases balanced_same_missing_large_reduce hP hQ hR hPQ hPR hQR hQodd A B h hs hPA hQA
    hQB hTopB with hp | hr | ⟨v, hv⟩
  · exact (tiles_both_of_torsion_closure_of_eq hP.pos (by ring) B A hB (isSpectrum_swap h)
      hp lowerP.spectralTile lowerP.commonComplement).symm
  · exact (tiles_both_of_torsion_closure_of_eq hR.pos rfl B A hB (isSpectrum_swap h)
      hr lowerR.spectralTile lowerR.commonComplement).symm
  · exact tiles_both_of_prime_index_coset _ hQ.pos (by ring) A B hA h v hv lowerQ

end FugledeP2Q2R
#print axioms FugledeP2Q2R.balanced_same_small_missing_low_R_periodic
#print axioms FugledeP2Q2R.tiles_both_balanced_same_small_missing_low
#print axioms FugledeP2Q2R.balanced_period_count_homogeneous
#print axioms FugledeP2Q2R.disjoint_full_Qsquare_slices_of_complementary_parts
#print axioms FugledeP2Q2R.balanced_same_large_period_or_low_class
#print axioms FugledeP2Q2R.balanced_same_missing_large_reduce
#print axioms FugledeP2Q2R.tiles_both_balanced_same_missing_large
