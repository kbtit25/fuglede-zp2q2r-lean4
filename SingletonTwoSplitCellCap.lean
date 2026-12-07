module

public import SingletonTwoPeriodicSplit
public import BalancedGridMass

/-! Actual low-cell homogeneity, saturation and the mixed low mode at singleton two. -/

@[expose] public section

open Polynomial

namespace FugledeP2Q2R

/-- The genuine native joint low cell anchored at a group point. -/
noncomputable def singletonTwoNativeCell {n P Q : ℕ} (hp : P ∣ n) (hq : Q ∣ n)
    (B : Finset (ZMod n)) (x : ZMod n) : Finset (ZMod n) := by
  classical
  exact B.filter (fun z => ZMod.castHom hp (ZMod P) z = ZMod.castHom hp (ZMod P) x ∧
    ZMod.castHom hq (ZMod Q) z = ZMod.castHom hq (ZMod Q) x)

theorem mem_singletonTwoNativeCell {n P Q : ℕ} (hp : P ∣ n) (hq : Q ∣ n)
    (B : Finset (ZMod n)) (x z : ZMod n) :
    z ∈ singletonTwoNativeCell hp hq B x ↔ z ∈ B ∧
      ZMod.castHom hp (ZMod P) z = ZMod.castHom hp (ZMod P) x ∧
      ZMod.castHom hq (ZMod Q) z = ZMod.castHom hq (ZMod Q) x := by
  classical
  exact Finset.mem_filter

private theorem splitCoprimeTorsion {G : Type*} [AddCommGroup G] {p q : ℕ}
    (hc : p.Coprime q) (x : G) (hx : (p * q) • x = 0) :
    ∃ u v : G, p • u = 0 ∧ q • v = 0 ∧ u + v = x := by
  have hh := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one, Nat.cast_one] at hh
  let u := p.gcdB q • (q • x)
  let v := p.gcdA q • (p • x)
  have hu : p • u = 0 := by
    change p • (p.gcdB q • (q • x)) = 0
    rw [← natCast_zsmul, ← zsmul_comm (q • x) (p : ℤ) (p.gcdB q), natCast_zsmul, ← mul_nsmul,
      mul_comm q p, hx, zsmul_zero]
  have hv : q • v = 0 := by
    change q • (p.gcdA q • (p • x)) = 0
    rw [← natCast_zsmul, ← zsmul_comm (p • x) (q : ℤ) (p.gcdA q), natCast_zsmul, ← mul_nsmul,
      hx, zsmul_zero]
  refine ⟨u,v,hu,hv,?_⟩
  change p.gcdB q • (q • x) + p.gcdA q • (p • x) = x
  rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul,
    mul_comm (p.gcdB q), mul_comm (p.gcdA q), add_comm, ← hh, one_zsmul]

private theorem castNative_zero_iff {n p : ℕ} [NeZero n] (hp : p ∣ n) (z : ZMod n) :
    ZMod.castHom hp (ZMod p) z = 0 ↔ p ∣ z.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]

private theorem singletonTwoAxis_cast_zero {n p q : ℕ} [NeZero n]
    (hp : p ∣ n) (hq : q ∣ n) (hd : q ∣ n / p) (i : ZMod p) :
    ZMod.castHom hq (ZMod q) (singletonTwoAxis hp i) = 0 := by
  change ZMod.castHom hq (ZMod q) ((i.val : ZMod n) * ((n / p : ℕ) : ZMod n)) = 0
  rw [map_mul, map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero]

/-- An exact two-layer grid representation of a point in the same native low cell. -/
theorem singleton_two_native_cell_representation {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (hp : P ∣ P ^ 2 * Q ^ 2 * 2) (hq : Q ∣ P ^ 2 * Q ^ 2 * 2)
    (x z : ZMod (P ^ 2 * Q ^ 2 * 2))
    (hxp : ZMod.castHom hp (ZMod P) z = ZMod.castHom hp (ZMod P) x)
    (hxq : ZMod.castHom hq (ZMod Q) z = ZMod.castHom hq (ZMod Q) x) :
    ∃ (i : ZMod P) (j : ZMod Q) (e : Bool),
      z = x + singletonTwoAxis hp i + singletonTwoAxis hq j +
        (if e then singletonTwoAxis (Nat.dvd_mul_left 2 (P^2*Q^2)) (1 : ZMod 2) else 0) := by
  let y := z-x
  have hpv : P ∣ y.val := (castNative_zero_iff hp y).mp (by rw [map_sub,hxp,sub_self])
  have hqv : Q ∣ y.val := (castNative_zero_iff hq y).mp (by rw [map_sub,hxq,sub_self])
  have hc := (Nat.coprime_primes hP hQ).mpr hPQ
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd hpv hqv
  have hy : (P*Q*2) • y = 0 := by
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, hk,
      show P*Q*2*(P*Q*k) = (P^2*Q^2*2)*k by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hco := ((Nat.coprime_primes hP Nat.prime_two).mpr hP2).mul_left
    ((Nat.coprime_primes hQ Nat.prime_two).mpr hQ2)
  obtain ⟨a,b,ha,hb,hab⟩ := splitCoprimeTorsion hco y hy
  obtain ⟨u,v,hu,hv,huv⟩ := splitCoprimeTorsion hc a ha
  obtain ⟨i,rfl⟩ := (singletonTwoAxis_range_iff hp u).mpr hu
  obtain ⟨j,rfl⟩ := (singletonTwoAxis_range_iff hq v).mpr hv
  let hd := Nat.dvd_mul_left 2 (P^2*Q^2)
  obtain ⟨r,rfl⟩ := (singletonTwoAxis_range_iff hd b).mpr hb
  have he : z = x + (singletonTwoAxis hp i + singletonTwoAxis hq j) + singletonTwoAxis hd r := by
    rw [huv, add_assoc, hab, add_comm x, sub_add_cancel]
  rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
  · exact ⟨i,j,false,by simpa only [add_assoc, Bool.false_eq_true, ↓reduceIte,
      singletonTwoAxis_zero] using he⟩
  · exact ⟨i,j,true,by simpa only [add_assoc, ↓reduceIte] using he⟩

private theorem coreCast_axisTwo_zero {m : ℕ} [NeZero (m*2)] (r : ZMod 2) :
    ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m)
      (singletonTwoAxis (Nat.dvd_mul_left 2 m) r) = 0 := by
  apply singletonTwoAxis_cast_zero
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- The actual P/Q periodic parts cannot share a native joint low cell:
their two lines would intersect after deleting parity. -/
theorem singleton_two_native_cell_homogeneous_of_split {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (hp : P ∣ P ^ 2 * Q ^ 2 * 2) (hq : Q ∣ P ^ 2 * Q ^ 2 * 2)
    (A B D E : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hD : D ⊆ B) (hE : E ⊆ B) (hDE : Disjoint D E)
    (hDp : ∀ b ∈ D, ∀ s : ZMod (P^2*Q^2*2), P • s = 0 → b+s ∈ D)
    (hEq : ∀ b ∈ E, ∀ s : ZMod (P^2*Q^2*2), Q • s = 0 → b+s ∈ E)
    {x z : ZMod (P^2*Q^2*2)} (hx : x ∈ D) (hz : z ∈ E)
    (hxp : ZMod.castHom hp (ZMod P) z = ZMod.castHom hp (ZMod P) x)
    (hxq : ZMod.castHom hq (ZMod Q) z = ZMod.castHom hq (ZMod Q) x) : False := by
  obtain ⟨i,j,e,he⟩ := singleton_two_native_cell_representation hP hQ hPQ hP2 hQ2
    hp hq x z hxp hxq
  let u := singletonTwoAxis hp i
  let v := singletonTwoAxis hq j
  let w := singletonTwoAxis (Nat.dvd_mul_left 2 (P^2*Q^2)) (1 : ZMod 2)
  let a := x + u
  have hAd : a ∈ D := hDp x hx u (singletonTwoAxis_nsmul hp i)
  have hv : Q • (-v) = 0 := by
    have hv0 : Q • v = 0 := singletonTwoAxis_nsmul hq j
    rw [← zero_sub v, nsmul_sub, nsmul_zero, hv0, sub_zero]
  have hZe := hEq z hz (-v) hv
  cases e
  · have he' : z + -v = a := by
      change z = x + u + v + 0 at he
      rw [he]
      dsimp only [a]
      abel
    exact (Finset.disjoint_left.mp hDE) hAd (he' ▸ hZe)
  · have he' : z + -v = a+w := by
      change z = x + u + v + w at he
      rw [he]
      dsimp only [a]
      abel
    have hb : a + w ∈ B := hE (he' ▸ hZe)
    have ha : a ∈ B := hD hAd
    let f := ZMod.castHom (Nat.dvd_mul_right (P^2*Q^2) 2) (ZMod (P^2*Q^2))
    have hinj := cast_injOn_of_spectrum_missing_prime Nat.prime_two B A h hA2
    have hf : f (a + w) = f a := by
      rw [map_add, coreCast_axisTwo_zero, add_zero]
    have hw : w = 0 := by
      have heq := hinj hb ha hf
      exact add_left_cancel (heq.trans (add_zero a).symm)
    have hord := singletonTwoAxis_two_order (Nat.dvd_mul_left 2 (P^2*Q^2))
    change addOrderOf w = 2 at hord
    rw [hw,addOrderOf_zero] at hord
    omega

private theorem equal_core_cast_two_lifts {m : ℕ} [NeZero (m*2)] (a b : ZMod (m*2))
    (h : ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m) a =
         ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m) b) :
    a = b ∨ a = b + singletonTwoAxis (Nat.dvd_mul_left 2 m) (1 : ZMod 2) := by
  let f := ZMod.castHom (Nat.dvd_mul_right m 2) (ZMod m)
  have hz : f (a-b) = 0 := by rw [map_sub,h,sub_self]
  have ht := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hz)
  let hd := Nat.dvd_mul_left 2 m
  obtain ⟨r,hr⟩ := (singletonTwoAxis_range_iff hd (a-b)).mpr ht
  rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
  · rw [singletonTwoAxis_zero] at hr
    exact Or.inl (sub_eq_zero.mp hr.symm)
  · right
    rw [hr,add_comm,sub_add_cancel]

/-- Every native low cell fits in the odd projected P×Q grid. At equality,
each point of that grid has an actual lift in this very cell. -/
theorem singleton_two_native_cell_cap_and_full {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (hp : P ∣ P ^ 2 * Q ^ 2 * 2) (hq : Q ∣ P ^ 2 * Q ^ 2 * 2)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (x : ZMod (P ^ 2 * Q ^ 2 * 2)) :
    let C := singletonTwoNativeCell hp hq B x
    C.card ≤ P*Q ∧ (C.card = P*Q → ∀ (i : ZMod P) (j : ZMod Q),
      x + singletonTwoAxis hp i + singletonTwoAxis hq j ∈ C ∨
      x + singletonTwoAxis hp i + singletonTwoAxis hq j +
        singletonTwoAxis (Nat.dvd_mul_left 2 (P^2*Q^2)) (1 : ZMod 2) ∈ C) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let C := singletonTwoNativeCell hp hq B x
  let f := ZMod.castHom (Nat.dvd_mul_right (P^2*Q^2) 2) (ZMod (P^2*Q^2))
  let G : ZMod P × ZMod Q → ZMod (P^2*Q^2*2) :=
    fun ij => x + singletonTwoAxis hp ij.1 + singletonTwoAxis hq ij.2
  let U := (Finset.univ : Finset (ZMod P × ZMod Q)).image (fun ij => f (G ij))
  have hsub : C.image f ⊆ U := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,hpz,hqz⟩ := (mem_singletonTwoNativeCell hp hq B x z).mp hz
    obtain ⟨i,j,e,he⟩ := singleton_two_native_cell_representation hP hQ hPQ hP2 hQ2
      hp hq x z hpz hqz
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
    cases e
    · simpa only [G, Bool.false_eq_true, ↓reduceIte, add_zero] using congrArg f he.symm
    · have hf := congrArg f he.symm
      change f (G (i,j) + singletonTwoAxis (Nat.dvd_mul_left 2 (P^2*Q^2)) 1) =
        f z at hf
      rw [map_add, coreCast_axisTwo_zero, add_zero] at hf
      exact hf
  have hCcard : (C.image f).card = C.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb
    exact cast_injOn_of_spectrum_missing_prime Nat.prime_two B A h hA2
      ((mem_singletonTwoNativeCell hp hq B x a).mp ha).1
      ((mem_singletonTwoNativeCell hp hq B x b).mp hb).1
  have hUcap : U.card ≤ P*Q := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, le_refl]
  refine ⟨(hCcard.symm ▸ Finset.card_le_card hsub).trans hUcap, ?_⟩
  intro he i j
  have hU : C.image f = U := Finset.eq_of_subset_of_card_le hsub
    (by rw [hCcard, show C.card = P*Q from he]; exact hUcap)
  have hm : f (G (i,j)) ∈ C.image f := by
    rw [hU]
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  obtain ⟨a,ha,haeq⟩ := Finset.mem_image.mp hm
  rcases equal_core_cast_two_lifts a (G (i,j)) haeq with rfl | hr
  · exact Or.inl ha
  · exact Or.inr (hr ▸ ha)

private theorem prime_order_of_nonzero_torsion {G : Type*} [AddGroup G] {p : ℕ}
    (hp : Nat.Prime p) (g : G) (hn : g ≠ 0) (ht : p • g = 0) :
    addOrderOf g = p := by
  rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht) with he | he
  · exact (hn (AddMonoid.addOrderOf_eq_one_iff.mp he)).elim
  · exact he

/-- Three diagonal points of a full native low cell provide two same-layer lifts,
so the opposite spectrum has a genuine cyclotomic zero of order P*Q. -/
theorem singleton_two_full_native_cell_forces_PQ_mode {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : 2 < P) (hQ2 : 2 < Q)
    (hp : P ∣ P ^ 2 * Q ^ 2 * 2) (hq : Q ∣ P ^ 2 * Q ^ 2 * 2)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (x : ZMod (P ^ 2 * Q ^ 2 * 2)) (hs : (singletonTwoNativeCell hp hq B x).card = P*Q) :
    cyclotomic (P*Q) ℤ ∣ maskPolynomial A := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let w := singletonTwoAxis (Nat.dvd_mul_left 2 (P^2*Q^2)) (1 : ZMod 2)
  let C := singletonTwoNativeCell hp hq B x
  let g (k : Fin 3) (e : Bool) :=
    x + singletonTwoAxis hp (k.val : ZMod P) + singletonTwoAxis hq (k.val : ZMod Q) +
      (if e then w else 0)
  have hex (k : Fin 3) : ∃ e : Bool, g k e ∈ C := by
    rcases (singleton_two_native_cell_cap_and_full hP hQ hPQ hP2.ne' hQ2.ne' hp hq
      A B h hA2 x).2 hs (k.val : ZMod P) (k.val : ZMod Q) with h0 | h1
    · exact ⟨false,by simpa only [g,Bool.false_eq_true,↓reduceIte,add_zero] using h0⟩
    · exact ⟨true,h1⟩
  choose f hf using hex
  have hpair : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  have go (i j : Fin 3) (hij : i ≠ j) (he : f i = f j) :
      cyclotomic (P*Q) ℤ ∣ maskPolynomial A := by
    let du := singletonTwoAxis hp (i.val : ZMod P) - singletonTwoAxis hp (j.val : ZMod P)
    let dv := singletonTwoAxis hq (i.val : ZMod Q) - singletonTwoAxis hq (j.val : ZMod Q)
    have hne (p : ℕ) (h : 2 < p) : (i.val : ZMod p) ≠ (j.val : ZMod p) := by
      let : NeZero p := ⟨by omega⟩
      intro hh
      apply hij
      apply Fin.ext
      have hh' := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt (i.isLt.trans_le h),
          ZMod.val_natCast_of_lt (j.isLt.trans_le h)] at hh'
      exact hh'
    have hdu : addOrderOf du = P := by
      apply prime_order_of_nonzero_torsion hP
      · exact sub_ne_zero.mpr (fun e => hne P hP2 ((singletonTwoAxis hp).injective e))
      · change P • (singletonTwoAxis hp (i.val : ZMod P) -
          singletonTwoAxis hp (j.val : ZMod P)) = 0
        rw [nsmul_sub,singletonTwoAxis_nsmul,singletonTwoAxis_nsmul,sub_self]
    have hdv : addOrderOf dv = Q := by
      apply prime_order_of_nonzero_torsion hQ
      · exact sub_ne_zero.mpr (fun e => hne Q hQ2 ((singletonTwoAxis hq).injective e))
      · change Q • (singletonTwoAxis hq (i.val : ZMod Q) -
          singletonTwoAxis hq (j.val : ZMod Q)) = 0
        rw [nsmul_sub,singletonTwoAxis_nsmul,singletonTwoAxis_nsmul,sub_self]
    have hord : addOrderOf (g i (f i) - g j (f j)) = P*Q := by
      rw [show g i (f i) - g j (f j) = du + dv by
        dsimp only [g,du,dv]
        rw [he]
        abel]
      rw [(AddCommute.all du dv).addOrderOf_add_eq_mul_addOrderOf_of_coprime
        (by rw [hdu,hdv]; exact (Nat.coprime_primes hP hQ).mpr hPQ),hdu,hdv]
    have hdiff : g i (f i) ≠ g j (f j) := by
      intro hg
      rw [hg,sub_self,addOrderOf_zero] at hord
      exact (hP.one_lt.trans_le (Nat.le_mul_of_pos_right P hQ.pos)).ne' hord.symm
    rw [← hord]
    exact isSpectrum_difference_forces_cyclotomic A B h _ ((mem_singletonTwoNativeCell
      hp hq B x _).mp (hf i)).1 _ ((mem_singletonTwoNativeCell hp hq B x _).mp (hf j)).1 hdiff
  rcases hpair (f 0) (f 1) (f 2) with hh | hh | hh
  · exact go 0 1 (by decide) hh
  · exact go 0 2 (by decide) hh
  · exact go 1 2 (by decide) hh

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_native_cell_representation
#print axioms FugledeP2Q2R.singleton_two_native_cell_homogeneous_of_split
#print axioms FugledeP2Q2R.singleton_two_native_cell_cap_and_full
#print axioms FugledeP2Q2R.singleton_two_full_native_cell_forces_PQ_mode
