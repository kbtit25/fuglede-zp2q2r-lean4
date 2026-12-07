module

public import BalancedForceQR

public section
open scoped BigOperators ZMod
open Polynomial

namespace FugledeP2Q2R

private theorem weightedQR_prime_order {r : ℕ} (hr : Nat.Prime r) {b : ZMod r}
    (hb : b ≠ 0) : addOrderOf b = r := by
  apply ((Nat.dvd_prime hr).mp ?_).resolve_left
    (fun h => hb (AddMonoid.addOrderOf_eq_one_iff.mp h))
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])

private theorem qrResidueDFT {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (b : ZMod m) :
    𝓕 (fun x : ZMod m => (residueCount (Nat.dvd_mul_right m k) A x : ℂ)) b =
      ∑ a ∈ A, character (m * k) a (scaledPoint m k (-b)) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  rw [dft_eq_sum_character, ← Finset.sum_fiberwise A f
    (fun a => character (m * k) a (scaledPoint m k (-b)))]
  apply Finset.sum_congr rfl
  intro x _
  change character m x (-b) * ↑(A.filter (fun a => f a = x)).card = _
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show character (m * k) a (scaledPoint m k (-b)) = character m (f a) (-b) by
    calc
      _ = character (m * k) (scaledPoint m k (-b)) a := by
        simp only [character_eq_stdAddChar, mul_comm]
      _ = character m (-b) (f a) := character_scaledPoint (-b) a
      _ = _ := by simp only [character_eq_stdAddChar, mul_comm]]
  rw [(Finset.mem_filter.mp ha).2]

private theorem qr_local_rectangle {Q R : ℕ} [NeZero ((Q * Q) * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQR : Q ≠ R)
    (e : ZMod ((Q * Q) * R) ≃+* ZMod (Q * Q) × ZMod R)
    (F : ZMod ((Q * Q) * R) → ℂ)
    (hF : ∀ b : ZMod ((Q * Q) * R), addOrderOf b = Q ^ 2 * R → 𝓕 F b = 0)
    (y y' : ZMod (Q * Q))
    (hyy : Q • (y - y') = 0) (z z' : ZMod R) :
    F (e.symm (y,z)) + F (e.symm (y',z')) =
      F (e.symm (y,z')) + F (e.symm (y',z)) := by
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let s := e.symm (y - y',0)
  let t := e.symm (0,z - z')
  have hs : e s = (y-y',0) := e.apply_symm_apply _
  have ht : e t = (0,z-z') := e.apply_symm_apply _
  have hc s b (hm : e s * e b = 0) : character ((Q * Q) * R) s b = 1 := by
    have h0 : s * b = 0 := e.injective (by simpa only [map_mul, map_zero] using hm)
    rw [character_eq_stdAddChar, h0, AddChar.map_zero_eq_one]
  have h := rectangle_identity_of_separated_support F s t (by
    intro b hb
    by_cases hq : Q • (e b).1 = 0
    · left
      apply hc
      rw [hs]
      change ((y-y') * (e b).1, 0 * (e b).2) = (0,0)
      -- Torsion in the square ring is exactly divisibility by Q.
      have hdiv : Q ∣ (e b).1.val := by
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (e b).1, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff] at hq
        exact (Nat.mul_dvd_mul_iff_left hQ.pos).mp hq
      obtain ⟨j,hj⟩ := hdiv
      have he : (e b).1 = (Q * j : ℕ) := by rw [← hj, ZMod.natCast_zmod_val]
      have h0 : (Q : ZMod (Q*Q)) * (y-y') = 0 := by simpa only [nsmul_eq_mul] using hyy
      rw [he, Nat.cast_mul, ← mul_assoc, mul_comm (y-y') (Q : ZMod (Q*Q)), h0,
        zero_mul, zero_mul]
    by_cases hr : (e b).2 = 0
    · right
      apply hc
      rw [ht]
      change (0 * (e b).1, (z-z') * (e b).2) = (0,0)
      rw [hr, zero_mul, mul_zero]
    exfalso
    have hqord : addOrderOf (e b).1 = Q ^ 2 :=
      (primeSquare_order_ne_zero hQ (fun h => hq (by rw [h,nsmul_zero]))).resolve_left
        (fun h => hq (addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])))
    have hcop : (Q ^ 2).Coprime R := by
      simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hQ hR hQR
    apply hb
    apply hF
    rw [← AddEquiv.addOrderOf_eq e.toAddEquiv b]
    change addOrderOf (e b) = _
    rw [Prod.addOrderOf, hqord, weightedQR_prime_order hR hr, hcop.lcm_eq_mul])
    (e.symm (y',z'))
  have h₁ : e.symm (y',z') + s = e.symm (y,z') := by
    apply e.injective
    simp only [map_add, hs, e.apply_symm_apply]
    change (y' + (y-y'), z' + 0) = (y,z')
    rw [add_sub_cancel, add_zero]
  have h₂ : e.symm (y',z') + t = e.symm (y',z) := by
    apply e.injective
    simp only [map_add, ht, e.apply_symm_apply]
    change (y' + 0, z' + (z-z')) = (y',z)
    rw [add_sub_cancel, add_zero]
  have h₃ : e.symm (y,z') + t = e.symm (y,z) := by
    apply e.injective
    simp only [map_add, ht, e.apply_symm_apply]
    change (y + 0, z' + (z-z')) = (y,z)
    rw [add_sub_cancel, add_zero]
  rwa [h₁,h₂,h₃] at h

private theorem qr_short_rectangle {P Q R : ℕ} [NeZero R]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPQ : P < Q) (hQR : Q ≠ R)
    (f : Fin Q → ZMod R → ℕ)
    (hrect : ∀ i j z w, f i z + f j w = f i w + f j z)
    (hcard : (∑ i, ∑ z, f i z) = P * R) :
    ∀ z, (∑ i, f i z) = P := by
  let : Nonempty (Fin Q) := ⟨⟨0,hQ.pos⟩⟩
  obtain ⟨u,v,huv⟩ := nonnegative_rectangle_decompose f hrect
  have hmass : R * (∑ i, u i) + Q * (∑ z, v z) = P * R := by
    rw [← hcard]
    simp only [huv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  have hd : R ∣ Q * (∑ z, v z) := by
    have he : R ∣ R * (∑ i, u i) + Q * (∑ z, v z) := by rw [hmass]; exact Nat.dvd_mul_left _ _
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right R _)).mpr he
  have hd' : R ∣ ∑ z, v z := (hR.dvd_mul.mp hd).resolve_left
    (hR.coprime_iff_not_dvd.mp ((Nat.coprime_primes hR hQ).mpr hQR.symm))
  have hv : (∑ z, v z) = 0 := by
    by_contra h
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd'
    have h₁ := Nat.mul_le_mul_left Q hl
    have h₂ := Nat.mul_lt_mul_of_pos_right hPQ hR.pos
    omega
  have hu : (∑ i, u i) = P := by
    rw [hv, mul_zero, add_zero, mul_comm P R] at hmass
    exact Nat.eq_of_mul_eq_mul_left hR.pos hmass
  intro z
  have hzero : v z = 0 := Nat.eq_zero_of_le_zero (hv ▸ Finset.single_le_sum
    (fun z _ => Nat.zero_le (v z)) (Finset.mem_univ z))
  simp [huv, hzero, hu]

/-- At balanced size, the pure Q and mixed Q²R zeros alone force the low QR
marginal to be uniform, as long as P<Q. No spectral partner is used. -/
theorem balanced_uniform_QR_of_Q_and_Q2R {n P Q R : ℕ} [NeZero n]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPQ : P < Q) (hQR : Q ≠ R)
    (hM : Q*Q*R ∣ n) (hd : Q*R ∣ n)
    (A : Finset (ZMod n)) (hcard : A.card = P*Q*R)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hQ2R0 : cyclotomic (Q^2*R) ℤ ∣ maskPolynomial A) :
    ∀ x : ZMod (Q*R), residueCount hd A x = P := by
  classical
  obtain ⟨k,hk⟩ := hM
  subst n
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero (Q*Q*R) := ⟨mul_ne_zero (NeZero.ne (Q*Q)) hR.ne_zero⟩
  let : NeZero (Q*R) := ⟨mul_ne_zero hQ.ne_zero hR.ne_zero⟩
  let : NeZero k := ⟨fun h => (NeZero.ne (Q*Q*R*k)) (by simp [h])⟩
  let e := ZMod.chineseRemainder (show (Q*Q).Coprime R from
    ((Nat.coprime_primes hQ hR).mpr hQR).mul_left ((Nat.coprime_primes hQ hR).mpr hQR))
  let d := cyclicDigits Q Q
  let g := ZMod.castHom (Nat.dvd_mul_right (Q*Q*R) k) (ZMod (Q*Q*R))
  let E := e.toEquiv.trans (d.prodCongr (Equiv.refl (ZMod R)))
  let c := ZMod.chineseRemainder ((Nat.coprime_primes hQ hR).mpr hQR)
  let l := ZMod.castHom hd (ZMod (Q*R))
  let hqd : Q ∣ Q*Q*R*k := ((Nat.dvd_mul_right Q Q).trans
    (Nat.dvd_mul_right (Q*Q) R)).trans (Nat.dvd_mul_right (Q*Q*R) k)
  let q := ZMod.castHom hqd (ZMod Q)
  let f (u : ZMod Q) (i : Fin Q) (z : ZMod R) :=
    residueCount (Nat.dvd_mul_right (Q*Q*R) k) A (E.symm ((u,i),z))
  have hfst (a : ZMod (Q*Q*R*k)) : (E (g a)).1.1 = q a := by
    change (d (e (g a)).1).1 = q a
    rw [cyclicDigits_fst, ← ZMod.natCast_zmod_val a]
    repeat rw [map_natCast]
    change ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (a.val : ZMod (Q*Q)) = _
    rw [map_natCast]
  have hsnd (a : ZMod (Q*Q*R*k)) : (E (g a)).2 = (c (l a)).2 := by
    change (e (g a)).2 = (c (l a)).2
    rw [← ZMod.natCast_zmod_val a]
    repeat rw [map_natCast]
    rfl
  have hlow (a : ZMod (Q*Q*R*k)) : (c (l a)).1 = q a := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
    rfl
  have hF (b : ZMod (Q*Q*R)) (hb : addOrderOf b = Q^2*R) :
      𝓕 (fun x : ZMod (Q*Q*R) => (residueCount (Nat.dvd_mul_right (Q*Q*R) k) A x : ℂ)) b = 0 := by
    rw [qrResidueDFT, spectral_sum_zero_iff_cyclotomic_order, scaledPoint_addOrder,
      addOrderOf_neg, hb]
    exact hQ2R0
  have hcardQ (u : ZMod Q) : residueCount hqd A u = P*R := by
    have h := card_eq_prime_mul_residueCount hQ A hqd hQ0 u
    rw [hcard, show P*Q*R = Q*(P*R) by ring] at h
    exact (Nat.eq_of_mul_eq_mul_left hQ.pos h).symm
  have hpoint (u : ZMod Q) (i : Fin Q) (z : ZMod R) (a : ZMod (Q*Q*R*k)) :
     g a = E.symm ((u,i),z) ↔
       q a = u ∧ (E (g a)).1.2 = i ∧ (E (g a)).2 = z := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff, Prod.ext_iff, hfst, and_assoc]
  have hsum (u : ZMod Q) : (∑ i, ∑ z, f u i z) = P*R := by
    let C := A.filter (fun a => q a = u)
    let p := fun a => ((E (g a)).1.2,(E (g a)).2)
    calc
      _ = ∑ x : Fin Q × ZMod R, f u x.1 x.2 := (Fintype.sum_prod_type _).symm
      _ = C.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := p) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro x _
        change (A.filter (fun a => g a = E.symm ((u,x.1),x.2))).card =
          (C.filter (fun a => p a = x)).card
        apply congrArg Finset.card
        ext a
        simp only [C, Finset.mem_filter, hpoint, p, Prod.ext_iff, and_assoc]
      _ = P*R := hcardQ u
  have hrect (u : ZMod Q) (i j : Fin Q) (z w : ZMod R) :
      f u i z + f u j w = f u i w + f u j z := by
    let y := d.symm (u,i)
    let y' := d.symm (u,j)
    have hdi : ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (y-y') = 0 := by
      rw [map_sub, ← cyclicDigits_fst, ← cyclicDigits_fst]
      change (d (d.symm (u,i))).1 - (d (d.symm (u,j))).1 = 0
      simp
    have hy : Q • (y-y') = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hdi)
    exact_mod_cast qr_local_rectangle hQ hR hQR e _ hF y y' hy z w
  intro x
  let u := (c x).1
  let z := (c x).2
  let p := fun a => (E (g a)).1.2
  have hP := qr_short_rectangle hQ hR hPQ hQR (f u) (hrect u) (hsum u) z
  change (A.filter (fun a => l a = x)).card = P
  refine Eq.trans ?_ hP
  rw [Finset.card_eq_sum_card_fiberwise (f := p) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  change ((A.filter (fun a => l a = x)).filter (fun a => p a = i)).card =
    (A.filter (fun a => g a = E.symm ((u,i),z))).card
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter, hpoint, p, and_assoc]
  rw [← c.injective.eq_iff, Prod.ext_iff, hlow, ← hsnd]
  tauto

/-- A uniform weighted residue marginal annihilates the full quotient mode. -/
theorem cyclotomic_mode_of_uniform_residueCount_qr {n m : ℕ} [NeZero n] [NeZero m]
    (hm : 1 < m) (hd : m ∣ n) (A : Finset (ZMod n)) (P : ℕ)
    (h : ∀ x : ZMod m, residueCount hd A x = P) :
    cyclotomic m ℤ ∣ maskPolynomial A := by
  classical
  obtain ⟨k,hk⟩ := hd
  subst n
  let : NeZero k := ⟨fun hz => (NeZero.ne (m*k)) (by simp [hz])⟩
  have ho : addOrderOf (scaledPoint m k (-(1 : ZMod m))) = m := by
    rw [scaledPoint_addOrder, addOrderOf_neg, ZMod.addOrderOf_one]
  suffices hz : (∑ a ∈ A, character (m*k) a (scaledPoint m k (-(1 : ZMod m)))) = 0 by
    simpa only [ho] using (spectral_sum_zero_iff_cyclotomic_order A _).mp hz
  rw [← qrResidueDFT]
  simp only [h, dft_eq_sum_character, ← Finset.sum_mul]
  have hn : -(1 : ZMod m) ≠ 0 := by
    intro hz
    have he := ZMod.addOrderOf_one m
    rw [← addOrderOf_neg, hz, addOrderOf_zero] at he
    omega
  have hc : (∑ x : ZMod m, character m x (-(1 : ZMod m))) = 0 := by
    simp only [character_eq_stdAddChar, mul_comm _ (-(1 : ZMod m))]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hn)
  rw [hc, zero_mul]

/-- At balanced size the Q²R mark forces the QR mark. -/
theorem balanced_QR_zero_of_Q_and_Q2R {n P Q R : ℕ} [NeZero n]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPQ : P < Q) (hQR : Q ≠ R)
    (hM : Q*Q*R ∣ n)
    (A : Finset (ZMod n)) (hcard : A.card = P*Q*R)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hQ2R0 : cyclotomic (Q^2*R) ℤ ∣ maskPolynomial A) :
    cyclotomic (Q*R) ℤ ∣ maskPolynomial A := by
  let : NeZero (Q*R) := ⟨mul_ne_zero hQ.ne_zero hR.ne_zero⟩
  have hd : Q*R ∣ n := (show Q*R ∣ Q*Q*R from ⟨Q,by ring⟩).trans hM
  have hm : 1 < Q*R := (hQ.one_lt.trans_le (Nat.le_mul_of_pos_right Q hR.pos))
  exact cyclotomic_mode_of_uniform_residueCount_qr hm hd A P
    (balanced_uniform_QR_of_Q_and_Q2R hQ hR hPQ hQR hM hd A hcard hQ0 hQ2R0)

/-- In the ordered balanced spectral case the Q mark forces QR, whichever
of the two mixed marks is first obtained from spectral packing. -/
theorem balanced_QR_zero_of_Q {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (hs : IsSpectrum _ A B)
    (hcard : A.card = P*Q*R) (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A) :
    cyclotomic (Q*R) ℤ ∣ maskPolynomial A := by
  rcases balanced_QR_zero_or_Q2R_zero hP hQ hR hPQ hQR A B hs hcard hQ0 with h | h
  · exact h
  · exact balanced_QR_zero_of_Q_and_Q2R hQ hR hPQ hQR.ne ⟨P^2,by rw [pow_two Q]; ring⟩
      A hcard hQ0 h

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_uniform_QR_of_Q_and_Q2R
#print axioms FugledeP2Q2R.balanced_QR_zero_of_Q_and_Q2R
#print axioms FugledeP2Q2R.balanced_QR_zero_of_Q
