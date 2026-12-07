module

public import BalancedLowZerosSmallSingleton
public import BalancedGridEnumeration
public import LowPlaneClosure

/-! The unsigned high-digit counting argument for the balanced small singleton. -/

public section

open Polynomial Fuglede.Zp2q2r
open scoped BigOperators ZMod

namespace FugledeP2Q2R

/-- Summing nonnegative rectangular arrays over a balanced low-Q row
rules out every Q-direction contribution when R<Q. Multiplicities
are allowed; no primitive top zero or injectivity is required. -/
theorem balanced_small_singleton_weighted_rows_have_no_Q_lines
    {P Q R : ℕ} {U : Type*} [Fintype U]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hRQ : R < Q)
    (f : U → Fin P → Fin Q → ℕ)
    (hrect : ∀ u i i' j j', f u i j + f u i' j' = f u i j' + f u i' j)
    (hmass : (∑ u, ∑ i, ∑ j, f u i j) = P*R) :
    ∀ u i i' j, f u i j = f u i' j := by
  classical
  let : Nonempty (Fin P) := ⟨⟨0,hP.pos⟩⟩
  let : Nonempty (Fin Q) := ⟨⟨0,hQ.pos⟩⟩
  have he (u : U) := nonnegative_rectangle_decompose (f u) (hrect u)
  choose a b hab using he
  have hsum : Q*(∑ u, ∑ i, a u i) + P*(∑ u, ∑ j, b u j) = P*R := by
    rw [← hmass]
    simp only [hab, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  have hdiv : P ∣ Q*(∑ u, ∑ i, a u i) := by
    have hh : P ∣ Q*(∑ u, ∑ i, a u i) + P*(∑ u, ∑ j, b u j) := by
      rw [hsum]
      exact Nat.dvd_mul_right _ _
    rw [add_comm] at hh
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right P _)).mpr hh
  have hd : P ∣ (∑ u, ∑ i, a u i) := ((Nat.coprime_primes hP hQ).mpr hPQ).dvd_of_dvd_mul_left hdiv
  have hzero : (∑ u, ∑ i, a u i) = 0 := by
    by_contra hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    have hbig := Nat.mul_le_mul_left Q hle
    have hsmall := Nat.mul_lt_mul_of_pos_left hRQ hP.pos
    rw [mul_comm P Q] at hsmall
    omega
  have hz (u : U) (i : Fin P) : a u i = 0 := by
    have hle : a u i ≤ ∑ i', a u i' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hle' : (∑ i', a u i') ≤ ∑ u', ∑ i', a u' i' :=
      Finset.single_le_sum (f := fun u' : U => ∑ i' : Fin P, a u' i')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    exact Nat.eq_zero_of_le_zero (hzero ▸ hle.trans hle')
  intro u i i' j
  simp only [hab,hz,zero_add]

private def smallSingletonWeightedCrt {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P^2*Q^2*R) ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R :=
  let hPq : (P*P).Coprime (Q*Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  let hPr : (P*P).Coprime R := by
    simpa only [pow_two,pow_one] using Nat.coprime_pow_primes 2 1 hP hR hPR
  let hQr : (Q*Q).Coprime R := by
    simpa only [pow_two,pow_one] using Nat.coprime_pow_primes 2 1 hQ hR hQR
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans ((ZMod.chineseRemainder
    (hPr.mul_left hQr)).trans ((ZMod.chineseRemainder hPq).prodCongr (RingEquiv.refl _)))

private theorem smallSingleton_weighted_order {R : ℕ} (hR : Nat.Prime R) :
    addOrderOf (1 : ZMod R) = R := by
  rw [← Nat.cast_one, ZMod.addOrderOf_coe _ hR.ne_zero, Nat.gcd_one_right, Nat.div_one]

/-- At balanced size with R<Q, a pure Q zero and a double-square zero
force the pure P² zero. This is the weighted projection version and
does not assume the primitive top mode vanishes. -/
theorem balanced_small_singleton_Q_and_double_square_force_P_square {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hRQ : R < Q)
    (A : Finset (ZMod (P^2*Q^2*R))) (hcard : A.card = P*Q*R)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hMix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    cyclotomic (P^2) ℤ ∣ maskPolynomial A := by
  classical
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := smallSingletonWeightedCrt hP hQ hR hPQ hPR hRQ.ne.symm
  let dp := cyclicDigits P P
  let dq := cyclicDigits Q Q
  let w := e.symm ((0,0),1)
  have hw : addOrderOf w = R := by
    rw [← AddEquiv.addOrderOf_eq e.toAddEquiv w]
    change addOrderOf (e (e.symm ((0,0),1))) = R
    rw [RingEquiv.apply_symm_apply,Prod.addOrderOf,Prod.addOrderOf]
    simp only [addOrderOf_zero,Nat.lcm_one_left,smallSingleton_weighted_order hR]
  let er : Fin R ≃ ZMod R :=
    Equiv.ofBijective (fun i : Fin R => (i.val : ZMod R))
      ⟨by
        intro a b h
        apply Fin.ext
        have he := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt b.isLt] at he
        exact he, fun x => ⟨⟨x.val,x.val_lt⟩,ZMod.natCast_zmod_val x⟩⟩
  let G (u : ZMod P) (v : ZMod Q) (i : Fin P) (j : Fin Q) (z : ZMod R) :=
    e.symm ((dp.symm (u,i),dq.symm (v,j)),z)
  let f (v : ZMod Q) (u : ZMod P) (i : Fin P) (j : Fin Q) :=
    ∑ z : ZMod R, (if G u v i j z ∈ A then 1 else 0 : ℕ)
  have hOrbit (u v i j z) : alongOrbit R (indicator A) w (G u v i j z) = (f v u i j : ℂ) := by
    rw [alongOrbit]
    dsimp only [f]
    rw [Nat.cast_sum]
    refine Fintype.sum_equiv (er.trans (Equiv.addLeft z)) _ _ (fun t => ?_)
    have he : G u v i j z + t.val • w = G u v i j (z + (t.val : ZMod R)) := by
      apply e.injective
      simp only [G,w,map_add,map_nsmul,RingEquiv.apply_symm_apply]
      exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp [nsmul_eq_mul])
    have ee : ((er.trans (Equiv.addLeft z)) t) = z+(t.val : ZMod R) := rfl
    rw [ee,he,indicator_apply]
    split <;> norm_num
  have hrect (v u i i' j j') : f v u i j + f v u i' j' = f v u i j' + f v u i' j := by
    let dx := dp.symm (u,i)-dp.symm (u,i')
    let dy := dq.symm (v,j)-dq.symm (v,j')
    let s := e.symm ((dx,0),0)
    let t := e.symm ((0,dy),0)
    have hs0 : P • dx = 0 := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
      apply addOrderOf_dvd_right_factor_of_cast_eq_zero
      dsimp only [dx]
      rw [map_sub,← cyclicDigits_fst,← cyclicDigits_fst]
      simp only [dp,Equiv.apply_symm_apply,sub_self]
    have ht0 : Q • dy = 0 := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
      apply addOrderOf_dvd_right_factor_of_cast_eq_zero
      dsimp only [dy]
      rw [map_sub,← cyclicDigits_fst,← cyclicDigits_fst]
      simp only [dq,Equiv.apply_symm_apply,sub_self]
    have hs : P • s = 0 := by
      apply e.injective
      simp only [s,map_nsmul,map_zero,RingEquiv.apply_symm_apply]
      exact Prod.ext (Prod.ext hs0 (nsmul_zero _)) (nsmul_zero _)
    have ht : Q • t = 0 := by
      apply e.injective
      simp only [t,map_nsmul,map_zero,RingEquiv.apply_symm_apply]
      exact Prod.ext (Prod.ext (nsmul_zero _) ht0) (nsmul_zero _)
    have h := square_square_mode_implies_marginal_rectangle hP hQ hR A hMix w s t hw hs ht
      (G u v i' j' 0)
    have hs' : G u v i' j' 0+s = G u v i j' 0 := by
      apply e.injective
      simp only [G,s,map_add,RingEquiv.apply_symm_apply]
      exact Prod.ext (Prod.ext (by dsimp [dx]; abel) (by simp)) (by simp)
    have ht' (k : Fin P) : G u v k j' 0+t = G u v k j 0 := by
      apply e.injective
      simp only [G,t,map_add,RingEquiv.apply_symm_apply]
      exact Prod.ext (Prod.ext (by simp) (by dsimp [dy]; abel)) (by simp)
    rw [hs',ht',ht',hOrbit,hOrbit,hOrbit,hOrbit] at h
    exact_mod_cast h
  let hQn : Q ∣ n := ⟨P^2*Q*R,by dsimp [n]; ring⟩
  let q := ZMod.castHom hQn (ZMod Q)
  have hq (x : ZMod n) : (dq (e x).1.2).1 = q x := by
    rw [cyclicDigits_fst,← ZMod.natCast_zmod_val x,map_natCast]
    change ZMod.castHom _ (ZMod Q) (x.val : ZMod (Q*Q)) = _
    rw [map_natCast,map_natCast]
  have hmass (v : ZMod Q) : (∑ u, ∑ i, ∑ j, f v u i j) = P*R := by
    let U := ZMod P × Fin P × Fin Q × ZMod R
    let H (a : U) := G a.1 v a.2.1 a.2.2.1 a.2.2.2
    let F := (Finset.univ : Finset U).filter (fun a => H a ∈ A)
    have hH (a : U) : e (H a) = ((dp.symm (a.1,a.2.1),dq.symm (v,a.2.2.1)),a.2.2.2) :=
      e.apply_symm_apply _
    have hi : Function.Injective H := by
      intro a b h
      have he := congrArg e h
      rw [hH,hH] at he
      have hp := dp.symm.injective (congrArg (fun y => y.1.1) he)
      have hq' := dq.symm.injective (congrArg (fun y => y.1.2) he)
      have h1 : a.1 = b.1 := congrArg (fun t : ZMod P × Fin P => t.1) hp
      have h2 : a.2.1 = b.2.1 := congrArg Prod.snd hp
      have h3 : a.2.2.1 = b.2.2.1 := congrArg Prod.snd hq'
      have h4 : a.2.2.2 = b.2.2.2 := congrArg (fun t : (ZMod (P*P) × ZMod (Q*Q)) × ZMod R => t.2) he
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    have hImage : F.image H = A.filter (fun x => q x = v) := by
      ext x
      constructor
      · rintro he
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2,
          by rw [← hq,hH,Equiv.apply_symm_apply]⟩
      · intro hx
        obtain ⟨hxA,hxQ⟩ := Finset.mem_filter.mp hx
        let a : U := ((dp (e x).1.1).1,(dp (e x).1.1).2,(dq (e x).1.2).2,(e x).2)
        have ha : H a = x := by
          apply e.injective
          rw [hH]
          have hv : v = (dq (e x).1.2).1 := hxQ.symm.trans (hq x).symm
          dsimp only [a]
          rw [hv]
          exact Prod.ext (Prod.ext (dp.symm_apply_apply _) (dq.symm_apply_apply _)) rfl
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.symm ▸ hxA⟩,ha⟩
    have hF : F.card = ∑ u, ∑ i, ∑ j, f v u i j := by
      simp only [F,Finset.card_filter,H,f]
      change (∑ a : ZMod P × Fin P × Fin Q × ZMod R,
        (if G a.1 v a.2.1 a.2.2.1 a.2.2.2 ∈ A then 1 else 0 : ℕ)) = _
      simp only [Fintype.sum_prod_type]
    have hcount := card_eq_prime_mul_residueCount hQ A hQn hQA v
    change A.card = Q*(A.filter (fun x => q x = v)).card at hcount
    rw [← hImage,Finset.card_image_of_injective _ hi,hF,hcard,
      show P*Q*R = Q*(P*R) by ring] at hcount
    exact (Nat.eq_of_mul_eq_mul_left hQ.pos hcount).symm
  have hsame (v u i i' j) : f v u i j = f v u i' j :=
    balanced_small_singleton_weighted_rows_have_no_Q_lines hP hQ hPQ hRQ (f v) (hrect v) (hmass v) u i i' j
  let s : ZMod n := (n/P : ℕ)
  let b : ZMod n := (n/P^2 : ℕ)
  have hnc : n = (P*Q^2*R)*P := by dsimp [n]; ring
  have hnb : n = (Q^2*R)*(P^2) := by dsimp [n]; ring
  have hsc : n/P = P*Q^2*R := by rw [hnc,Nat.mul_div_cancel _ hP.pos]
  have hbc : n/P^2 = Q^2*R := by rw [hnb,Nat.mul_div_cancel _ (pow_pos hP.pos 2)]
  have hsQ : (e s).1.2 = 0 := by
    dsimp only [s]
    rw [map_natCast,hsc]
    change ((P*Q^2*R : ℕ) : ZMod (Q*Q)) = 0
    rw [ZMod.natCast_eq_zero_iff,← pow_two]
    exact (Nat.dvd_mul_left (Q^2) P).trans (Nat.dvd_mul_right _ R)
  have hsP : ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (e s).1.1 = 0 := by
    dsimp only [s]
    rw [map_natCast,hsc]
    change ZMod.castHom _ (ZMod P) (↑(P*Q^2*R) : ZMod (P*P)) = 0
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
    exact (Nat.dvd_mul_right P (Q^2)).trans (Nat.dvd_mul_right _ R)
  have hx (x : ZMod n) : alongOrbit R (indicator A) w x =
      (f (dq (e x).1.2).1 (dp (e x).1.1).1 (dp (e x).1.1).2 (dq (e x).1.2).2 : ℂ) := by
    have he : G (dp (e x).1.1).1 (dq (e x).1.2).1 (dp (e x).1.1).2
        (dq (e x).1.2).2 (e x).2 = x := by
      apply e.injective
      dsimp only [G]
      rw [RingEquiv.apply_symm_apply]
      exact Prod.ext (Prod.ext (dp.symm_apply_apply _) (dq.symm_apply_apply _)) rfl
    simpa only [he] using hOrbit (dp (e x).1.1).1 (dq (e x).1.2).1 (dp (e x).1.1).2
      (dq (e x).1.2).2 (e x).2
  have hPeriod (x : ZMod n) : alongOrbit R (indicator A) w (x+s) =
      alongOrbit R (indicator A) w x := by
    have heQ : (e (x+s)).1.2 = (e x).1.2 := by
      rw [map_add]
      change (e x).1.2+(e s).1.2 = _
      rw [hsQ,add_zero]
    have heP : (dp (e (x+s)).1.1).1 = (dp (e x).1.1).1 := by
      rw [cyclicDigits_fst,cyclicDigits_fst,map_add]
      change (ZMod.castHom _ (ZMod P)) ((e x).1.1+(e s).1.1) = _
      rw [map_add,hsP,add_zero]
    rw [hx,hx,heQ,heP]
    exact congrArg (Nat.cast : ℕ → ℂ) (hsame _ _ _ _ _)
  have hsOrd : addOrderOf s = P := addOrderOf_cast_cofactor ⟨P*Q^2*R,by rw [hnc,mul_comm]⟩
  have hbOrd : addOrderOf b = P^2 := addOrderOf_cast_cofactor ⟨Q^2*R,by rw [hnb,mul_comm]⟩
  have hbval : b.val = Q^2*R := by
    dsimp only [b]
    rw [hbc,ZMod.val_natCast_of_lt]
    rw [hnb]
    have hlt : 1 < P^2 := one_lt_pow₀ hP.one_lt (by decide)
    exact by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (pow_pos hQ.pos 2) hR.pos)
  have hwd : character n w b = 1 := by
    have hz : w*b = 0 := by
      apply e.injective
      rw [map_mul,map_zero]
      change e (e.symm ((0,0),1)) * e ((n/P^2 : ℕ) : ZMod n) = _
      rw [RingEquiv.apply_symm_apply,map_natCast,hbc]
      apply Prod.ext
      · exact Prod.ext (zero_mul _) (zero_mul _)
      · change (1 : ZMod R) * ↑(Q^2*R) = 0
        rw [one_mul,ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_mul_left _ _
    rw [character_eq_stdAddChar,hz,AddChar.map_zero_eq_one]
  have hsd : character n s b ≠ 1 := by
    intro h
    rw [character_eq_stdAddChar,← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at h
    have hz := ZMod.injective_stdAddChar h
    have hkill : b.val • s = 0 := by
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
      exact hz
    apply hP.coprime_iff_not_dvd.mp ((((Nat.coprime_primes hP hQ).mpr hPQ).pow_right 2).mul_right
      ((Nat.coprime_primes hP hR).mpr hPR))
    simpa only [hsOrd,hbval] using addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
  have hFourier : 𝓕 (alongOrbit R (indicator A) w) b = 0 := by
    by_contra hne
    exact hsd ((periodic_iff_fourier_support (alongOrbit R (indicator A) w) s).mp hPeriod b hne)
  rw [dft_alongOrbit,hwd] at hFourier
  have hsum : (∑ i : Fin R, (1 : ℂ)^i.val) ≠ 0 := by
    simp only [one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Nat.cast_ne_zero]
    exact hR.ne_zero
  have hf := (mul_eq_zero.mp hFourier).resolve_left hsum
  rw [dft_indicator] at hf
  have hmode := (spectral_sum_zero_iff_cyclotomic_order A (-b)).mp hf
  simpa only [addOrderOf_neg,hbOrd] using hmode

/-- The member with nonzero top at balanced size and R<Q cannot have
both pure lows zero unless its mate lies in a proper low-P or low-Q
coset. Neither the mate's primitive mode nor the singleton mode matters. -/
theorem balanced_small_singleton_lone_top_low_zeros_force_plane {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hRQ : R < Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hAt : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    (∃ u : ZMod P, ∀ b ∈ B, (lowTriple P Q R b).1 = u) ∨
      (∃ v : ZMod Q, ∀ b ∈ B, (lowTriple P Q R b).2.1 = v) := by
  have hB : B.Nonempty := Finset.card_pos.mp
    ((h.1.trans hs).symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  apply (double_square_mode_or_low_coordinate_plane hP hQ hR A B h hB hAt).resolve_left
  intro hm
  have hp2 := balanced_small_singleton_Q_and_double_square_force_P_square
    hP hQ hR hPQ hPR hRQ A hs hQA hm
  have hval := card_dvd_of_prime_power_modes hP A ({0,1} : Finset ℕ) (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hPA
    · exact hp2)
  have hd : P^2 ∣ P*Q*R := by simpa [hs] using hval
  rw [pow_two,mul_assoc P Q R] at hd
  exact (hP.coprime_iff_not_dvd.mp (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right
    ((Nat.coprime_primes hP hR).mpr hPR))) (Nat.dvd_of_mul_dvd_mul_left hP.pos hd)

/-- The full balanced small-singleton lone-top low-zero case reduces to the
two named lower spectral-to-tiling implications, without a common-complement
premise and without a lower order obtained by deleting R. -/
theorem tiles_both_balanced_small_singleton_lone_top_low_zeros {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hRQ : R < Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hAt : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hlP : ∀ S : Finset (ZMod (P*Q^2*R)), S.Nonempty → Spectral _ S → Tiles _ S)
    (hlQ : ∀ S : Finset (ZMod (P^2*Q*R)), S.Nonempty → Spectral _ S → Tiles _ S) :
    Tiles _ A ∧ Tiles _ B := by
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  rcases balanced_small_singleton_lone_top_low_zeros_force_plane hP hQ hR hPQ hPR hRQ
    A B h hs hPA hQA hAt with ⟨u,hu⟩ | ⟨v,hv⟩
  · exact tiles_both_of_prime_index_coset _ hP.pos
      (show P^2*Q^2*R = (P*Q^2*R)*P by ring) A B hA h u hu hlP
  · exact tiles_both_of_prime_index_coset _ hQ.pos
      (show P^2*Q^2*R = (P^2*Q*R)*Q by ring) A B hA h v hv hlQ

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_small_singleton_weighted_rows_have_no_Q_lines
#print axioms FugledeP2Q2R.balanced_small_singleton_Q_and_double_square_force_P_square
#print axioms FugledeP2Q2R.balanced_small_singleton_lone_top_low_zeros_force_plane
#print axioms FugledeP2Q2R.tiles_both_balanced_small_singleton_lone_top_low_zeros
