module
public import OddBalancedCrossedLargeSingleton
public import SingletonTwoSplitRank

public section
open Polynomial
open scoped BigOperators

namespace FugledeP2Q2R

private def crossedLargeCrt {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P^2*Q^2*R) ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R :=
  let h₁ : ((P*P)*(Q*Q)).Coprime R := by
    simpa only [pow_two,pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  let h₂ : (P*P).Coprime (Q*Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans
      ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod R))))

private theorem coordP_cast {n P Q R : ℕ} [NeZero n]
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R) (h : P ∣ n) (x : ZMod n) :
    ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (e x).1.1 = ZMod.castHom h (ZMod P) x := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  change ZMod.castHom _ (ZMod P) (x.val : ZMod (P*P)) = _
  rw [map_natCast]

private theorem coordQ_cast {n P Q R : ℕ} [NeZero n]
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R) (h : Q ∣ n) (x : ZMod n) :
    ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (e x).1.2 = ZMod.castHom h (ZMod Q) x := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  change ZMod.castHom _ (ZMod Q) (x.val : ZMod (Q*Q)) = _
  rw [map_natCast]

private theorem coordR_cast {n P Q R : ℕ} [NeZero n]
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R) (h : R ∣ n) (x : ZMod n) :
    (e x).2 = ZMod.castHom h (ZMod R) x := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  rfl

/-- A same-low-Q difference with unequal low P and unequal R
coordinates has order exactly P²R or P²QR. -/
theorem odd_crossed_large_differing_R_P_order {n P Q R : ℕ}
    [NeZero n] [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R)
    (hp : P ∣ n) (hq : Q ∣ n) (hr : R ∣ n) (x : ZMod n)
    (h₁ : ZMod.castHom hp (ZMod P) x ≠ 0)
    (h₂ : ZMod.castHom hq (ZMod Q) x = 0)
    (h₃ : ZMod.castHom hr (ZMod R) x ≠ 0) :
    addOrderOf x = P^2*R ∨ addOrderOf x = P^2*Q*R := by
  let a := (e x).1.1
  let b := (e x).1.2
  let c := (e x).2
  have hpa : ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) a ≠ 0 := by
    change ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (e x).1.1 ≠ _
    rwa [coordP_cast e hp]
  have hqb : ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) b = 0 := by
    change ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (e x).1.2 = _
    rwa [coordQ_cast e hq]
  have hrc : c ≠ 0 := by change (e x).2 ≠ 0; rwa [coordR_cast e hr]
  have hap : addOrderOf a = P^2 := by
    refine (primeSquare_order_ne_zero hP (fun hh => hpa (by rw [hh,map_zero]))).resolve_left ?_
    intro hh
    exact hpa (primeSquare_cast_eq_zero_of_small_order (by rw [hh]))
  have hbq : addOrderOf b = 1 ∨ addOrderOf b = Q :=
    (Nat.dvd_prime hQ).mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hqb)
  have hcr : addOrderOf c = R := by
    rcases (Nat.dvd_prime hR).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show R • c = 0 by
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])) with hh | hh
    · exact (hrc (AddMonoid.addOrderOf_eq_one_iff.mp hh)).elim
    · exact hh
  have hord : addOrderOf x = Nat.lcm (Nat.lcm (addOrderOf a) (addOrderOf b)) (addOrderOf c) := by
    rw [← AddEquiv.addOrderOf_eq e.toAddEquiv x]
    change addOrderOf (e x) = _
    rw [Prod.addOrderOf,Prod.addOrderOf]
  rcases hbq with hb | hb
  · left
    rw [hord,hap,hb,hcr,Nat.lcm_one_right,
      (((Nat.coprime_primes hP hR).mpr hPR).pow_left 2).lcm_eq_mul]
  · right
    rw [hord,hap,hb,hcr,(((Nat.coprime_primes hP hQ).mpr hPQ).pow_left 2).lcm_eq_mul,
      ((((Nat.coprime_primes hP hR).mpr hPR).pow_left 2).mul_left
        ((Nat.coprime_primes hQ hR).mpr hQR)).lcm_eq_mul]

/-- With different R layers, those two nonzero modes forbid unequal
low-P coordinates within any fixed low-Q class. Each class meeting a
second R layer is then confined even for same-layer pairs. -/
theorem odd_crossed_large_layer_confinement {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hp : P ∣ P^2*Q^2*R) (hq : Q ∣ P^2*Q^2*R) (hr : R ∣ P^2*Q^2*R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hBR : ¬cyclotomic (P^2*R) ℤ ∣ maskPolynomial B)
    (hBQR : ¬cyclotomic (P^2*Q*R) ℤ ∣ maskPolynomial B)
    (htwo : ∀ a ∈ A, ∃ a' ∈ A,
      ZMod.castHom hq (ZMod Q) a = ZMod.castHom hq (ZMod Q) a' ∧
      ZMod.castHom hr (ZMod R) a ≠ ZMod.castHom hr (ZMod R) a') :
    ∀ a ∈ A, ∀ a' ∈ A,
      ZMod.castHom hq (ZMod Q) a = ZMod.castHom hq (ZMod Q) a' →
      ZMod.castHom hp (ZMod P) a = ZMod.castHom hp (ZMod P) a' := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let n := P^2*Q^2*R
  let f := ZMod.castHom hp (ZMod P)
  let g := ZMod.castHom hq (ZMod Q)
  let k := ZMod.castHom hr (ZMod R)
  let e := crossedLargeCrt hP hQ hR hPQ hPR hQR
  have hdif (a : ZMod n) (ha : a ∈ A) (b : ZMod n) (hb : b ∈ A)
      (he : g a = g b) (hn : k a ≠ k b) : f a = f b := by
    by_contra hne
    have ho := odd_crossed_large_differing_R_P_order hP hQ hR hPQ hPR hQR e hp hq hr (a-b)
      (by rw [map_sub]; exact sub_ne_zero.mpr hne)
      (by rw [map_sub,he,sub_self])
      (by rw [map_sub]; exact sub_ne_zero.mpr hn)
    have hm := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) a ha b hb
      (fun hh => hn (congrArg k hh))
    rcases ho with ho | ho
    · exact hBR (by simpa only [ho] using hm)
    · exact hBQR (by simpa only [ho] using hm)
  intro a ha b hb he
  by_cases hn : k a = k b
  · obtain ⟨c,hca,hg,hk⟩ := htwo a ha
    have hac := hdif a ha c hca hg hk
    have hbc := hdif b hb c hca (he.symm.trans hg) (fun hh => hk (hn.trans hh))
    exact hac.trans hbc.symm
  · exact hdif a ha b hb he hn

/-- In the genuinely mixed crossed case each occupied low-Q class
meets at least two R layers: a pure R-class meets all layers, and a
pure P-class cannot put its R lines in a single layer with fewer than
Q < R lines in the whole layer. -/
theorem odd_crossed_large_two_layers_per_low_Q_class {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q < R)
    (hq : Q ∣ P^2*Q^2*R) (hr : R ∣ P^2*Q^2*R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hQpart : (B \ oddCrossedRPart R B).Nonempty) :
    ∀ a ∈ A, ∃ a' ∈ A,
      ZMod.castHom hq (ZMod Q) a = ZMod.castHom hq (ZMod Q) a' ∧
      ZMod.castHom hr (ZMod R) a ≠ ZMod.castHom hr (ZMod R) a' := by
  classical
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (1 < R) := ⟨hR.one_lt⟩
  let g := ZMod.castHom hq (ZMod Q)
  let k := ZMod.castHom hr (ZMod R)
  let E := oddCrossedRPart R A
  let D := A \ E
  obtain ⟨c,hc,hcount⟩ := odd_crossed_actual_periodic_part_layer_count hP hQ hR hPodd hQodd
    hPQ hPR hQR.ne A B h hs hTopA hTopB hPA hQB hAR hRA hRB hQpart
  intro a ha
  let v := g a
  let Ez := E.filter fun x => g x = v
  let Dz := D.filter fun x => g x = v
  have hcl := odd_crossed_lowQ_class_dichotomy hP hQ hR hPodd hQodd hPQ hPR hQR.ne
    A B h hs hTopA hTopB hPA hQB hRB hQpart v
  change (Ez.card = P*R ∧ Dz = ∅ ∧ ∀ j, residueCount hr Ez j = P) ∨
    (Ez = ∅ ∧ Dz.card = P*R) at hcl
  rcases hcl with ⟨_,_,he⟩ | ⟨_,hd⟩
  · have hz : 0 < (Ez.filter fun x => k x = k a + 1).card := by
      change 0 < residueCount hr Ez (k a + 1)
      rw [he]
      exact hP.pos
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hz
    obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb,hg⟩ := Finset.mem_filter.mp hb
    exact ⟨b,oddCrossedRPart_subset R A hb,hg.symm,fun hn =>
      one_ne_zero (add_left_cancel (hk.symm.trans (hn.symm.trans (add_zero (k a)).symm)))⟩
  · by_contra! hfail
    have hsub : Dz ⊆ D.filter (fun x => k x = k a) := by
      intro b hb
      obtain ⟨hb,hgv⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb,(hfail b (Finset.mem_sdiff.mp hb).1 hgv.symm).symm⟩
    have hh := Finset.card_le_card hsub
    change Dz.card ≤ residueCount hr D (k a) at hh
    rw [hd, hcount (k a)] at hh
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left (hc.trans hQR) hP.pos)) hh

/-- A fully confined low-Q class and a genuine nonzero Q mode on the
spectrum suffice for the same CRT complement as on the small-R branch.
Packing uses the low-P confinement directly, so no additional Fourier
order is needed and no separate exact-capacity proof is required. -/
theorem odd_crossed_tiles_of_confined_low_Q_classes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hp : P ∣ P^2*Q^2*R) (hq : Q ∣ P^2*Q^2*R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hconf : ∀ a ∈ A, ∀ a' ∈ A,
      ZMod.castHom hq (ZMod Q) a = ZMod.castHom hq (ZMod Q) a' →
      ZMod.castHom hp (ZMod P) a = ZMod.castHom hp (ZMod P) a') :
    Tiles _ A := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let n := P^2*Q^2*R
  let e := crossedLargeCrt hP hQ hR hPQ hPR hQR
  let f := ZMod.castHom hp (ZMod P)
  let g := ZMod.castHom hq (ZMod Q)
  let S := (squareDigitSet P false true ×ˢ squareDigitSet Q true false) ×ˢ ({0} : Finset (ZMod R))
  let T := S.map e.symm.toEmbedding
  refine ⟨T,unique_add_of_difference_exclusion A T ?_ ?_⟩
  · rw [hs, Finset.card_map, Finset.card_product, Finset.card_product,
      Finset.card_singleton, squareDigitSet_card, squareDigitSet_card, ZMod.card]
    simp only [Bool.toNat_false,Bool.toNat_true,zero_add,add_zero,pow_one,mul_one]
    ring
  · intro a ha a' ha' t ht t' ht' heq
    by_contra hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨huPQ, huR⟩ := Finset.mem_product.mp hu
    obtain ⟨hvPQ, hvR⟩ := Finset.mem_product.mp hv
    obtain ⟨huP, huQ⟩ := Finset.mem_product.mp huPQ
    obtain ⟨hvP, hvQ⟩ := Finset.mem_product.mp hvPQ
    have hdiff : e (a-a') = u-v := by
      change a-a' = e.symm u-e.symm v at heq
      rw [heq,map_sub,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    have hR0 : u.2-v.2 = 0 := by rw [Finset.mem_singleton.mp huR,Finset.mem_singleton.mp hvR,sub_self]
    have huQord : addOrderOf (u.1.2-v.1.2) = 1 ∨ addOrderOf (u.1.2-v.1.2) = Q := by
      rcases squareDigitSet_diff hQ true false _ _ huQ hvQ with h1 | ⟨_,h2⟩ | ⟨hz,_⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · cases hz
    have hg0 : g (a-a') = 0 := by
      rw [← coordQ_cast e hq,hdiff]
      change ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (u.1.2-v.1.2) = 0
      apply primeSquare_cast_eq_zero_of_small_order
      rcases huQord with hh | hh
      · rw [hh]; exact one_dvd _
      · rw [hh]
    have hf0 : f (a-a') = 0 := by
      rw [map_sub,hconf a ha a' ha' (sub_eq_zero.mp (by simpa only [map_sub] using hg0)),sub_self]
    have hPu : ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (u.1.1-v.1.1) = 0 := by
      rw [← show (u-v).1.1 = u.1.1-v.1.1 from rfl,← hdiff,coordP_cast e hp]
      exact hf0
    have hp0 : addOrderOf (u.1.1-v.1.1) = 1 := by
      rcases squareDigitSet_diff hP false true _ _ huP hvP with h1 | ⟨hz,_⟩ | ⟨_,h2⟩
      · exact h1
      · cases hz
      · exfalso
        have hh := addOrderOf_dvd_right_factor_of_cast_eq_zero _ hPu
        rw [h2,pow_two] at hh
        exact hP.ne_one (Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hP.pos).mp
          (by simpa only [mul_one] using hh : P*P ∣ P*1)))
    have hord : addOrderOf (a-a') = addOrderOf (u.1.2-v.1.2) := by
      rw [← AddEquiv.addOrderOf_eq e.toAddEquiv (a-a')]
      change addOrderOf (e (a-a')) = _
      rw [hdiff,Prod.addOrderOf,Prod.addOrderOf]
      change Nat.lcm (Nat.lcm (addOrderOf (u.1.1-v.1.1)) (addOrderOf (u.1.2-v.1.2)))
        (addOrderOf (u.2-v.2)) = _
      rw [hp0,hR0,addOrderOf_zero,Nat.lcm_one_left,Nat.lcm_one_right]
    rcases huQord with hh | hh
    · exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (hord.trans hh)))
    · exact hQB (by simpa only [hord,hh] using
        isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) a ha a' ha' hne)

/-- A missing base mixed order can be replaced by the two verified
singleton-lifted orders once R is larger than the low-class prime. -/
theorem odd_crossed_large_tiles_left_with_modes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A)
    (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hBQ : (B \ oddCrossedRPart R B).Nonempty)
    (hmodes : (¬cyclotomic (P^2*Q) ℤ ∣ maskPolynomial B) ∨
       ((¬cyclotomic (P^2*R) ℤ ∣ maskPolynomial B) ∧
        (¬cyclotomic (P^2*Q*R) ℤ ∣ maskPolynomial B))) :
    Tiles _ A := by
  have hp : P ∣ P^2*Q^2*R := ⟨P*Q^2*R,by ring⟩
  have hq : Q ∣ P^2*Q^2*R := ⟨P^2*Q*R,by ring⟩
  have hr : R ∣ P^2*Q^2*R := Nat.dvd_mul_left _ _
  rcases hmodes with hbase | ⟨hRmode,hQRmode⟩
  · have hlow : cyclotomic P ℤ ∣ maskPolynomial B :=
      opposite_pure_mode_of_nonempty_prime_part hP hp B A _ (isSpectrum_swap h)
        Finset.sdiff_subset hAP (odd_crossed_P_part_periodic hP hQ hR hQodd A B h hTopA hQB)
    have hhigh : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial B := by
      intro hh
      have hdiv := card_dvd_of_prime_power_modes hP B {0,1} (by
        intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simpa using hlow
        · simpa using hh)
      have hdd : P*P ∣ P*(Q*R) := by
        simpa only [(by decide : ({0,1} : Finset ℕ).card = 2),pow_two,h.1,hs,mul_assoc] using hdiv
      exact (hP.coprime_iff_not_dvd.mp (((Nat.coprime_primes hP hQ).mpr hPQ).mul_right
        ((Nat.coprime_primes hP hR).mpr hPR))) (Nat.dvd_of_mul_dvd_mul_left hP.pos hdd)
    obtain ⟨T,hT⟩ := common_complement_of_crossed_nonzero_modes hP hQ hPQ
      ((((Nat.coprime_primes hP hR).mpr hPR).pow_left 2).mul_left
        (((Nat.coprime_primes hQ hR).mpr hQR.ne).pow_left 2))
      B (h.1.trans (hs.trans (by ring))) hQB hhigh hbase
    exact ⟨T,hT A h⟩
  · have ht := odd_crossed_large_two_layers_per_low_Q_class hP hQ hR hPodd hQodd hPQ hPR hQR
      hq hr A B h hs hTopA hTopB hPA hQB hAR hRA hRB hBQ
    exact odd_crossed_tiles_of_confined_low_Q_classes hP hQ hR hPQ hPR hQR.ne hp hq A B h hs hQB
      (odd_crossed_large_layer_confinement hP hQ hR hPQ hPR hQR.ne hp hq hr
        A B h hRmode hQRmode ht)

private theorem transport_part_nonempty_large {n m : ℕ} (e : n = m) (r : ℕ) (A : Finset (ZMod n)) :
    ((oddCrossedRPart r (transportCyclicSet e A)).Nonempty ↔ (oddCrossedRPart r A).Nonempty) ∧
    (((transportCyclicSet e A) \ oddCrossedRPart r (transportCyclicSet e A)).Nonempty ↔
      (A \ oddCrossedRPart r A).Nonempty) := by
  subst m
  simp only [transportCyclicSet_rfl,iff_self,and_self]

private theorem transport_tiles_large {n m : ℕ} (e : n = m) (A : Finset (ZMod n)) :
    Tiles m (transportCyclicSet e A) ↔ Tiles n A := by
  subst m
  rw [transportCyclicSet_rfl]

private theorem odd_crossed_lifted_or_base_nonzero {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hBQ : (B \ oddCrossedRPart R B).Nonempty) :
    (¬cyclotomic (Q^2*P) ℤ ∣ maskPolynomial A) ∨
      (¬cyclotomic (Q^2*R) ℤ ∣ maskPolynomial A) ∧
      (¬cyclotomic (Q^2*P*R) ℤ ∣ maskPolynomial A) := by
  classical
  by_cases hbase : cyclotomic (Q^2*P) ℤ ∣ maskPolynomial A
  · exact Or.inr ⟨odd_crossed_Q2R_nonzero_of_base_zero hP hQ hR hPodd hQodd hPQ hPR hQR
      A B h hs hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ hbase,
      odd_crossed_Q2PR_nonzero_of_base_zero hP hQ hR hPodd hQodd hPQ hPR hQR
        A B h hs hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ hbase⟩
  · exact Or.inl hbase

/-- The entire genuinely mixed odd crossed branch when R is largest.
Both tilings are unconditional, with no smaller-group theorem or
common complement assumed. -/
theorem tiles_both_odd_crossed_mixed_large_singleton {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P < R) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (hRA : (oddCrossedRPart R A).Nonempty)
    (hAP : (A \ oddCrossedRPart R A).Nonempty)
    (hRB : (oddCrossedRPart R B).Nonempty)
    (hBQ : (B \ oddCrossedRPart R B).Nonempty) :
    Tiles _ A ∧ Tiles _ B := by
  let e : P^2*Q^2*R = Q^2*P^2*R := by ring
  let : NeZero (Q^2*P^2*R) := ⟨e ▸ NeZero.ne (P^2*Q^2*R)⟩
  let A' := transportCyclicSet e A
  let B' := transportCyclicSet e B
  have h' : IsSpectrum _ B' A' := isSpectrum_swap ((transportCyclicSet_spectrum e A B).mpr h)
  have hs' : B'.card = Q*P*R := by
    rw [transportCyclicSet_card,h.1,hs,mul_comm Q P]
  have hTopA' : cyclotomic (Q^2*P^2*R) ℤ ∣ maskPolynomial A' := by
    rwa [transportCyclicSet_mask,← e]
  have hTopB' : cyclotomic (Q^2*P^2*R) ℤ ∣ maskPolynomial B' := by
    rwa [transportCyclicSet_mask,← e]
  have hPA' : ¬cyclotomic P ℤ ∣ maskPolynomial A' := by rwa [transportCyclicSet_mask]
  have hQB' : ¬cyclotomic Q ℤ ∣ maskPolynomial B' := by rwa [transportCyclicSet_mask]
  have hAR' : cyclotomic R ℤ ∣ maskPolynomial A' := by rwa [transportCyclicSet_mask]
  have hBR' : cyclotomic R ℤ ∣ maskPolynomial B' := by rwa [transportCyclicSet_mask]
  have hRA' := (transport_part_nonempty_large e R A).1.mpr hRA
  have hAP' := (transport_part_nonempty_large e R A).2.mpr hAP
  have hRB' := (transport_part_nonempty_large e R B).1.mpr hRB
  have hBQ' := (transport_part_nonempty_large e R B).2.mpr hBQ
  have hAm := odd_crossed_lifted_or_base_nonzero hP hQ hR hPodd hQodd hPQ hPR.ne hQR.ne
    A B h hs hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ
  have hBm := odd_crossed_lifted_or_base_nonzero hQ hP hR hQodd hPodd hPQ.symm hQR.ne hPR.ne
    B' A' h' hs' hTopB' hTopA' hQB' hPA' hBR' hRB' hBQ' hRA' hAP'
  exact ⟨odd_crossed_large_tiles_left_with_modes hP hQ hR hPodd hQodd hPQ hPR.ne hQR A B h hs
      hTopA hTopB hPA hQB hAR hRA hAP hRB hBQ (by simpa only [B',transportCyclicSet_mask] using hBm),
    (transport_tiles_large e B).mp (odd_crossed_large_tiles_left_with_modes hQ hP hR hQodd hPodd
      hPQ.symm hQR.ne hPR B' A' h' hs' hTopB' hTopA' hQB' hPA' hBR'
      hRB' hBQ' hRA' hAP' (by simpa only [A',transportCyclicSet_mask] using hAm))⟩

/-- Route the globally pure crossed cases to actual periodicity,
or finish both tilings by the mixed large-R theorem. -/
theorem odd_crossed_large_periodic_or_tiles_both {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P < R) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hs : IsSpectrum _ A B)
    (hsize : A.card = P * Q * R)
    (hTopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hPA : ¬ cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬ cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAmR : cyclotomic R ℤ ∣ maskPolynomial A) (hBmR : cyclotomic R ℤ ∣ maskPolynomial B) :
    (∀ x ∈ A, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), P • t = 0 → x+t ∈ A) ∨
    (∀ x ∈ A, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), R • t = 0 → x+t ∈ A) ∨
    (∀ x ∈ B, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), Q • t = 0 → x+t ∈ B) ∨
    (∀ x ∈ B, ∀ t : ZMod (P ^ 2 * Q ^ 2 * R), R • t = 0 → x+t ∈ B) ∨
    (Tiles (P ^ 2 * Q ^ 2 * R) A ∧ Tiles (P ^ 2 * Q ^ 2 * R) B) := by
  classical
  by_cases hAR : (oddCrossedRPart R A).Nonempty
  · by_cases hAP : (A \ oddCrossedRPart R A).Nonempty
    · by_cases hBR : (oddCrossedRPart R B).Nonempty
      · by_cases hBQ : (B \ oddCrossedRPart R B).Nonempty
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (tiles_both_odd_crossed_mixed_large_singleton hP hQ hR hPodd hQodd hPQ hPR hQR
              A B hs hsize hTopA hTopB hPA hQB hAmR hBmR hAR hAP hBR hBQ))))
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          intro x hx t ht
          have hxR : x ∈ oddCrossedRPart R B := by
            by_contra hh
            exact hBQ ⟨x,Finset.mem_sdiff.mpr ⟨hx,hh⟩⟩
          exact oddCrossedRPart_subset R B (oddCrossedRPart_periodic R B x hxR t ht)
      · refine Or.inr (Or.inr (Or.inl ?_))
        intro x hx t ht
        have hxQ : x ∈ B \ oddCrossedRPart R B :=
          Finset.mem_sdiff.mpr ⟨hx,fun he => hBR ⟨x,he⟩⟩
        exact (Finset.mem_sdiff.mp
          (odd_crossed_Q_part_periodic hP hQ hR hPodd A B hs hTopB hPA x hxQ t ht)).1
    · refine Or.inr (Or.inl ?_)
      intro x hx t ht
      have hxR : x ∈ oddCrossedRPart R A := by
        by_contra hh
        exact hAP ⟨x,Finset.mem_sdiff.mpr ⟨hx,hh⟩⟩
      exact oddCrossedRPart_subset R A (oddCrossedRPart_periodic R A x hxR t ht)
  · refine Or.inl ?_
    intro x hx t ht
    have hxP : x ∈ A \ oddCrossedRPart R A :=
      Finset.mem_sdiff.mpr ⟨hx,fun he => hAR ⟨x,he⟩⟩
    exact (Finset.mem_sdiff.mp
      (odd_crossed_P_part_periodic hP hQ hR hQodd A B hs hTopA hQB x hxP t ht)).1

/-- The large-singleton balanced crossed branch, now without mixedness
assumptions. Only the genuinely periodic alternatives use the stated
smaller-group packages. -/
theorem tiles_both_odd_crossed_balanced_large_singleton {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPodd : 3 ≤ P) (hQodd : 3 ≤ Q) (hPQ : P ≠ Q) (hPR : P < R) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hPA : ¬cyclotomic P ℤ ∣ maskPolynomial A) (hQB : ¬cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A) (hBR : cyclotomic R ℤ ∣ maskPolynomial B)
    (lowerP : PeriodicDescentInputs (P*Q^2*R))
    (lowerQ : PeriodicDescentInputs (P^2*Q*R))
    (lowerR : PeriodicDescentInputs (P^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  have ha : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hb : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr ha)
  rcases odd_crossed_large_periodic_or_tiles_both hP hQ hR hPodd hQodd hPQ hPR hQR
    A B h hs hTopA hTopB hPA hQB hAR hBR with hAP | hAR | hBQ | hBR | hT
  · exact tiles_both_of_torsion_closure_of_eq hP.pos (by ring) A B ha h hAP
      lowerP.spectralTile lowerP.commonComplement
  · exact tiles_both_of_torsion_closure_of_eq hR.pos rfl A B ha h hAR
      lowerR.spectralTile lowerR.commonComplement
  · exact (tiles_both_of_torsion_closure_of_eq hQ.pos (by ring) B A hb (isSpectrum_swap h) hBQ
      lowerQ.spectralTile lowerQ.commonComplement).symm
  · exact (tiles_both_of_torsion_closure_of_eq hR.pos rfl B A hb (isSpectrum_swap h) hBR
      lowerR.spectralTile lowerR.commonComplement).symm
  · exact hT

end FugledeP2Q2R

#print axioms FugledeP2Q2R.odd_crossed_large_differing_R_P_order
#print axioms FugledeP2Q2R.odd_crossed_large_layer_confinement
#print axioms FugledeP2Q2R.odd_crossed_large_two_layers_per_low_Q_class
#print axioms FugledeP2Q2R.odd_crossed_tiles_of_confined_low_Q_classes
#print axioms FugledeP2Q2R.odd_crossed_large_tiles_left_with_modes
#print axioms FugledeP2Q2R.tiles_both_odd_crossed_mixed_large_singleton
#print axioms FugledeP2Q2R.odd_crossed_large_periodic_or_tiles_both
#print axioms FugledeP2Q2R.tiles_both_odd_crossed_balanced_large_singleton
