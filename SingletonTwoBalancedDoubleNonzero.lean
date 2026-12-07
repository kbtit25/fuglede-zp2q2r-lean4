module

public import SingletonTwoEvenMixedRank
public import CyclicDigits

public section

open Polynomial
open scoped BigOperators

namespace FugledeP2Q2R

/-- Native CRT coordinates for the two squared primes and the parity
coordinate, used before taking high digits of the representatives. -/
def singletonTwoBalancedCrt {P Q : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2) :
    ZMod (P^2*Q^2*2) ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod 2 :=
  let h₁ : ((P*P)*(Q*Q)).Coprime 2 := by
    simpa only [pow_two,pow_one] using
      (Nat.coprime_pow_primes 2 1 hP Nat.prime_two hP2).mul_left
        (Nat.coprime_pow_primes 2 1 hQ Nat.prime_two hQ2)
  let h₂ : (P*P).Coprime (Q*Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans
      ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod 2))))

/-- The actual high-digit block map, retaining parity. -/
def highParityGrid {n P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)]
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod 2) :
    ZMod n → Fin P × Fin Q × ZMod 2 :=
  fun b => ((cyclicDigits P P (e b).1.1).2, (cyclicDigits Q Q (e b).1.2).2, (e b).2)

private theorem same_high_distinct_square_order {p : ℕ} [NeZero p] [NeZero (p*p)]
    (hp : Nat.Prime p) {x y : ZMod (p*p)} (hne : x ≠ y)
    (hhigh : (cyclicDigits p p x).2 = (cyclicDigits p p y).2) :
    addOrderOf (x-y) = p^2 := by
  rcases primeSquare_order_ne_zero hp (sub_ne_zero.mpr hne) with h₀ | h₁
  · exfalso
    apply hne
    apply (cyclicDigits p p).injective
    refine Prod.ext ?_ hhigh
    rw [cyclicDigits_fst,cyclicDigits_fst,← sub_eq_zero,← map_sub]
    exact primeSquare_cast_eq_zero_of_small_order (by rw [h₀])
  · exact h₁

/-- Each high digit × high digit × parity block contains at most one
actual point of the frequency member. -/
theorem singleton_two_high_parity_grid_injOn {P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)] [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hmP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hmQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    Set.InjOn (highParityGrid (singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2)) (↑B : Set _) := by
  let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
  let g := highParityGrid e
  intro b hb b' hb' he
  change g b = g b' at he
  have hPHi := congrArg Prod.fst he
  have hQHi := congrArg (fun u => u.2.1) he
  have hPar := congrArg (fun u => u.2.2) he
  change (e b).2 = (e b').2 at hPar
  by_contra hn
  have hm := isSpectrum_difference_forces_cyclotomic A B h b hb b' hb' hn
  rw [← AddEquiv.addOrderOf_eq e.toAddEquiv (b-b')] at hm
  change cyclotomic (addOrderOf (e (b-b'))) ℤ ∣ maskPolynomial A at hm
  rw [map_sub, Prod.addOrderOf] at hm
  change cyclotomic
    (Nat.lcm (addOrderOf ((e b).1-(e b').1)) (addOrderOf ((e b).2-(e b').2))) ℤ ∣
      maskPolynomial A at hm
  rw [hPar,sub_self,addOrderOf_zero,Nat.lcm_one_right,Prod.addOrderOf] at hm
  change cyclotomic
    (Nat.lcm (addOrderOf ((e b).1.1-(e b').1.1)) (addOrderOf ((e b).1.2-(e b').1.2))) ℤ ∣
      maskPolynomial A at hm
  by_cases hx : (e b).1.1 = (e b').1.1
  · have hy : (e b).1.2 ≠ (e b').1.2 :=
      fun hh => hn (e.injective (Prod.ext (Prod.ext hx hh) hPar))
    rw [hx,sub_self,addOrderOf_zero,Nat.lcm_one_left,
      same_high_distinct_square_order hQ hy hQHi] at hm
    exact hmQ2 hm
  · by_cases hy : (e b).1.2 = (e b').1.2
    · rw [hy,sub_self,addOrderOf_zero,Nat.lcm_one_right,
        same_high_distinct_square_order hP hx hPHi] at hm
      exact hmP2 hm
    · rw [same_high_distinct_square_order hP hx hPHi,
        same_high_distinct_square_order hQ hy hQHi,
        (Nat.coprime_pow_primes 2 2 hP hQ hPQ).lcm_eq_mul] at hm
      exact hmMix hm

/-- At exact balanced cardinality, every one of the P×Q×2 blocks has
a unique actual representative. -/
theorem singleton_two_high_parity_grid_saturated {P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)] [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*2)
    (hmP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hmQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (v : Fin P × Fin Q × ZMod 2) :
    ∃! b, b ∈ B ∧ highParityGrid (singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2) b = v := by
  classical
  let g := highParityGrid (singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2)
  have hi : Set.InjOn g (↑B : Set _) :=
    singleton_two_high_parity_grid_injOn hP hQ hPQ hP2 hQ2 A B h hmP2 hmQ2 hmMix
  have hsurj : B.image g = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_image_of_injOn hi,h.1,hs,Finset.card_univ,Fintype.card_prod,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ZMod.card,mul_assoc])
  obtain ⟨b,hb,hv⟩ := Finset.mem_image.mp (hsurj.symm ▸ Finset.mem_univ v)
  exact ⟨b,⟨hb,hv⟩,fun b' hb' => hi hb'.1 hb (hb'.2.trans hv.symm)⟩

private theorem prime_square_torsion_reaches_high_digit {p : ℕ}
    [NeZero p] [NeZero (p*p)] (x : ZMod (p*p)) (i : Fin p) :
    ∃ t : ZMod (p*p), p • t = 0 ∧ (cyclicDigits p p (x+t)).2 = i := by
  let e := cyclicDigits p p
  let y := e.symm ((e x).1, i)
  let f := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
  have hzy : e y = ((e x).1,i) := e.apply_symm_apply _
  have hf : f y = f x := by
    rw [← cyclicDigits_fst, ← cyclicDigits_fst]
    have hh := congrArg Prod.fst hzy
    exact hh
  refine ⟨y-x, ?_, ?_⟩
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_right_factor_of_cast_eq_zero _ (show f (y-x) = 0 by rw [map_sub,hf,sub_self]))
  · rw [show x+(y-x) = y by abel]
    exact congrArg Prod.snd hzy

/-- At most one type of entire prime line fits in a given parity slice:
a P-line and a Q-line would meet in the same saturated high-digit
block. This conclusion only needs block injectivity, not saturation. -/
theorem singleton_two_high_parity_layers_separate_periodic_parts
    {n P Q : ℕ} [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)]
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod 2)
    (B D E : Finset (ZMod n))
    (hi : Set.InjOn (highParityGrid e) (↑B : Set _))
    (hD : D ⊆ B) (hE : E ⊆ B) (hDE : Disjoint D E)
    (hDp : ∀ b ∈ D, ∀ t : ZMod n, P • t = 0 → b+t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod n, Q • t = 0 → b+t ∈ E)
    {d v : ZMod n} (hd : d ∈ D) (hv : v ∈ E) :
    (e d).2 ≠ (e v).2 := by
  intro he
  obtain ⟨u, hu, hu'⟩ := prime_square_torsion_reaches_high_digit
    (e d).1.1 (cyclicDigits P P (e v).1.1).2
  obtain ⟨w, hw, hw'⟩ := prime_square_torsion_reaches_high_digit
    (e v).1.2 (cyclicDigits Q Q (e d).1.2).2
  let t₁ := e.symm ((u,0),0)
  let t₂ := e.symm ((0,w),0)
  have ht₁ : P • t₁ = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    change P • e (e.symm ((u,0),0)) = 0
    rw [RingEquiv.apply_symm_apply]
    exact Prod.ext (Prod.ext hu (nsmul_zero _)) (nsmul_zero _)
  have ht₂ : Q • t₂ = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    change Q • e (e.symm ((0,w),0)) = 0
    rw [RingEquiv.apply_symm_apply]
    exact Prod.ext (Prod.ext (nsmul_zero _) hw) (nsmul_zero _)
  have hEd : e (d+t₁) = (((e d).1.1+u,(e d).1.2),(e d).2) := by
    dsimp [t₁]
    rw [map_add, RingEquiv.apply_symm_apply]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
    exact Prod.ext rfl (add_zero _)
  have hEv : e (v+t₂) = (((e v).1.1,(e v).1.2+w),(e v).2) := by
    dsimp [t₂]
    rw [map_add, RingEquiv.apply_symm_apply]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
    exact Prod.ext (add_zero _) rfl
  have hgv : highParityGrid e (d+t₁) = highParityGrid e (v+t₂) := by
    unfold highParityGrid
    rw [hEd,hEv,hu',hw',he]
  have hD₁ := hDp d hd t₁ ht₁
  have hE₁ := hEq v hv t₂ ht₂
  have hEq := hi (hD hD₁) (hE hE₁) hgv
  exact (Finset.disjoint_left.mp hDE hD₁) (hEq.symm ▸ hE₁)

/-- Balanced high-digit saturation and an actual mixed decomposition give
one completely filled P-line layer and one completely filled Q-line layer. -/
theorem singleton_two_high_parity_mixed_full_layers {P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)] [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B D E : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*2)
    (hmP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hmQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hDn : D.Nonempty) (hEn : E.Nonempty) (hDE : Disjoint D E) (hu : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod (P^2*Q^2*2), P • t = 0 → b+t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod (P^2*Q^2*2), Q • t = 0 → b+t ∈ E) :
    let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
    ∃ z₁ z₂ : ZMod 2, z₁ ≠ z₂ ∧
      (∀ i j, ∃! b, b ∈ D ∧ highParityGrid e b = (i,j,z₁)) ∧
      (∀ i j, ∃! b, b ∈ E ∧ highParityGrid e b = (i,j,z₂)) := by
  classical
  dsimp only
  let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
  let g := highParityGrid e
  change ∃ z₁ z₂ : ZMod 2, z₁ ≠ z₂ ∧ (∀ i j, ∃! b, b ∈ D ∧ g b = (i,j,z₁)) ∧
    (∀ i j, ∃! b, b ∈ E ∧ g b = (i,j,z₂))
  have hi := singleton_two_high_parity_grid_injOn hP hQ hPQ hP2 hQ2 A B h hmP2 hmQ2 hmMix
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hE : E ⊆ B := hu ▸ Finset.subset_union_right
  have hsep {x z : ZMod (P^2*Q^2*2)} (hx : x ∈ D) (hz : z ∈ E) :=
    singleton_two_high_parity_layers_separate_periodic_parts e B D E hi hD hE hDE hDp hEq hx hz
  obtain ⟨d,hd⟩ := hDn
  obtain ⟨v,hv⟩ := hEn
  refine ⟨(e d).2,(e v).2,hsep hd hv,?_,?_⟩
  · intro i j
    obtain ⟨b,⟨hb,hg⟩,hbuniq⟩ :=
      singleton_two_high_parity_grid_saturated hP hQ hPQ hP2 hQ2 A B h hs hmP2 hmQ2 hmMix
        (i,j,(e d).2)
    have hpar : (e b).2 = (e d).2 := congrArg (fun u => u.2.2) hg
    have hmem : b ∈ D := (Finset.mem_union.mp (hu.symm ▸ hb)).resolve_right
      (fun hbE => hsep hd hbE hpar.symm)
    exact ⟨b,⟨hmem,hg⟩,fun a ha => hbuniq a ⟨hD ha.1,ha.2⟩⟩
  · intro i j
    obtain ⟨b,⟨hb,hg⟩,hbuniq⟩ :=
      singleton_two_high_parity_grid_saturated hP hQ hPQ hP2 hQ2 A B h hs hmP2 hmQ2 hmMix
        (i,j,(e v).2)
    have hpar : (e b).2 = (e v).2 := congrArg (fun u => u.2.2) hg
    have hmem : b ∈ E := (Finset.mem_union.mp (hu.symm ▸ hb)).resolve_left
      (fun hbD => hsep hbD hv hpar)
    exact ⟨b,⟨hmem,hg⟩,fun a ha => hbuniq a ⟨hE ha.1,ha.2⟩⟩

private theorem fin_prime_cast_ne {p : ℕ} [NeZero p] [NeZero (p*p)] {i j : Fin p}
    (h : i ≠ j) : (i.val : ZMod (p*p)) ≠ j.val := by
  intro he
  apply h
  apply Fin.ext
  have hh := congrArg ZMod.val he
  have hle : p ≤ p*p := Nat.le_mul_of_pos_right p (NeZero.pos p)
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hle),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hle)] at hh
  exact hh

private theorem fin_prime_cast_high_zero {p : ℕ} [NeZero p] [NeZero (p*p)]
    (i : Fin p) : (cyclicDigits p p (i.val : ZMod (p*p))).2 = 0 := by
  apply Fin.ext
  change (i.val : ZMod (p*p)).val / p = (0 : Fin p).val
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le (Nat.le_mul_of_pos_right p (NeZero.pos p))),
    Nat.div_eq_of_lt i.isLt]
  rfl

/-- The explicit low-digit rectangle at fixed parity zero. -/
def singletonTwoLowDigitBoxEmbedding {n P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)]
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod 2) :
    Fin P × Fin Q ↪ ZMod n where
  toFun t := e.symm (((t.1.val : ZMod (P*P)), (t.2.val : ZMod (Q*Q))),0)
  inj' t u h := by
    have hh := e.symm.injective h
    apply Prod.ext
    · by_contra! hne
      exact fin_prime_cast_ne hne (congrArg (fun a => a.1.1) hh)
    · by_contra! hne
      exact fin_prime_cast_ne hne (congrArg (fun a => a.1.2) hh)

noncomputable def singletonTwoLowDigitBox {n P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)]
    (e : ZMod n ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod 2) : Finset (ZMod n) :=
  Finset.univ.map (singletonTwoLowDigitBoxEmbedding e)

/-- The forbidden three orders are exactly all possible nontrivial
differences of the explicit low-digit rectangle. -/
theorem singleton_two_low_digit_box_tiles_partner {P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)] [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*2)
    (hmP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hmQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
    let T := singletonTwoLowDigitBox e
    ∀ x : ZMod (P^2*Q^2*2), ∃! z : ZMod (P^2*Q^2*2) × ZMod (P^2*Q^2*2),
      z.1 ∈ B ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  dsimp only
  let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
  let f := singletonTwoLowDigitBoxEmbedding e
  let T := singletonTwoLowDigitBox e
  apply unique_add_of_difference_exclusion B T
  · rw [h.1,hs, ZMod.card]
    have ht : T.card = P*Q := by
      simp only [T,singletonTwoLowDigitBox,Finset.card_map, Finset.card_univ,
        Fintype.card_prod,Fintype.card_fin]
    rw [ht]
    ring
  · intro b hb b' hb' a ha a' ha' hdiff
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ha'
    change b-b' = f j-f i at hdiff
    by_contra! hn
    have hm := isSpectrum_difference_forces_cyclotomic A B h b hb b' hb' hn
    rw [hdiff,← AddEquiv.addOrderOf_eq e.toAddEquiv (f j-f i)] at hm
    change cyclotomic (addOrderOf (e (f j-f i))) ℤ ∣ maskPolynomial A at hm
    have he (u : Fin P × Fin Q) : e (f u) =
        (((u.1.val : ZMod (P*P)), (u.2.val : ZMod (Q*Q))),0) := e.apply_symm_apply _
    rw [map_sub,he,he,Prod.addOrderOf] at hm
    change cyclotomic
      (Nat.lcm (addOrderOf (((j.1.val : ZMod (P*P)),(j.2.val : ZMod (Q*Q))) -
        ((i.1.val : ZMod (P*P)),(i.2.val : ZMod (Q*Q))))) (addOrderOf ((0 : ZMod 2)-0))) ℤ ∣
        maskPolynomial A at hm
    rw [sub_self,addOrderOf_zero,Nat.lcm_one_right,Prod.addOrderOf] at hm
    change cyclotomic (Nat.lcm (addOrderOf ((j.1.val : ZMod (P*P))-i.1.val))
      (addOrderOf ((j.2.val : ZMod (Q*Q))-i.2.val))) ℤ ∣ maskPolynomial A at hm
    have hne : j ≠ i := by
      intro hji
      exact hn (sub_eq_zero.mp (by rw [hdiff,hji,sub_self]))
    by_cases hPj : j.1 = i.1
    · have hQj : j.2 ≠ i.2 := fun he => hne (Prod.ext hPj he)
      rw [hPj,sub_self,addOrderOf_zero,Nat.lcm_one_left,same_high_distinct_square_order hQ
        (fin_prime_cast_ne hQj) ((fin_prime_cast_high_zero j.2).trans (fin_prime_cast_high_zero i.2).symm)] at hm
      exact hmQ2 hm
    · by_cases hQj : j.2 = i.2
      · rw [hQj,sub_self,addOrderOf_zero,Nat.lcm_one_right,same_high_distinct_square_order hP
          (fin_prime_cast_ne hPj) ((fin_prime_cast_high_zero j.1).trans (fin_prime_cast_high_zero i.1).symm)] at hm
        exact hmP2 hm
      · rw [same_high_distinct_square_order hP
          (fin_prime_cast_ne hPj) ((fin_prime_cast_high_zero j.1).trans (fin_prime_cast_high_zero i.1).symm),
          same_high_distinct_square_order hQ
          (fin_prime_cast_ne hQj) ((fin_prime_cast_high_zero j.2).trans (fin_prime_cast_high_zero i.2).symm),
          (Nat.coprime_pow_primes 2 2 hP hQ hPQ).lcm_eq_mul] at hm
        exact hmMix hm

private theorem primitive_square_partial_sum_nonzero {p : ℕ} (hp : Nat.Prime p)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (p*p)) :
    (∑ i : Fin p, ζ ^ i.val) ≠ 0 := by
  have hroot : ζ^p ≠ 1 := fun h =>
    (not_le_of_gt (by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos))
      (Nat.le_of_dvd hp.pos ((hζ.pow_eq_one_iff_dvd p).mp h))
  have hone : ζ ≠ 1 := fun hh => hroot (by simp [hh])
  rw [Fin.sum_univ_eq_sum_range (fun i => ζ^i) p, geom_sum_eq hone]
  exact div_ne_zero (sub_ne_zero.mpr hroot) (sub_ne_zero.mpr hone)

private theorem primitive_square_pow_of_residue {p k i : ℕ} [NeZero (p*p)]
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (p*p))
    (hi : i < p*p) (hk : (k : ZMod (p*p)) = i) : ζ^k = ζ^i := by
  have hm : k % (p*p) = i := by
    have hh := congrArg ZMod.val hk
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hi] at hh
    exact hh
  calc
    ζ^k = ζ^(k % (p*p) + (p*p)*(k/(p*p))) := by rw [Nat.mod_add_div]
    _ = ζ^i := by rw [hm,pow_add,pow_mul,hζ.pow_eq_one,one_pow,mul_one]

/-- This concrete low-digit rectangle does not vanish at either
pure squared-prime order. -/
theorem singleton_two_low_digit_box_missing_square_modes {P Q : ℕ}
    [NeZero P] [NeZero Q] [NeZero (P*P)] [NeZero (Q*Q)] [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2) :
    let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
    let T := singletonTwoLowDigitBox e
    (¬cyclotomic (P^2) ℤ ∣ maskPolynomial T) ∧ (¬cyclotomic (Q^2) ℤ ∣ maskPolynomial T) := by
  classical
  dsimp only
  let n := P^2*Q^2*2
  let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
  let f := singletonTwoLowDigitBoxEmbedding e
  let T := singletonTwoLowDigitBox e
  have hpCast (u : ZMod n) : ((u.val : ℕ) : ZMod (P*P)) = (e u).1.1 := by
    conv_rhs => rw [← ZMod.natCast_zmod_val u,map_natCast]
    rfl
  have hqCast (u : ZMod n) : ((u.val : ℕ) : ZMod (Q*Q)) = (e u).1.2 := by
    conv_rhs => rw [← ZMod.natCast_zmod_val u,map_natCast]
    rfl
  have he (u : Fin P × Fin Q) : e (f u) =
      (((u.1.val : ZMod (P*P)),(u.2.val : ZMod (Q*Q))),0) := e.apply_symm_apply _
  have hPpos := pow_pos hP.pos 2
  have hQpos := pow_pos hQ.pos 2
  let bP : ZMod n := (n/(P^2) : ℕ)
  let bQ : ZMod n := (n/(Q^2) : ℕ)
  have hoP : addOrderOf bP = P^2 := addOrderOf_cast_cofactor (show P^2 ∣ n from
    ⟨Q^2*2,by dsimp [n]; ring⟩)
  have hoQ : addOrderOf bQ = Q^2 := addOrderOf_cast_cofactor (show Q^2 ∣ n from
    ⟨P^2*2,by dsimp [n]; ring⟩)
  let ζP := ZMod.stdAddChar bP
  let ζQ := ZMod.stdAddChar bQ
  have hζP : IsPrimitiveRoot ζP (P*P) := by
    simpa only [ζP, hoP, pow_two] using stdAddChar_isPrimitiveRoot_addOrder bP
  have hζQ : IsPrimitiveRoot ζQ (Q*Q) := by
    simpa only [ζQ, hoQ, pow_two] using stdAddChar_isPrimitiveRoot_addOrder bQ
  change (¬cyclotomic (P^2) ℤ ∣ maskPolynomial T) ∧ (¬cyclotomic (Q^2) ℤ ∣ maskPolynomial T)
  constructor
  · intro hz
    have hz' := (primitive_mask_zero_iff T hPpos (by simpa only [pow_two] using hζP)).mpr hz
    rw [mask_aeval] at hz'
    change (∑ x ∈ Finset.univ.map f, ζP ^ x.val) = 0 at hz'
    rw [Finset.sum_map] at hz'
    have hterm (t : Fin P × Fin Q) : ζP ^ (f t).val = ζP ^ t.1.val := by
      apply primitive_square_pow_of_residue ζP hζP (t.1.isLt.trans_le (Nat.le_mul_of_pos_right P hP.pos))
      rw [hpCast, he]
    simp only [hterm,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum] at hz'
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hQ.ne_zero)
      (primitive_square_partial_sum_nonzero hP ζP hζP)) hz'
  · intro hz
    have hz' := (primitive_mask_zero_iff T hQpos (by simpa only [pow_two] using hζQ)).mpr hz
    rw [mask_aeval] at hz'
    change (∑ x ∈ Finset.univ.map f, ζQ ^ x.val) = 0 at hz'
    rw [Finset.sum_map] at hz'
    have hterm (t : Fin P × Fin Q) : ζQ ^ (f t).val = ζQ ^ t.2.val := by
      apply primitive_square_pow_of_residue ζQ hζQ (t.2.isLt.trans_le (Nat.le_mul_of_pos_right Q hQ.pos))
      rw [hqCast, he]
    simp only [hterm,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hz'
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hP.ne_zero)
      (primitive_square_partial_sum_nonzero hQ ζQ hζQ)) hz'

theorem singleton_two_balanced_double_nonzero_forces_partner_squares {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*2)
    (hmP2 : ¬cyclotomic (P^2) ℤ ∣ maskPolynomial A)
    (hmQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    (cyclotomic (P^2) ℤ ∣ maskPolynomial B) ∧ (cyclotomic (Q^2) ℤ ∣ maskPolynomial B) := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := singletonTwoBalancedCrt hP hQ hPQ hP2 hQ2
  let T := singletonTwoLowDigitBox e
  have htil := singleton_two_low_digit_box_tiles_partner hP hQ hPQ hP2 hQ2 A B h hs hmP2 hmQ2 hmMix
  have hmode := singleton_two_low_digit_box_missing_square_modes hP hQ hPQ hP2 hQ2
  have hPd : P^2 ∣ P^2*Q^2*2 := ⟨Q^2*2,by ring⟩
  have hQd : Q^2 ∣ P^2*Q^2*2 := ⟨P^2*2,by ring⟩
  exact ⟨(tile_or_complement_has_divisor_mode B T htil hPd (one_lt_pow₀ hP.one_lt (by decide))).resolve_right hmode.1,
    (tile_or_complement_has_divisor_mode B T htil hQd (one_lt_pow₀ hQ.one_lt (by decide))).resolve_right hmode.2⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_high_parity_grid_injOn
#print axioms FugledeP2Q2R.singleton_two_high_parity_grid_saturated
#print axioms FugledeP2Q2R.singleton_two_high_parity_layers_separate_periodic_parts
#print axioms FugledeP2Q2R.singleton_two_high_parity_mixed_full_layers
#print axioms FugledeP2Q2R.singleton_two_low_digit_box_tiles_partner
#print axioms FugledeP2Q2R.singleton_two_low_digit_box_missing_square_modes
#print axioms FugledeP2Q2R.singleton_two_balanced_double_nonzero_forces_partner_squares
