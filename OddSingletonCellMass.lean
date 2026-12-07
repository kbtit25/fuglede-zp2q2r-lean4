module

public import BalancedGridMass
public import CyclicDigits

/-! At an arbitrary singleton prime, the actual joint low-PQ cast fiber has prime-divisible
mass when the square-square mode vanishes and vertical pairs are forbidden. -/

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

private def gridCRT {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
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

private theorem primeCast_order_in_square {p : ℕ} (hp : Nat.Prime p) :
    addOrderOf (p : ZMod (p * p)) = p := by
  rw [ZMod.addOrderOf_coe _ (mul_ne_zero hp.ne_zero hp.ne_zero),
    Nat.gcd_eq_right (Nat.dvd_mul_right p p), Nat.mul_div_cancel _ hp.pos]

/-- In an actual spectral pair, each joint low-PQ cell has size divisible
by P or Q if the spatial square-square mode vanishes and the opposite
order-two mode does not. The reduction maps are native cyclic casts. -/
theorem joint_square_low_cell_mass_dvd_of_singleton_nonzero {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPd : P ∣ P ^ 2 * Q ^ 2 * R) (hQd : Q ∣ P ^ 2 * Q ^ 2 * R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hmix : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (hB2 : ¬ cyclotomic R ℤ ∣ maskPolynomial B)
    (u₀ : ZMod P) (v₀ : ZMod Q) :
    let C := A.filter (fun x => ZMod.castHom hPd (ZMod P) x = u₀ ∧
      ZMod.castHom hQd (ZMod Q) x = v₀)
    P ∣ C.card ∨ Q ∣ C.card := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (Nat.Prime R) := ⟨hR⟩
  let N := P ^ 2 * Q ^ 2 * R
  let e := gridCRT hP hQ hR hPQ hPR hQR
  let a := e.symm (((u₀.val : ZMod (P * P)), (v₀.val : ZMod (Q * Q))), 0)
  let s := e.symm ((((P : ℕ) : ZMod (P * P)), 0), 0)
  let t := e.symm ((0, ((Q : ℕ) : ZMod (Q * Q))), 0)
  let w : ZMod N := (P ^ 2 * Q ^ 2 : ℕ)
  let ρ := fun k : Fin R => k.val • ((P ^ 2 * Q ^ 2 : ℕ) : ZMod R)
  let G (i : Fin P) (j : Fin Q) (k : Fin R) :=
    a + i.val • s + j.val • t + k.val • w
  have hsOrd : addOrderOf s = P := by
    change addOrderOf (e.symm.toAddEquiv (((P : ZMod (P * P)),0),0)) = P
    rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf, Prod.addOrderOf]
    simp only [primeCast_order_in_square hP, addOrderOf_zero, Nat.lcm_one_right]
  have htOrd : addOrderOf t = Q := by
    change addOrderOf (e.symm.toAddEquiv ((0,(Q : ZMod (Q * Q))),0)) = Q
    rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf, Prod.addOrderOf]
    simp only [primeCast_order_in_square hQ, addOrderOf_zero, Nat.lcm_one_left,
      Nat.lcm_one_right]
  have hs : ∀ i : Fin P, P • (i.val • s) = 0 := by
    intro i
    have h0 : P • s = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hsOrd])
    rw [smul_comm P i.val, h0, nsmul_zero]
  have ht : ∀ j : Fin Q, Q • (j.val • t) = 0 := by
    intro j
    have h0 : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [htOrd])
    rw [smul_comm Q j.val, h0, nsmul_zero]
  let dP := cyclicDigits P P
  let dQ := cyclicDigits Q Q
  have hw : e w = ((0,0),((P ^ 2 * Q ^ 2 : ℕ) : ZMod R)) := by
    rw [show w = ((P ^ 2 * Q ^ 2 : ℕ) : ZMod N) from rfl, map_natCast]
    apply Prod.ext
    · apply Prod.ext
      · change ((P ^ 2 * Q ^ 2 : ℕ) : ZMod (P * P)) = 0
        rw [ZMod.natCast_eq_zero_iff, pow_two P]
        exact Nat.dvd_mul_right _ _
      · change ((P ^ 2 * Q ^ 2 : ℕ) : ZMod (Q * Q)) = 0
        rw [ZMod.natCast_eq_zero_iff, pow_two Q]
        exact Nat.dvd_mul_left _ _
    · rfl
  have hG (i : Fin P) (j : Fin Q) (k : Fin R) :
      e (G i j k) = ((dP.symm (u₀,i),dQ.symm (v₀,j)),ρ k) := by
    simp only [G,a,s,t,map_add,map_nsmul,RingEquiv.apply_symm_apply,hw]
    apply Prod.ext
    · apply Prod.ext
      · change (u₀.val : ZMod (P * P)) + i.val • (↑P : ZMod (P * P)) +
            j.val • 0 + k.val • 0 = ((u₀.val + P * i.val : ℕ) : ZMod (P * P))
        simp only [nsmul_eq_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul, mul_comm]
      · change (v₀.val : ZMod (Q * Q)) + i.val • (0 : ZMod (Q * Q)) +
            j.val • (↑Q : ZMod (Q * Q)) + k.val • 0 = ((v₀.val + Q * j.val : ℕ) : ZMod (Q * Q))
        simp only [nsmul_eq_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul, mul_comm]
    · change (0 : ZMod R) + i.val • 0 + j.val • 0 + k.val • _ = ρ k
      simp only [nsmul_zero, add_zero, zero_add,ρ]
  let f := ZMod.castHom hPd (ZMod P)
  let g := ZMod.castHom hQd (ZMod Q)
  let C := A.filter (fun z => f z = u₀ ∧ g z = v₀)
  have hLcoord (x : ZMod N) :
      (f x,g x) = ((dP (e x).1.1).1,(dQ (e x).1.2).1) := by
    dsimp only [dP, dQ]
    rw [cyclicDigits_fst, cyclicDigits_fst, ← ZMod.natCast_zmod_val x]
    simp only [f, g, map_natCast]
    apply Prod.ext
    · change (x.val : ZMod P) = ZMod.castHom _ (ZMod P) (x.val : ZMod (P * P))
      rw [map_natCast]
    · change (x.val : ZMod Q) = ZMod.castHom _ (ZMod Q) (x.val : ZMod (Q * Q))
      rw [map_natCast]
  let wR : ZMod R := (P^2*Q^2 : ℕ)
  have hcop : R.Coprime (P^2*Q^2) :=
    (((Nat.coprime_primes hR hP).mpr hPR.symm).pow_right 2).mul_right
      (((Nat.coprime_primes hR hQ).mpr hQR.symm).pow_right 2)
  have hnz : wR ≠ 0 := fun hh => hR.coprime_iff_not_dvd.mp hcop
    ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have hρinj : Function.Injective ρ := by
    intro i j hij
    have hm : (i.val : ZMod R) * wR = (j.val : ZMod R) * wR := by
      simpa only [ρ,nsmul_eq_mul] using hij
    have he := congrArg ZMod.val (mul_right_cancel₀ hnz hm)
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using he
  have hρsur : Function.Surjective ρ := by
    intro x
    refine ⟨⟨(x/wR).val,(x/wR).val_lt⟩,?_⟩
    change (x/wR).val • wR = x
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hnz]
  have hG' i j k : (f (G i j k),g (G i j k)) = (u₀,v₀) := by
    rw [hLcoord, hG]
    simp only [Equiv.apply_symm_apply]
  let F := fun t : Fin P × Fin Q × Fin R => G t.1 t.2.1 t.2.2
  have hFinj : Function.Injective F := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
    change G i j k = G i' j' k' at he
    have hd := congrArg e he
    rw [hG, hG] at hd
    apply Prod.ext
    · have hp := congrArg (fun z : (ZMod (P * P) × ZMod (Q * Q)) × ZMod R =>
        (dP z.1.1).2) hd
      simpa only [Equiv.apply_symm_apply] using hp
    · apply Prod.ext
      · have hq := congrArg (fun z : (ZMod (P * P) × ZMod (Q * Q)) × ZMod R =>
          (dQ z.1.2).2) hd
        simpa only [Equiv.apply_symm_apply] using hq
      · exact hρinj (congrArg Prod.snd hd)
  let T := (Finset.univ : Finset (Fin P × Fin Q × Fin R)).filter (fun t => F t ∈ A)
  have himage : T.image F = C := by
    ext z
    constructor
    · intro he
      obtain ⟨⟨i,j,k⟩, ht, rfl⟩ := Finset.mem_image.mp he
      have hc := hG' i j k
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2,
        congrArg Prod.fst hc, congrArg Prod.snd hc⟩
    · intro hz
      obtain ⟨hzA,hzf,hzg⟩ := Finset.mem_filter.mp hz
      let i := (dP (e z).1.1).2
      let j := (dQ (e z).1.2).2
      obtain ⟨k,hk⟩ := hρsur (e z).2
      have he : G i j k = z := by
        apply e.injective
        rw [hG]
        apply Prod.ext
        · apply Prod.ext
          · apply dP.injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext (hzf.symm.trans (congrArg Prod.fst (hLcoord z))) rfl
          · apply dQ.injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext (hzg.symm.trans (congrArg Prod.snd (hLcoord z))) rfl
        · exact hk
      have hmem : G i j k ∈ A := he.symm ▸ hzA
      exact Finset.mem_image.mpr ⟨(i,j,k),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, he⟩
  have hcard : (∑ i : Fin P, ∑ j : Fin Q, ((Finset.univ : Finset (Fin R)).filter
      (fun k => G i j k ∈ A)).card) = C.card := by
    rw [← himage, Finset.card_image_of_injective _ hFinj]
    simp only [T, Finset.card_filter, Fintype.sum_prod_type, F]
  let : Nonempty (Fin P) := ⟨⟨0, hP.pos⟩⟩
  let : Nonempty (Fin Q) := ⟨⟨0, hQ.pos⟩⟩
  have hd := balanced_grid_orbit_mass_dvd_of_modes hP hQ hR A B (isSpectrum_swap h)
    hmix hB2 a (fun i : Fin P => i.val • s) (fun j : Fin Q => j.val • t) hs ht
  let M := ∑ i : Fin P, ∑ j : Fin Q,
    ((Finset.univ : Finset (Fin R)).filter (fun k => G i j k ∈ A)).card
  change Fintype.card (Fin P) ∣ M ∨ Fintype.card (Fin Q) ∣ M at hd
  change P ∣ C.card ∨ Q ∣ C.card
  rw [Fintype.card_fin, Fintype.card_fin, show M = C.card from hcard] at hd
  exact hd

/-- Injectivity across the singleton gives a joint low-cell capacity
of PQ for the entire cell, not only one singleton slice. -/
theorem joint_square_low_cell_cap_of_singleton_nonzero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPd : P ∣ P^2*Q^2*R) (hQd : Q ∣ P^2*Q^2*R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hAR : ¬ cyclotomic R ℤ ∣ maskPolynomial A)
    (u : ZMod P) (v : ZMod Q) :
    (B.filter (fun b => ZMod.castHom hPd (ZMod P) b = u ∧
      ZMod.castHom hQd (ZMod Q) b = v)).card ≤ P*Q := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let n := P^2*Q^2*R
  let e := gridCRT hP hQ hR hPQ hPR hQR
  let f := ZMod.castHom (Nat.dvd_mul_right (P^2*Q^2) R) (ZMod (P^2*Q^2))
  let e₀ := (ZMod.ringEquivCongr (show P^2*Q^2 = (P*P)*(Q*Q) by ring)).trans
    (ZMod.chineseRemainder (show (P*P).Coprime (Q*Q) by
      simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ))
  have he (b : ZMod n) : e₀ (f b) = (e b).1 := by
    rw [← ZMod.natCast_zmod_val b]
    simp only [f,map_natCast]
    rfl
  let C := B.filter (fun b => ZMod.castHom hPd (ZMod P) b = u ∧
    ZMod.castHom hQd (ZMod Q) b = v)
  let g := fun b => ((cyclicDigits P P (e b).1.1).2,(cyclicDigits Q Q (e b).1.2).2)
  have hlow (b : ZMod n) :
      ((cyclicDigits P P (e b).1.1).1,(cyclicDigits Q Q (e b).1.2).1) =
        (ZMod.castHom hPd (ZMod P) b,ZMod.castHom hQd (ZMod Q) b) := by
    rw [cyclicDigits_fst,cyclicDigits_fst,← ZMod.natCast_zmod_val b]
    simp only [map_natCast]
    apply Prod.ext
    · change ZMod.castHom _ (ZMod P) (b.val : ZMod (P*P)) = (b.val : ZMod P)
      rw [map_natCast]
    · change ZMod.castHom _ (ZMod Q) (b.val : ZMod (Q*Q)) = (b.val : ZMod Q)
      rw [map_natCast]
  have hf : Set.InjOn f (↑B : Set _) :=
    cast_injOn_of_spectrum_missing_prime hR B A h hAR
  have hi : Set.InjOn g (↑C : Set _) := by
    intro a ha b hb heq
    obtain ⟨haB,hau,hav⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB,hbu,hbv⟩ := Finset.mem_filter.mp hb
    have hL := (hlow a).trans ((Prod.ext (hau.trans hbu.symm) (hav.trans hbv.symm)).trans (hlow b).symm)
    apply hf haB hbB
    apply e₀.injective
    rw [he,he]
    have hpL := congrArg Prod.fst hL
    have hqL := congrArg Prod.snd hL
    have hpH := congrArg Prod.fst heq
    have hqH := congrArg Prod.snd heq
    have hp : (e a).1.1 = (e b).1.1 := (cyclicDigits P P).injective (Prod.ext hpL hpH)
    have hq : (e a).1.2 = (e b).1.2 := (cyclicDigits Q Q).injective (Prod.ext hqL hqH)
    exact Prod.ext hp hq
  change C.card ≤ P*Q
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])

end FugledeP2Q2R

#print axioms FugledeP2Q2R.joint_square_low_cell_mass_dvd_of_singleton_nonzero
#print axioms FugledeP2Q2R.joint_square_low_cell_cap_of_singleton_nonzero
