module

public import BalancedGridMass
public import CyclicDigits

/-! At singleton two, the actual joint low-PQ cast fiber has prime-divisible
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
theorem singleton_two_joint_cell_mass_dvd {P Q : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * 2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q) (hPR : P ≠ 2) (hQR : Q ≠ 2)
    (hPd : P ∣ P ^ 2 * Q ^ 2 * 2) (hQd : Q ∣ P ^ 2 * Q ^ 2 * 2)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * 2))) (h : IsSpectrum _ A B)
    (hmix : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (hB2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial B)
    (u₀ : ZMod P) (v₀ : ZMod Q) :
    let C := A.filter (fun x => ZMod.castHom hPd (ZMod P) x = u₀ ∧
      ZMod.castHom hQd (ZMod Q) x = v₀)
    P ∣ C.card ∨ Q ∣ C.card := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let R := 2
  let hR : Nat.Prime R := Nat.prime_two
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
  have htwoP : ¬ 2 ∣ P := fun he =>
    hPR (((Nat.dvd_prime hP).mp he).resolve_left (by decide)).symm
  have htwoQ : ¬ 2 ∣ Q := fun he =>
    hQR (((Nat.dvd_prime hQ).mp he).resolve_left (by decide)).symm
  have hρone : ((P ^ 2 * Q ^ 2 : ℕ) : ZMod R) = 1 := by
    have hn : ((P ^ 2 * Q ^ 2 : ℕ) : ZMod 2) ≠ 0 := by
      intro he
      have hd := (ZMod.natCast_eq_zero_iff (P ^ 2 * Q ^ 2) 2).mp he
      simp only [pow_two, Nat.prime_two.dvd_mul, htwoP, htwoQ, or_self] at hd
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hn
  have hρinj : Function.Injective ρ := by
    dsimp only [ρ]
    rw [hρone]
    exact (show Function.Injective (fun k : Fin 2 => k.val • (1 : ZMod 2)) by decide)
  have hρsur : Function.Surjective ρ := by
    dsimp only [ρ]
    rw [hρone]
    exact (show Function.Surjective (fun k : Fin 2 => k.val • (1 : ZMod 2)) by decide)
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

end FugledeP2Q2R

#print axioms FugledeP2Q2R.singleton_two_joint_cell_mass_dvd
