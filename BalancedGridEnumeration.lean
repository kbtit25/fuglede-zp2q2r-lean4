module

public import CyclicDigits
public import TopOrderReduction

/-! Enumerate an actual low `(P,Q)` cell as a product of its high
`P,Q` torsion directions and its singleton `R` direction. -/

public section

open scoped BigOperators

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

private def gridLowCRT {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P * Q * R) ≃+* ((ZMod P × ZMod Q) × ZMod R) :=
  let hpq := (Nat.coprime_primes hP hQ).mpr hPQ
  let hpr := (Nat.coprime_primes hP hR).mpr hPR
  let hqr := (Nat.coprime_primes hQ hR).mpr hQR
  (ZMod.chineseRemainder (hpr.mul_left hqr)).trans
    ((ZMod.chineseRemainder hpq).prodCongr (RingEquiv.refl _))

private theorem quotient_eq_gridLowCRT {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] [NeZero P] [NeZero Q]
    [NeZero (P * P)] [NeZero (Q * Q)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hd : P * Q * R ∣ P ^ 2 * Q ^ 2 * R)
    (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
    let y := gridCRT hP hQ hR hPQ hPR hQR x
    gridLowCRT hP hQ hR hPQ hPR hQR (ZMod.castHom hd _ x) =
      (((cyclicDigits P P y.1.1).1,(cyclicDigits Q Q y.1.2).1),y.2) := by
  dsimp only
  rw [cyclicDigits_fst, cyclicDigits_fst, ← ZMod.natCast_zmod_val x]
  simp only [map_natCast]
  apply Prod.ext
  · apply Prod.ext
    · change (x.val : ZMod P) = ZMod.castHom _ (ZMod P) (x.val : ZMod (P * P))
      rw [map_natCast]
    · change (x.val : ZMod Q) = ZMod.castHom _ (ZMod Q) (x.val : ZMod (Q * Q))
      rw [map_natCast]
  · rfl

private theorem primeCast_order_in_square {p : ℕ} (hp : Nat.Prime p) :
    addOrderOf (p : ZMod (p * p)) = p := by
  rw [ZMod.addOrderOf_coe _ (mul_ne_zero hp.ne_zero hp.ne_zero),
    Nat.gcd_eq_right (Nat.dvd_mul_right p p), Nat.mul_div_cancel _ hp.pos]

private theorem sum_cell_eq_of_unique
    {P Q R : ℕ} [NeZero R]
    {D : Type*} [DecidableEq D] (A : Finset D)
    (L : D → (ZMod P × ZMod Q) × ZMod R)
    (G : Fin P → Fin Q → Fin R → D) (ρ : Fin R → ZMod R)
    (u : ZMod P) (v : ZMod Q)
    (huniq : ∀ z, ∃! a, a ∈ A ∧ L a = ((u,v),z))
    (hL : ∀ i j k, L (G i j k) = ((u,v),ρ k))
    (hparam : ∀ (k : Fin R) (a : D), L a = ((u,v),ρ k) →
      ∃! ij : Fin P × Fin Q, G ij.1 ij.2 k = a) :
    (∑ i : Fin P, ∑ j : Fin Q, ∑ k : Fin R, (if G i j k ∈ A then 1 else 0 : ℕ)) = R := by
  classical
  have hsum (k : Fin R) : (∑ i : Fin P, ∑ j : Fin Q,
      (if G i j k ∈ A then 1 else 0 : ℕ)) = 1 := by
    obtain ⟨a,ha,ha'⟩ := huniq (ρ k)
    obtain ⟨ij,hij,hij'⟩ := hparam k a ha.2
    rw [← Fintype.sum_prod_type (fun z : Fin P × Fin Q => (if G z.1 z.2 k ∈ A then 1 else 0 : ℕ))]
    have hm : G ij.1 ij.2 k ∈ A := hij.symm ▸ ha.1
    have hs : (∑ x : Fin P × Fin Q, (if G x.1 x.2 k ∈ A then 1 else 0 : ℕ)) =
        (if G ij.1 ij.2 k ∈ A then 1 else 0 : ℕ) := by
      apply Finset.sum_eq_single ij
      · intro x _ hx
        have hnm : G x.1 x.2 k ∉ A := by
          intro he
          exact hx (hij' x (ha' _ ⟨he,hL x.1 x.2 k⟩))
        simp only [ite_eq_right hnm]
      · intro hx
        exact (hx (Finset.mem_univ ij)).elim
    rw [hs, ite_eq_left hm]
  calc
    _ = ∑ i : Fin P, ∑ k : Fin R, ∑ j : Fin Q,
        (if G i j k ∈ A then 1 else 0 : ℕ) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k : Fin R, ∑ i : Fin P, ∑ j : Fin Q,
      (if G i j k ∈ A then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ _ : Fin R, 1 := Finset.sum_congr rfl (fun k _ => hsum k)
    _ = R := by simp


/-- An actual low quotient section has exactly `R` points on each
enumerated two-high-digit cell. The singleton shifts use exactly the
canonical generator `(P²Q² : ZMod N)`. -/
theorem exists_balanced_canonical_grid_mass {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hd : P * Q * R ∣ P ^ 2 * Q ^ 2 * R)
    (huniq : ∀ x : ZMod (P * Q * R), ∃! a, a ∈ A ∧ ZMod.castHom hd _ a = x)
    (u₀ : ZMod P) (v₀ : ZMod Q) :
    ∃ (a : ZMod (P ^ 2 * Q ^ 2 * R))
      (u : Fin P → ZMod (P ^ 2 * Q ^ 2 * R))
      (v : Fin Q → ZMod (P ^ 2 * Q ^ 2 * R)),
      (∀ i, P • u i = 0) ∧ (∀ j, Q • v j = 0) ∧
      (∑ i : Fin P, ∑ j : Fin Q, (Finset.univ.filter
        (fun k : Fin R => a + u i + v j + k.val • ((P ^ 2 * Q ^ 2 : ℕ) :
          ZMod (P ^ 2 * Q ^ 2 * R)) ∈ A)).card) = R := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let N := P ^ 2 * Q ^ 2 * R
  let e := gridCRT hP hQ hR hPQ hPR hQR
  let e₀ := gridLowCRT hP hQ hR hPQ hPR hQR
  let L := fun x : ZMod N => e₀ (ZMod.castHom hd _ x)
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
  have hLcoord (x : ZMod N) :
      L x = (((dP (e x).1.1).1,(dQ (e x).1.2).1),(e x).2) :=
    quotient_eq_gridLowCRT hP hQ hR hPQ hPR hQR hd x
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
  have hG' i j k : L (G i j k) = ((u₀,v₀),ρ k) := by
    rw [hLcoord, hG]
    simp only [Equiv.apply_symm_apply]
  have huniq' (z : ZMod R) : ∃! x, x ∈ A ∧ L x = ((u₀,v₀),z) := by
    obtain ⟨x,hx,hx'⟩ := huniq (e₀.symm ((u₀,v₀),z))
    refine ⟨x, ⟨hx.1,?_⟩, ?_⟩
    · change e₀ (ZMod.castHom hd _ x) = _
      rw [hx.2,RingEquiv.apply_symm_apply]
    · intro y hy
      apply hx' y
      refine ⟨hy.1, e₀.injective ?_⟩
      change L y = _
      rw [hy.2,RingEquiv.apply_symm_apply]
  have hparam (k : Fin R) (x : ZMod N) (hx : L x = ((u₀,v₀),ρ k)) :
      ∃! ij : Fin P × Fin Q, G ij.1 ij.2 k = x := by
    rw [hLcoord] at hx
    let i := (dP (e x).1.1).2
    let j := (dQ (e x).1.2).2
    have hu : (dP (e x).1.1).1 = u₀ := congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.1.1) hx
    have hv : (dQ (e x).1.2).1 = v₀ := congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.1.2) hx
    have hr : (e x).2 = ρ k := congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.2) hx
    refine ⟨(i,j), ?_, ?_⟩
    · apply e.injective
      rw [hG]
      apply Prod.ext
      · apply Prod.ext
        · apply dP.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hu.symm rfl
        · apply dQ.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hv.symm rfl
      · exact hr.symm
    · intro ij h
      apply Prod.ext
      · have hp' := congrArg (fun b : ZMod N => (dP (e b).1.1).2) h
        rw [hG] at hp'
        simpa only [Equiv.apply_symm_apply] using hp'
      · have hq' := congrArg (fun b : ZMod N => (dQ (e b).1.2).2) h
        rw [hG] at hq'
        simpa only [Equiv.apply_symm_apply] using hq'
  have hm := sum_cell_eq_of_unique A L G ρ u₀ v₀ huniq' hG' hparam
  refine ⟨a,(fun i => i.val • s),(fun j => j.val • t),hs,ht,?_⟩
  simp only [Finset.card_filter]
  exact hm

end FugledeP2Q2R
