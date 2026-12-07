module

public import EvenBothSingletonZero
public import RadialGridCardinality

public section

open Polynomial

namespace FugledeP2Q2R

/-- Both genuine prime periods separate their corresponding low residue
classes. Thus every joint low-residue cell has an integral trace on the
projector onto the first frequency part. -/
theorem joint_prime_cell_rank_divisibility {n p q : ℕ}
    [NeZero n] [NeZero p] [NeZero q]
    (hp : p ∣ n) (hq : q ∣ n)
    (A B D : Finset (ZMod n)) (h : IsSpectrum n A B) (ha : A.Nonempty)
    (hD : D ⊆ B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod n, p • t = 0 → b + t ∈ D)
    (hEq : ∀ b ∈ B \ D, ∀ t : ZMod n, q • t = 0 → b + t ∈ B \ D)
    (x : ZMod p) (y : ZMod q) :
    A.card ∣ D.card * (A.filter (fun a =>
      ZMod.castHom hp (ZMod p) a = x ∧ ZMod.castHom hq (ZMod q) a = y)).card := by
  classical
  let f := ZMod.castHom hp (ZMod p)
  let g := ZMod.castHom hq (ZMod q)
  let C := A.filter (fun a => f a = x ∧ g a = y)
  have hep : n = (n / p) * p := (Nat.div_mul_cancel hp).symm
  have heq : n = (n / q) * q := (Nat.div_mul_cancel hq).symm
  have htp : p • ((n / p : ℕ) : ZMod n) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm p, Nat.div_mul_cancel hp, ZMod.natCast_self]
  have htq : q • ((n / q : ℕ) : ZMod n) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm q, Nat.div_mul_cancel hq, ZMod.natCast_self]
  change A.card ∣ D.card * C.card
  apply spectral_part_card_mul_slice_card_dvd A B C D h ha (Finset.filter_subset _ _) hD
  intro u hu v hv hv'
  obtain ⟨_,hux,huy⟩ := Finset.mem_filter.mp hu
  by_cases hvx : f v = x
  · have hvy : g v ≠ y := fun he => hv' (Finset.mem_filter.mpr ⟨hv,hvx,he⟩)
    have hne : g (v - u) ≠ 0 := by rw [map_sub,huy]; exact sub_ne_zero.mpr hvy
    exact ⟨_,nontrivial_cofactor_phase heq hq _ hne,Or.inr (fun b hb => hEq b hb _ htq)⟩
  · have hne : f (v - u) ≠ 0 := by rw [map_sub,hux]; exact sub_ne_zero.mpr hvx
    exact ⟨_,nontrivial_cofactor_phase hep hp _ hne,Or.inl (fun b hb => hDp b hb _ htp)⟩

/-- A nonempty actual periodic part gives a true pure prime zero on the
opposite member; no inequality or decomposition is fed in as a zero. -/
theorem opposite_pure_mode_of_nonempty_prime_part {n p : ℕ} [NeZero n]
    (hp : Nat.Prime p) (hpn : p ∣ n)
    (A B D : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hD : D ⊆ B) (hn : D.Nonempty)
    (hper : ∀ b ∈ D, ∀ t : ZMod n, p • t = 0 → b + t ∈ D) :
    cyclotomic p ℤ ∣ maskPolynomial A := by
  let t : ZMod n := ((n / p : ℕ) : ZMod n)
  have htt : p • t = 0 := by
    dsimp [t]
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm p, Nat.div_mul_cancel hpn, ZMod.natCast_self]
  have hdp : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hpn) hp.pos
  have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne n)) hp.one_lt
  have hnz : t ≠ 0 := by
    intro he
    have hval := congrArg ZMod.val he
    rw [ZMod.val_zero] at hval
    exact hdp.ne' ((ZMod.val_natCast_of_lt hlt).symm.trans hval)
  have hord : addOrderOf t = p := by
    rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr htt) with ho | ho
    · exact (hnz (AddMonoid.addOrderOf_eq_one_iff.mp ho)).elim
    · exact ho
  obtain ⟨b,hb⟩ := hn
  have hne : b + t ≠ b := fun e => hnz (add_left_cancel (e.trans (add_zero b).symm))
  simpa only [add_sub_cancel_left,hord] using
    isSpectrum_difference_forces_cyclotomic A B h (b+t) (hD (hper b hb t htt)) b (hD hb) hne

end FugledeP2Q2R

#print axioms FugledeP2Q2R.joint_prime_cell_rank_divisibility
#print axioms FugledeP2Q2R.opposite_pure_mode_of_nonempty_prime_part
