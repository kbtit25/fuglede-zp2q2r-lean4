module
public import SingletonTwoSplitObstruction

public section
open Polynomial
namespace FugledeP2Q2R

/-- At size s²t, mixed s- and t-periodic parts force every joint
low-residue cell of the opposite member to have s-divisible size.
The two pure low modes also vanish on that opposite member. -/
theorem single_square_size_mixed_split_cell_dvd {n s t : ℕ}
    [NeZero n] [NeZero s] [NeZero t]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (hsn : s ∣ n) (htn : t ∣ n)
    (A B D E : Finset (ZMod n)) (h : IsSpectrum n A B)
    (ha : A.card = (s*t)*s)
    (hd : D.Nonempty) (he : E.Nonempty)
    (hDE : Disjoint D E) (hu : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod n, s • t = 0 → b + t ∈ D)
    (hEq : ∀ b ∈ E, ∀ u : ZMod n, t • u = 0 → b + u ∈ E) :
    (cyclotomic s ℤ ∣ maskPolynomial A) ∧ (cyclotomic t ℤ ∣ maskPolynomial A) ∧
      ∀ x : ZMod s, ∀ y : ZMod t, s ∣ (A.filter (fun a =>
        ZMod.castHom hsn (ZMod s) a = x ∧ ZMod.castHom htn (ZMod t) a = y)).card := by
  classical
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hE : E ⊆ B := hu ▸ Finset.subset_union_right
  have hcomp : B \ D = E := by rw [← hu,Finset.union_sdiff_cancel_left hDE]
  have hAn : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ Nat.mul_pos (Nat.mul_pos hs.pos ht.pos) hs.pos)
  obtain ⟨c,hc⟩ := (both_prime_parts_dvd_of_periodic_split hs ht hst hsn htn
    A B D E h hd he hDE hu hDp hEq).1
  have hc0 : 0 < c := by
    by_contra! hn
    have hz : c = 0 := Nat.eq_zero_of_le_zero hn
    exact (Finset.card_pos.mpr hd).ne' (by rw [hc,hz,mul_zero])
  have hcs : c < s := by
    have hsum : D.card + E.card = A.card := by
      rw [← Finset.card_union_of_disjoint hDE,hu,h.1]
    have hlt : D.card < A.card := by
      rw [← hsum]
      exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr he)
    rw [hc,ha] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hcop : s.Coprime c := hs.coprime_iff_not_dvd.mpr
    (fun hdvd => hcs.not_ge (Nat.le_of_dvd hc0 hdvd))
  refine ⟨opposite_pure_mode_of_nonempty_prime_part hs hsn A B D h hD hd hDp,
    opposite_pure_mode_of_nonempty_prime_part ht htn A B E h hE he hEq,?_⟩
  intro x y
  have hr := joint_prime_cell_rank_divisibility hsn htn A B D h hAn hD hDp
    (by simpa only [hcomp] using hEq) x y
  rw [ha,hc] at hr
  exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hs.pos ht.pos) (by simpa only [mul_assoc] using hr))

/-- Prime-order t shifts preserve both low residue coordinates on a
group whose order contains s and t². -/
theorem single_square_torsion_preserves_low {n s t : ℕ} [NeZero n]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (hsn : s ∣ n) (htn : t ∣ n) (httn : t^2 ∣ n)
    (w : ZMod n) (hw : t • w = 0) :
    ZMod.castHom hsn (ZMod s) w = 0 ∧ ZMod.castHom htn (ZMod t) w = 0 := by
  have hz : ((t*w.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact hw
  have hdiv : n ∣ t*w.val := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hsd : s ∣ w.val := ((hs.dvd_mul.mp (hsn.trans hdiv)).resolve_left
    (hs.coprime_iff_not_dvd.mp ((Nat.coprime_primes hs ht).mpr hst)))
  have htd : t ∣ w.val := Nat.dvd_of_mul_dvd_mul_left ht.pos
    (by simpa only [pow_two] using httn.trans hdiv)
  constructor
  · conv_lhs => rw [← ZMod.natCast_zmod_val w,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hsd
  · conv_lhs => rw [← ZMod.natCast_zmod_val w,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr htd

theorem single_square_joint_cell_dvd_of_t_line {n s t : ℕ} [NeZero n]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (hsn : s ∣ n) (htn : t ∣ n) (httn : t^2 ∣ n)
    (A : Finset (ZMod n)) (a : ZMod s) (b : ZMod t)
    (hper : ∀ x ∈ A, ZMod.castHom hsn (ZMod s) x = a →
      ZMod.castHom htn (ZMod t) x = b → ∀ w : ZMod n, t • w = 0 → x+w ∈ A) :
    t ∣ (A.filter (fun x => ZMod.castHom hsn (ZMod s) x = a ∧
      ZMod.castHom htn (ZMod t) x = b)).card := by
  classical
  apply dvd_card_of_torsion_closed_cyclic (Nat.div_mul_cancel htn).symm ht.pos
  intro x hx w hw
  obtain ⟨ha,hsx,htx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hw1,hw2⟩ := single_square_torsion_preserves_low hs ht hst hsn htn httn w hw
  exact Finset.mem_filter.mpr ⟨hper x ha hsx htx w hw,
    by rw [map_add,hsx,hw1,add_zero],by rw [map_add,htx,hw2,add_zero]⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.single_square_size_mixed_split_cell_dvd
#print axioms FugledeP2Q2R.single_square_joint_cell_dvd_of_t_line
