module

public import SingletonTwoPartSizes
public import SingletonTwoRankArithmetic

public section
namespace FugledeP2Q2R

/-- An actual decomposition into two nonempty periodic parts is
incompatible with coprime excess size and prime-divisible joint cells. -/
theorem no_nontrivial_prime_part_split_of_coprime_size {n P Q k : ℕ}
    [NeZero n] [NeZero P] [NeZero Q]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q)
    (hPn : P ∣ n) (hQn : Q ∣ n)
    (hk : k ≤ 2*P) (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (A B D E : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hs : A.card = (P*Q)*k)
    (hd : D.Nonempty) (he : E.Nonempty) (hDE : Disjoint D E) (hu : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod n, P • t = 0 → b + t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod n, Q • t = 0 → b + t ∈ E)
    (hcell : ∀ x : ZMod P, ∀ y : ZMod Q,
      let z := (A.filter (fun a => ZMod.castHom hPn (ZMod P) a = x ∧
        ZMod.castHom hQn (ZMod Q) a = y)).card
      P ∣ z ∨ Q ∣ z) : False := by
  classical
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hE : E ⊆ B := hu ▸ Finset.subset_union_right
  have hcomp : B \ D = E := by rw [← hu, Finset.union_sdiff_cancel_left hDE]
  have ha : A.Nonempty := Finset.card_pos.mp (h.1 ▸
    (Finset.card_le_card hD).trans_lt' (Finset.card_pos.mpr hd))
  obtain ⟨c,hc⟩ := (both_prime_parts_dvd_of_periodic_split hP hQ hPQ.ne hPn hQn
    A B D E h hd he hDE hu hDp hEq).1
  have hc0 : 0 < c := by
    by_contra! hn
    have hz : c = 0 := Nat.eq_zero_of_le_zero hn
    exact (Finset.card_pos.mpr hd).ne' (by rw [hc,hz,mul_zero])
  have hc_lt : c < k := by
    have hsum : D.card + E.card = A.card := by
      rw [← Finset.card_union_of_disjoint hDE,hu,h.1]
    have hlt : D.card < A.card := by
      rw [← hsum]
      exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr he)
    rw [hc,hs] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hp0 := opposite_pure_mode_of_nonempty_prime_part hP hPn A B D h hD hd hDp
  have hq0 := opposite_pure_mode_of_nonempty_prime_part hQ hQn A B E h hE he hEq
  apply no_actual_prime_grid_of_integral_traces hP hQ hPQ hPn hQn hc0 hc_lt hk hkP hkQ
    A hs hp0 hq0
  intro x y
  have hr := joint_prime_cell_rank_divisibility hPn hQn A B D h ha hD hDp
    (by simpa only [hcomp] using hEq) x y
  rw [hc] at hr
  exact ⟨hcell x y,hr⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_nontrivial_prime_part_split_of_coprime_size
