module

public import SingletonTwoSplitCellCap
public import SingletonTwoPartSizes
public import SingletonTwoSingleSquareRouter

public section

open Polynomial
open scoped BigOperators

namespace FugledeP2Q2R

/-- At cardinality 2pq a genuinely mixed actual periodic split has
exactly half the mass in each of its two parts. Its integral rank
therefore forces every joint low residue cell of the opposite member
to have even cardinality. -/
theorem even_balanced_joint_cell_even_of_mixed_split {n p q : ℕ}
    [NeZero n] [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hs : A.card = (p*q)*2)
    (hm : MixedPrimeParts p q B) (x : ZMod p) (y : ZMod q) :
    2 ∣ (A.filter (fun a => ZMod.castHom hpn (ZMod p) a = x ∧
      ZMod.castHom hqn (ZMod q) a = y)).card := by
  classical
  obtain ⟨D,E,hd,he,hDE,hu,hDp,hEq⟩ := hm
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hcomp : B \ D = E := by rw [← hu, Finset.union_sdiff_cancel_left hDE]
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := both_prime_parts_dvd_of_periodic_split hp hq hpq hpn hqn
    A B D E h hd he hDE hu hDp hEq
  have hjpos : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ Finset.card_pos.mpr hd)
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Finset.card_pos.mpr he)
  have hsum : D.card + E.card = A.card := by rw [← Finset.card_union_of_disjoint hDE, hu, h.1]
  rw [hj,hk,hs,← Nat.mul_add] at hsum
  have hatwo := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) hsum
  have hj1 : j = 1 := by omega
  have ha : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) (by decide))
  have hr := joint_prime_cell_rank_divisibility hpn hqn A B D h ha hD hDp
    (by simpa only [hcomp] using hEq) x y
  rw [hs,hj,hj1,mul_one] at hr
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hq.pos) hr

/-- When both order-two modes are nonzero, two mixed prime-periodic
splits at size 2PQ are incompatible. One part would be an odd total
obtained by summing whole even cells. -/
theorem singleton_two_even_balanced_not_both_mixed {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*2)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hmA : MixedPrimeParts P Q A) (hmB : MixedPrimeParts P Q B) : False := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let n := P^2*Q^2*2
  have hpn : P ∣ n := ⟨P*Q^2*2,by dsimp [n]; ring⟩
  have hqn : Q ∣ n := ⟨P^2*Q*2,by dsimp [n]; ring⟩
  let g (a : ZMod n) := (ZMod.castHom hpn (ZMod P) a, ZMod.castHom hqn (ZMod Q) a)
  have hBcard : B.card = (P*Q)*2 := h.1.trans hs
  have hCeven := even_balanced_joint_cell_even_of_mixed_split hP hQ hPQ hpn hqn
    B A (isSpectrum_swap h) hBcard hmA
  obtain ⟨D,E,hd,he,hDE,hu,hDp,hEq⟩ := hmB
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hE : E ⊆ B := hu ▸ Finset.subset_union_right
  have hDeven : 2 ∣ D.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (by simp)]
    apply Finset.dvd_sum
    intro v _
    by_cases hv : (D.filter fun x => g x = v).Nonempty
    · obtain ⟨d,hdv⟩ := hv
      obtain ⟨hd,hg⟩ := Finset.mem_filter.mp hdv
      have hf : (D.filter fun x => g x = v) = B.filter fun x => g x = v := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · exact fun hz => ⟨hD hz.1,hz.2⟩
        · intro hz
          have hu' : z ∈ D ∪ E := hu ▸ hz.1
          refine ⟨(Finset.mem_union.mp hu').resolve_right ?_,hz.2⟩
          intro hzE
          have heq := hz.2.trans hg.symm
          exact singleton_two_native_cell_homogeneous_of_split hP hQ hPQ hP2 hQ2 hpn hqn
            A B D E h hA2 hD hE hDE hDp hEq hd hzE (congrArg Prod.fst heq)
            (congrArg Prod.snd heq)
      rw [hf]
      have hg' : (B.filter fun x => g x = v) = B.filter (fun a =>
          ZMod.castHom hpn (ZMod P) a = v.1 ∧ ZMod.castHom hqn (ZMod Q) a = v.2) := by
        ext x
        rw [Finset.mem_filter,Finset.mem_filter]
        exact and_congr_right fun _ => Prod.ext_iff
      rw [hg']
      exact hCeven v.1 v.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hv,Finset.card_empty]
      exact dvd_zero _
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := both_prime_parts_dvd_of_periodic_split hP hQ hPQ hpn hqn
    A B D E h hd he hDE hu hDp hEq
  have hjpos : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ Finset.card_pos.mpr hd)
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Finset.card_pos.mpr he)
  have hsum : D.card + E.card = A.card := by rw [← Finset.card_union_of_disjoint hDE, hu, h.1]
  rw [hj,hk,hs,← Nat.mul_add] at hsum
  have hatwo := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP.pos hQ.pos) hsum
  have hj1 : j = 1 := by omega
  rw [hj,hj1,mul_one] at hDeven
  rcases Nat.prime_two.dvd_mul.mp hDeven with hh | hh
  · exact hP2 (((Nat.dvd_prime hP).mp hh).resolve_left (by decide)).symm
  · exact hQ2 (((Nat.dvd_prime hQ).mp hh).resolve_left (by decide)).symm

/-- In the quotient of the balanced even size by a true prime period,
delete the other copy of that prime by odd-singleton spectral descent.
The residual spectrum has prime coindex and a common complement. -/
theorem common_complement_even_prime_size_with_odd_singleton {p q : ℕ}
    [NeZero (p*(q^2*2))]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (B : Finset (ZMod (p*(q^2*2)))) (hb : B.card = q*2) :
    ∃ T : Finset (ZMod (p*(q^2*2))), ∀ A : Finset (ZMod (p*(q^2*2))),
      IsSpectrum _ A B → ∀ x : ZMod (p*(q^2*2)),
        ∃! z : ZMod (p*(q^2*2)) × ZMod (p*(q^2*2)),
          z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let n := p*(q^2*2)
  let m := q^2*2
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hq.ne_zero) (by decide)⟩
  let f := ZMod.castHom (Nat.dvd_mul_left m p) (ZMod m)
  have hp2 : p ≠ 2 := by omega
  have hc0 := (Nat.coprime_primes hp hq).mpr hpq
  have hc2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hc : p.Coprime m := (hc0.pow_right 2).mul_right hc2
  have project (A) (h : IsSpectrum _ A B) :
      Set.InjOn f (↑A : Set _) ∧ Set.InjOn f (↑B : Set _) ∧
      IsSpectrum _ (A.image f) (B.image f) := by
    have ha := h.1.symm.trans hb
    have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ Nat.mul_pos hq.pos (by decide))
    have hn : ¬p ∣ A.card := fun hd =>
      hp.coprime_iff_not_dvd.mp (hc0.mul_right hc2) (ha ▸ hd)
    exact odd_singleton_spectral_projection hp hp3 hc A B hA h hn
  by_cases hi : Set.InjOn f (↑B : Set _)
  · have hBc : (B.image f).card * q = m := by
      rw [Finset.card_image_of_injOn hi,hb]
      dsimp [m]
      ring
    have hcube : ¬q^3 ∣ m := by
      intro he
      change q^3 ∣ q^2*2 at he
      rw [pow_succ] at he
      have hh : q ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos 2) he
      exact hq2 (((Nat.dvd_prime Nat.prime_two).mp hh).resolve_left hq.ne_one)
    obtain ⟨T,hT⟩ := common_complement_prime_coindex hq (B.image f) hBc hcube
    refine ⟨Finset.univ.filter (fun a => f a ∈ T),?_⟩
    intro A h
    obtain ⟨hAi,_,hproj⟩ := project A h
    exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A T hAi (hT _ hproj)
  · refine ⟨∅,?_⟩
    intro A h
    exact (hi (project A h).2.1).elim

theorem tiles_both_even_balanced_of_period {n p q : ℕ}
    [NeZero n] (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hq2 : q ≠ 2) (hpq : p ≠ q) (hn : n = (p*(q^2*2))*p)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hcard : A.card = (q*2)*p)
    (hperiod : ∀ a ∈ A, ∀ u : ZMod n, p • u = 0 → a+u ∈ A) :
    Tiles _ A ∧ Tiles _ B := by
  subst n
  let m := p*(q^2*2)
  let : NeZero m := ⟨mul_ne_zero hp.ne_zero
    (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (by decide))⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)
  let C := A.image f
  have hA : A.Nonempty := Finset.card_pos.mp (hcard.symm ▸
    Nat.mul_pos (Nat.mul_pos hq.pos (by decide)) hp.pos)
  have hC := hA.image f
  have hAeq : A = fiberPreimage (k := p) C := eq_fiberPreimage_of_torsion_closure A hperiod
  rw [hAeq] at hcard h ⊢
  rw [card_fiberPreimage] at hcard
  have hc : C.card = q*2 := Nat.eq_of_mul_eq_mul_right hp.pos hcard
  let j : Fin p := ⟨0,hp.pos⟩
  have hj := isSpectrum_actual_periodic_slice C B hC h j
  have hd : (actualSlice B j).card = q*2 := hj.1.symm.trans hc
  have hh := common_complement_even_prime_size_with_odd_singleton hp hq hp3 hq2 hpq C hc
  obtain ⟨T,hT⟩ := common_complement_even_prime_size_with_odd_singleton hp hq hp3 hq2 hpq
    (actualSlice B j) hd
  exact tiles_periodic_spectral_pair C B hC h ⟨T,hT C (isSpectrum_swap hj)⟩ hh

/-- The balanced even R=2 branch with two primitive zeros and both
order-two modes nonzero. The periodic quotient complements are
constructed, rather than assumed as lower-group inputs. -/
theorem tiles_both_singleton_two_even_balanced_both_tops_and_missing_two {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : 2 < P) (hQ2 : 2 < Q)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*2)
    (hAtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hB2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial B) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  let n := P^2*Q^2*2
  have hBcard : B.card = P*Q*2 := h.1.trans hs
  have one (C D : Finset (ZMod n)) (hCD : IsSpectrum _ C D)
      (hc : C.card = P*Q*2)
      (hTop : cyclotomic n ℤ ∣ maskPolynomial C)
      (hD2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial D) :
      (Tiles _ C ∧ Tiles _ D) ∨ MixedPrimeParts P Q C := by
    obtain ⟨F,G,hFG,hu,hF,hG⟩ :=
      singleton_two_top_zero_periodic_split hP hQ hP2 hQ2 D C (isSpectrum_swap hCD) hTop hD2
    by_cases hf : F.Nonempty
    · by_cases hg : G.Nonempty
      · exact Or.inr ⟨F,G,hf,hg,hFG,hu,hF,hG⟩
      · have he : F = C := by rwa [Finset.not_nonempty_iff_eq_empty.mp hg,Finset.union_empty] at hu
        exact Or.inl (tiles_both_even_balanced_of_period hP hQ hP2 hQ2.ne' hPQ
          (by dsimp [n]; ring) C D hCD (hc.trans (by ring)) (he ▸ hF))
    · have he : G = C := by rwa [Finset.not_nonempty_iff_eq_empty.mp hf,Finset.empty_union] at hu
      exact Or.inl (tiles_both_even_balanced_of_period hQ hP hQ2 hP2.ne' hPQ.symm
        (by dsimp [n]; ring) C D hCD (hc.trans (by ring)) (he ▸ hG))
  rcases one A B h hs hAtop hB2 with hTA | hmA
  · exact hTA
  rcases one B A (isSpectrum_swap h) hBcard hBtop hA2 with hTB | hmB
  · exact hTB.symm
  · exact (singleton_two_even_balanced_not_both_mixed hP hQ hPQ hP2.ne' hQ2.ne'
      A B h hs hA2 hmA hmB).elim

end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_balanced_joint_cell_even_of_mixed_split
#print axioms FugledeP2Q2R.singleton_two_even_balanced_not_both_mixed
#print axioms FugledeP2Q2R.common_complement_even_prime_size_with_odd_singleton
#print axioms FugledeP2Q2R.tiles_both_singleton_two_even_balanced_both_tops_and_missing_two
