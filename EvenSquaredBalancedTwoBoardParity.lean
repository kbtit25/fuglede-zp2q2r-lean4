module
public import EvenSquaredBalancedBothTopDispatch
import all EvenSquaredOddBalancedClosure
import all EvenSquaredOddBalancedRouter

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- With a genuine board, a uniform low-Q marginal, and the listed opposite
mode obstructions, mass 2R per low-Q row forces a single parity globally. -/
theorem even_square_even_divisor_board_branch_parity {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : B.card = 2*Q*R)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hBQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hmQR : ¬ cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hmQ2 : ¬ cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬ cyclotomic (2^2*Q^2) ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R))
    (hY : ∃ y ∈ Y, qLow Q y = v) (hYc : ∃ y ∉ Y, qLow Q y = v)
    (hZ : Z.Nonempty) (hZc : ∃ z, z ∉ Z)
    (hboard : ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      ((evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))) :
    ∀ b ∈ B, evenParity (evenSquareCRTEq hQ hR hQ2 hR2 hQR b).1.1 = evenParity a := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (1 < Q) := ⟨hQ.one_lt⟩
  let n := 2^2*Q^2*R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  obtain ⟨v',hv'⟩ := exists_ne v
  let D := B.filter (fun b => qLow Q (e b).1.2 = v')
  have hdQ : Q ∣ n := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_left _ (2^2)).trans (Nat.dvd_mul_right _ R))
  have hcard : D.card = 2*R := by
    have hcard := card_eq_prime_mul_residueCount hQ B hdQ hBQ v'
    change B.card = Q*(B.filter (fun b => ZMod.castHom hdQ (ZMod Q) b = v')).card at hcard
    simp_rw [← oddEven_lowQ_crt_cast hQ hR hQ2 hR2 hQR hdQ] at hcard
    rw [hs,show 2*Q*R = Q*(2*R) by ring] at hcard
    exact (Nat.eq_of_mul_eq_mul_left hQ.pos hcard).symm
  obtain ⟨hparOut,hnoR⟩ := even_square_points_outside_board_have_parity_and_no_R_line
    hQ hR hQ2 hR2 hQR A B h hmQ2 hmMix a v Y Z hY hYc hZ hZc hboard
  have hrowParity b (hb : b ∈ B) (hv : qLow Q (e b).1.2 = v') :
      evenParity (e b).1.1 = evenParity a := by
    have he : e.symm (((e b).1.1,(e b).1.2),(e b).2) ∈ B := by
      change e.symm (e b) ∈ B
      rwa [e.symm_apply_apply]
    exact hparOut _ _ _ (hv.trans_ne hv') he
  have htwo (x : ZMod 4) (hx : evenParity x = evenParity a) :
      x = a ∨ x = a+2 :=
    (show ∀ c d : ZMod 4, evenParity d = evenParity c → d = c ∨ d = c+2 by decide) a x hx
  have hmass : Q+R-2 = 2*R := by
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (hcard.symm ▸ Nat.mul_pos (by decide) hR.pos)
    obtain ⟨hbB,hbQ⟩ := Finset.mem_filter.mp hb
    change qLow Q (e b).1.2 = v' at hbQ
    generalize hbC : e b = xyz
    rcases xyz with ⟨⟨x,y⟩,z⟩
    have hby : qLow Q y = v' := by simpa only [hbC] using hbQ
    have hbx : evenParity x = evenParity a := by
      simpa only [hbC] using hrowParity b hbB hbQ
    have hb' : e.symm ((x,y),z) ∈ B := by rwa [← hbC,e.symm_apply_apply]
    rcases even_square_top_zero_cell_dispatch hQ hR hQ2 hR2 hQR A B h hTopB hA2 a v' with
      hQline | hRline | ⟨Y',Z',hY',hYc',hboard'⟩
    · have hn : n = (2^2*Q*R)*Q := by dsimp [n]; ring
      have hqd : Q ∣ D.card := by
        apply dvd_card_of_torsion_closed_cyclic hn hQ.pos D
        intro d hd t ht
        obtain ⟨hdB,hdQ'⟩ := Finset.mem_filter.mp hd
        change qLow Q (e d).1.2 = v' at hdQ'
        have hdP := hrowParity d hdB hdQ'
        obtain ⟨q,hq,hql⟩ := oddEven_Q_torsion_CRT e hQ hR hQ2 hQR t ht
        generalize hdC : e d = uvw
        rcases uvw with ⟨⟨u,w⟩,r⟩
        have hw' : qLow Q w = v' := by simpa only [hdC] using hdQ'
        have hu' : evenParity u = evenParity a := by simpa only [hdC] using hdP
        have hwq : qLow Q (w+q) = v' := by rw [map_add,hw',hql,add_zero]
        have hdt : e (d+t) = ((u,w+q),r) := by
          rw [map_add,hdC,hq]
          change ((u+0,w+q),r+0) = ((u,w+q),r)
          simp
        have hdB' : e.symm ((u,w),r) ∈ B := by rwa [← hdC,e.symm_apply_apply]
        apply Finset.mem_filter.mpr
        refine ⟨?_,by change qLow Q (e (d+t)).1.2 = v'; rw [hdt]; exact hwq⟩
        rw [show d+t = e.symm ((u,w+q),r) from e.injective (hdt.trans (e.apply_symm_apply _).symm)]
        rcases htwo u hu' with rfl | rfl
        · exact (hQline w (w+q) r hw' hwq).1.mp hdB'
        · exact (hQline w (w+q) r hw' hwq).2.mp hdB'
      rw [hcard] at hqd
      exfalso
      rcases hQ.dvd_mul.mp hqd with hq2 | hqr
      · exact hQ2 (((Nat.dvd_prime Nat.prime_two).mp hq2).resolve_left hQ.ne_one)
      · exact hQR (((Nat.dvd_prime hR).mp hqr).resolve_left hQ.ne_one)
    · exfalso
      apply hnoR x y (hby.trans_ne hv')
      intro z'
      rcases htwo x hbx with rfl | rfl
      · exact (hRline y z z' hby).1.mp hb'
      · exact (hRline y z z' hby).2.mp hb'
    · have hZ' : Z'.Nonempty := by
        by_contra hn
        have hzero := Finset.not_nonempty_iff_eq_empty.mp hn
        have hh := (hboard' x y z hbx hby).mp hb'
        rcases hh with ⟨_,_,hbad⟩ | ⟨hx',hy',_⟩
        · simp [hzero] at hbad
        · apply hnoR x y (hby.trans_ne hv')
          intro z'
          exact (hboard' x y z' hbx hby).mpr (Or.inr ⟨hx',hy',by simp [hzero]⟩)
      have hZc' : ∃ z, z ∉ Z' := by
        by_contra! hfull
        have hh := (hboard' x y z hbx hby).mp hb'
        rcases hh with ⟨hx',hy',_⟩ | ⟨_,_,hbad⟩
        · apply hnoR x y (hby.trans_ne hv')
          intro z'
          exact (hboard' x y z' hbx hby).mpr (Or.inl ⟨hx',hy',hfull _⟩)
        · exact hbad (hfull _)
      have hm := (even_square_board_minimal_of_missing_QR hQ hR hQ2 hR2 hQR A B h
        hmQR a v' Y' Z' hY' hYc' hZ' hZc' hboard').2
      have hh : D.card = _ := oddEven_exact_board_row_card e B a v' Y' Z' hrowParity hboard'
      rw [hm,hcard] at hh
      exact hh.symm
  intro b hb
  by_cases hq : qLow Q (e b).1.2 = v
  · let L := B.filter fun c => evenParity (e c).1.1 = evenParity a
    let F := B.filter fun c => qLow Q (e c).1.2 = v
    let G := L.filter fun c => qLow Q (e c).1.2 = v
    have hg : G ⊆ F := by
      intro c hc
      obtain ⟨hL,hv⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1,hv⟩
    have hlcast (c) : c ∈ L → qLow Q (e c).1.2 = v → evenParity (e c).1.1 = evenParity a :=
      fun hc _ => (Finset.mem_filter.mp hc).2
    have hLb : ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
        (e.symm ((x,y),z) ∈ L ↔
          (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z)) := by
      intro x y z hx hy
      rw [show e.symm ((x,y),z) ∈ L ↔ e.symm ((x,y),z) ∈ B from by
        simp [L, e.apply_symm_apply, hx]]
      exact hboard x y z hx hy
    have hG := oddEven_exact_board_row_card e L a v Y Z hlcast hLb
    change G.card = _ at hG
    have hG' := (even_square_board_minimal_of_missing_QR hQ hR hQ2 hR2 hQR
      A B h hmQR a v Y Z hY hYc hZ hZc hboard).2
    rw [hG',hmass] at hG
    have hF : F.card = 2*R := by
      have hc := card_eq_prime_mul_residueCount hQ B hdQ hBQ v
      change B.card = Q*(B.filter (fun b => ZMod.castHom hdQ (ZMod Q) b = v)).card at hc
      simp_rw [← oddEven_lowQ_crt_cast hQ hR hQ2 hR2 hQR hdQ] at hc
      rw [hs,show 2*Q*R = Q*(2*R) by ring] at hc
      exact (Nat.eq_of_mul_eq_mul_left hQ.pos hc).symm
    have hGF : G = F := Finset.eq_of_subset_of_card_le hg (hF.symm ▸ hG.ge)
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hGF.symm ▸ Finset.mem_filter.mpr ⟨hb,hq⟩ : b ∈ G)).1).2
  · have he : e.symm (((e b).1.1,(e b).1.2),(e b).2) ∈ B := by
      change e.symm (e b) ∈ B
      rwa [e.symm_apply_apply]
    exact hparOut _ _ _ hq he


theorem tiles_both_even_squared_two_genuine_boards_of_nonzero_QR
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hAm : ¬cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hBA : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2.ne' hR2.ne' hQR) A)
    (hBB : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2.ne' hR2.ne' hQR) B)
    (lower : EvenSquaredForwardInputs Q R) : Tiles _ A ∧ Tiles _ B := by
  classical
  let e := evenSquareCRTEq hQ hR hQ2.ne' hR2.ne' hQR
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hQ.pos) hR.pos)
  have hBQ := (even_squared_board_forces_opposite_odd_pure_zeros hQ hR hQ2.ne' hR2.ne' hQR
    B A (isSpectrum_swap h) hBA).1
  have hAQ := (even_squared_board_forces_opposite_odd_pure_zeros hQ hR hQ2.ne' hR2.ne' hQR
    A B h hBB).1
  have hmQ2 : ¬ cyclotomic (Q^2) ℤ ∣ maskPolynomial A := by
    intro hsq
    have hh := card_dvd_of_prime_power_modes hQ A {0,1} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa using hAQ
      · simpa using hsq)
    have hd : Q^2 ∣ 2*Q*R := by simpa [hs] using hh
    rw [pow_two,show 2*Q*R = Q*(2*R) by ring] at hd
    exact (hQ.coprime_iff_not_dvd.mp (((Nat.coprime_primes hQ Nat.prime_two).mpr hQ2.ne').mul_right
      ((Nat.coprime_primes hQ hR).mpr hQR))) ((Nat.mul_dvd_mul_iff_left hQ.pos).mp hd)
  have hAmix := router_board_unsigned_nonzero hQ hR hQ2.ne' hR2.ne' hQR A hBA
  obtain ⟨a,v,Y,Z,hY,hYc,hZ,hZc,hex⟩ := hBB
  have hpar := even_square_even_divisor_board_branch_parity hQ hR hQ2.ne' hR2.ne' hQR A B h
    (h.1.trans hs) hA2 hBt hBQ hAm hmQ2 hAmix a v Y Z hY hYc hZ hZc hex
  have hplane : ¬ NoCoordPlane (lowTriple 2 Q R '' (↑B : Set _)) := by
    intro hn
    obtain ⟨_,⟨b,hb,rfl⟩,hbad⟩ := hn.1 (evenParity a)
    rw [even_square_lowTriple_crt hQ hR hQ2.ne' hR2.ne' hQR] at hbad
    exact hbad (hpar b hb)
  exact tiles_both_of_one_low_plane Nat.prime_two hQ hR A B hA h hplane
    lower.periodTwo.spectralTile lower.periodQ.spectralTile lower.omitR

end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_square_even_divisor_board_branch_parity

#print axioms FugledeP2Q2R.tiles_both_even_squared_two_genuine_boards_of_nonzero_QR
