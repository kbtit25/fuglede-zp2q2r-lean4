module

public import EvenSquaredOddBalancedClosure
public import SingletonTwoUniformLowGrid
public import LowPlaneClosure

/-! Exact checkerboards and joint QR equidistribution at the squared
even prime. -/

public section
open scoped BigOperators
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- A complementary checkerboard with both boxes genuinely occupied. -/
@[expose] def EvenSquaredNondegenerateBoard {Q R : ℕ}
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (B : Finset (ZMod (2^2*Q^2*R))) : Prop :=
  ∃ (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R)),
    (∃ y ∈ Y, qLow Q y = v) ∧ (∃ y ∉ Y, qLow Q y = v) ∧ Z.Nonempty ∧ (∃ z, z ∉ Z) ∧
    ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      (e.symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))

private theorem router_qfiber_card {Q : ℕ} [NeZero Q] [NeZero (Q*Q)] (v : ZMod Q) :
    (Finset.univ.filter fun y : ZMod (Q*Q) => qLow Q y = v).card = Q := by
  classical
  let e := cyclicDigits Q Q
  have he (y : ZMod (Q * Q)) : (e y).1 = qLow Q y := cyclicDigits_fst Q Q y
  rw [← Finset.card_image_of_injective _ e.injective]
  have hset : Finset.image e (Finset.univ.filter fun y => qLow Q y = v) =
      {v} ×ˢ (Finset.univ : Finset (Fin Q)) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (he a).trans ha
    · intro hc
      exact ⟨e.symm c, (he _).symm.trans ((congrArg Prod.fst (e.apply_symm_apply c)).trans hc),
        e.apply_symm_apply c⟩
  rw [hset,Finset.card_product]
  simp

private theorem router_force_crt_difference {Q R k : ℕ}
    [NeZero (2^2*Q^2*R)]
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    {x y : EvenSquareCRT Q R} (hx : e.symm x ∈ B) (hy : e.symm y ∈ B)
    (hk : k ≠ 1) (ho : addOrderOf (x-y) = k) :
    cyclotomic k ℤ ∣ maskPolynomial A := by
  have horder : addOrderOf (e.symm x-e.symm y) = k := by rwa [← map_sub,AddEquiv.addOrderOf_eq]
  have hne : e.symm x ≠ e.symm y := by
    intro he
    rw [he,sub_self,addOrderOf_zero] at horder
    exact hk horder.symm
  simpa only [horder] using isSpectrum_difference_forces_cyclotomic A B h _ hx _ hy hne

private theorem router_same_qLow_order {Q : ℕ} [NeZero Q] [NeZero (Q*Q)]
    (hQ : Nat.Prime Q) {y y' : ZMod (Q*Q)}
    (hl : qLow Q y = qLow Q y') (hn : y ≠ y') : addOrderOf (y-y') = Q := by
  have h0 : qLow Q (y-y') = 0 := by rw [map_sub,hl,sub_self]
  exact ((Nat.dvd_prime hQ).mp (addOrderOf_dvd_right_factor_of_cast_eq_zero _ h0)).resolve_left
    (fun ho => hn (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp ho)))

/-- Each nondegenerate actual board supplies both odd prime difference
orders. The two low modes therefore vanish on the spectral mate. -/
theorem even_squared_board_forces_opposite_odd_pure_zeros {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hb : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    (cyclotomic Q ℤ ∣ maskPolynomial A) ∧ (cyclotomic R ℤ ∣ maskPolynomial A) := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  obtain ⟨a,v,Y,Z,⟨y,hy,hyv⟩,⟨y',hy',hy'v⟩,⟨z,hz⟩,⟨z',hz'⟩,hboard⟩ := hb
  have hpar := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) a
  have h1 (u : ZMod (Q*Q)) (w : ZMod R) (hu : qLow Q u = v) (hyu : u ∈ Y) (hw : w ∈ Z) :
      e.symm ((a,u),w) ∈ B := (hboard _ _ _ rfl hu).mpr (Or.inl ⟨rfl,hyu,hw⟩)
  have h2 (u : ZMod (Q*Q)) (w : ZMod R) (hu : qLow Q u = v) (hyu : u ∉ Y) (hw : w ∉ Z) :
      e.symm ((a+2,u),w) ∈ B := (hboard _ _ _ hpar hu).mpr (Or.inr ⟨rfl,hyu,hw⟩)
  let L := (Finset.univ : Finset (ZMod (Q*Q))).filter (fun u => qLow Q u = v)
  have hs : (L.filter (· ∈ Y)).card + (L.filter (· ∉ Y)).card = Q := by
    rw [Finset.card_filter_add_card_filter_not]
    exact router_qfiber_card v
  have hRsum : Z.card + (Zᶜ).card = R := by rw [Finset.card_add_card_compl,ZMod.card]
  have forceQ (x : ZMod 4) (w : ZMod R) {u u' : ZMod (Q*Q)}
      (hu : qLow Q u = qLow Q u') (hu' : u ≠ u')
      (hb : e.symm ((x,u),w) ∈ B) (hb' : e.symm ((x,u'),w) ∈ B) :
      cyclotomic Q ℤ ∣ maskPolynomial A := by
    refine router_force_crt_difference e A B h hb hb' hQ.ne_one ?_
    simp [Prod.addOrderOf,router_same_qLow_order hQ hu hu']
  have forceR (x : ZMod 4) (u : ZMod (Q*Q)) {w w' : ZMod R}
      (hw : w ≠ w') (hb : e.symm ((x,u),w) ∈ B) (hb' : e.symm ((x,u),w') ∈ B) :
      cyclotomic R ℤ ∣ maskPolynomial A := by
    refine router_force_crt_difference e A B h hb hb' hR.ne_one ?_
    have hd : addOrderOf (w-w') ∣ R := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
    have ho := ((Nat.dvd_prime hR).mp hd).resolve_left
      (fun he => hw (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp he)))
    simp [Prod.addOrderOf,ho]
  constructor
  · have hbig : 1 < (L.filter (· ∈ Y)).card ∨ 1 < (L.filter (· ∉ Y)).card := by
      have hQ3 : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
      omega
    rcases hbig with hL | hG
    · obtain ⟨u,h₀,u',h₁,hne⟩ := Finset.one_lt_card.mp hL
      have hu : qLow Q u = v := (Finset.mem_filter.mp (Finset.mem_filter.mp h₀).1).2
      have hu' : qLow Q u' = v := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      exact forceQ a z (hu.trans hu'.symm) hne (h1 _ _ hu (Finset.mem_filter.mp h₀).2 hz)
        (h1 _ _ hu' (Finset.mem_filter.mp h₁).2 hz)
    · obtain ⟨u,h₀,u',h₁,hne⟩ := Finset.one_lt_card.mp hG
      have hu : qLow Q u = v := (Finset.mem_filter.mp (Finset.mem_filter.mp h₀).1).2
      have hu' : qLow Q u' = v := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      exact forceQ (a+2) z' (hu.trans hu'.symm) hne (h2 _ _ hu (Finset.mem_filter.mp h₀).2 hz')
        (h2 _ _ hu' (Finset.mem_filter.mp h₁).2 hz')
  · have hbig : 1 < Z.card ∨ 1 < (Zᶜ).card := by
      have hR3 : 2 < R := lt_of_le_of_ne hR.two_le hR2.symm
      omega
    rcases hbig with hL | hG
    · obtain ⟨w,hw,w',hw',hne⟩ := Finset.one_lt_card.mp hL
      exact forceR a y hne (h1 _ _ hyv hy hw) (h1 _ _ hyv hy hw')
    · obtain ⟨w,hw,w',hw',hne⟩ := Finset.one_lt_card.mp hG
      exact forceR (a+2) y' hne (h2 _ _ hy'v hy' (Finset.mem_compl.mp hw))
        (h2 _ _ hy'v hy' (Finset.mem_compl.mp hw'))

set_option maxHeartbeats 1500000 in
/-- Any exact checkerboard forces the unsigned double-square mode to
be nonzero. If that mode vanished, its two-variable marginal would
satisfy the exact rectangle identity, but this board has both
cross-corners empty after summing over the singleton coordinate. -/
private theorem router_board_unsigned_nonzero {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (B : Finset (ZMod (2^2*Q^2*R)))
    (hboard : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    ¬ cyclotomic (2^2*Q^2) ℤ ∣ maskPolynomial B := by
  classical
  intro hz
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let n := 2^2*Q^2*R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  obtain ⟨a,v,Y,Z,⟨y,hy,hyv⟩,⟨y',hy',hy'v⟩,_,_,hboard⟩ := hboard
  let p (x : ZMod 4) (q : ZMod (Q*Q)) (z : ZMod R) : ZMod n := e.symm ((x,q),z)
  let w := p 0 0 1
  let s := p 2 0 0
  let t := p 0 (y'-y) 0
  have hw : addOrderOf w = R := by
    dsimp only [w,p]
    rw [AddEquiv.addOrderOf_eq,Prod.addOrderOf]
    change Nat.lcm (addOrderOf (0 : ZMod 4 × ZMod (Q*Q))) (addOrderOf (1 : ZMod R)) = R
    simp [addOrderOf_zero,ZMod.addOrderOf_one]
  have hs : 2 • s = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero,show e s = ((2,0),0) from e.apply_symm_apply _]
    change ((2 • (2 : ZMod 4),2 • (0 : ZMod (Q*Q))),2 • (0 : ZMod R)) = ((0,0),0)
    rw [show 2 • (2 : ZMod 4) = 0 by decide,nsmul_zero,nsmul_zero]
  have ht : Q • t = 0 := by
    have hlow : qLow Q (y'-y) = 0 := by rw [map_sub,hyv,hy'v,sub_self]
    have hkill := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hlow)
    apply e.injective
    rw [map_nsmul,map_zero,show e t = ((0,y'-y),0) from e.apply_symm_apply _]
    change ((Q • (0 : ZMod 4),Q • (y'-y)),Q • (0 : ZMod R)) = ((0,0),0)
    rw [hkill,nsmul_zero,nsmul_zero]
  let M (x : ZMod 4) (q : ZMod (Q*Q)) : ℕ :=
    (Finset.univ.filter (fun k : Fin R => p x q (k.val : ZMod R) ∈ B)).card
  have hM (x : ZMod 4) (q : ZMod (Q*Q)) :
      (M x q : ℂ) = alongOrbit R (indicator B) w (p x q 0) := by
    have hadd (k : Fin R) : p x q 0 + k.val • w = p x q (k.val : ZMod R) := by
      dsimp only [p,w]
      rw [← map_nsmul,← map_add]
      congr 1
      change ((x + k.val • (0 : ZMod 4), q + k.val • (0 : ZMod (Q*Q))),
        (0 : ZMod R) + k.val • (1 : ZMod R)) = ((x,q),(k.val : ZMod R))
      simp
    simp only [M,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      alongOrbit,hadd,indicator_apply]
  have hs₀ : p a y 0 + s = p (a+2) y 0 := by
    simp [p,s,← map_add]
  have haddQ : y + (y'-y) = y' := by abel
  have ht₀ : p a y 0 + t = p a y' 0 := by
    simp [p,t,← map_add,haddQ]
  have hst : p a y 0 + s + t = p (a+2) y' 0 := by
    simp [p,s,t,← map_add,haddQ]
  have he := square_square_mode_implies_marginal_rectangle Nat.prime_two hQ hR B hz w s t hw hs ht
    (p a y 0)
  rw [hst,hs₀,ht₀,← hM,← hM,← hM,← hM] at he
  have hmN : M (a+2) y' + M a y = M (a+2) y + M a y' := by exact_mod_cast he
  have hpar := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) a
  have hane := (show ∀ c : ZMod 4, c ≠ c+2 by decide) a
  have hn₀ (k : Fin R) : p a y' (k.val : ZMod R) ∉ B := by
    intro hm
    exact (by simpa [hane,hy'] using (hboard a y' _ rfl hy'v).mp hm : False)
  have hn₁ (k : Fin R) : p (a+2) y (k.val : ZMod R) ∉ B := by
    intro hm
    exact (by simpa [hane.symm,hy] using (hboard (a+2) y _ hpar hyv).mp hm : False)
  have hM₀ : M a y' = 0 := by simp [M,hn₀]
  have hM₁ : M (a+2) y = 0 := by simp [M,hn₁]
  let k₀ : Fin R := ⟨0,hR.pos⟩
  have hk₀ : (k₀.val : ZMod R) = 0 := by simp [k₀]
  by_cases hZ : (0 : ZMod R) ∈ Z
  · have hm : p a y (k₀.val : ZMod R) ∈ B := by
      rw [hk₀]
      exact (hboard a y _ rfl hyv).mpr (Or.inl ⟨rfl,hy,hZ⟩)
    have hpos : 0 < M a y := Finset.card_pos.mpr ⟨k₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    omega
  · have hm : p (a+2) y' (k₀.val : ZMod R) ∈ B := by
      rw [hk₀]
      exact (hboard (a+2) y' _ hpar hy'v).mpr (Or.inr ⟨rfl,hy',hZ⟩)
    have hpos : 0 < M (a+2) y' := Finset.card_pos.mpr ⟨k₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    omega

/-- With both tops zero and both boards genuine at size QR, neither
member can have a nonzero QR mode. The other modes needed by the
outside-row contradiction are consequences, not extra assumptions. -/
theorem even_squared_odd_divisor_two_boards_force_both_QR_zeros {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = Q*R)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hBA : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) A)
    (hBB : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    (cyclotomic (Q*R) ℤ ∣ maskPolynomial A) ∧ (cyclotomic (Q*R) ℤ ∣ maskPolynomial B) := by
  have go (C D : Finset (ZMod (2^2*Q^2*R))) (hCD : IsSpectrum _ C D)
      (hc : C.card = Q*R) (hTD : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial D)
      (hBC : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) C)
      (hBD : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) D) :
      cyclotomic (Q*R) ℤ ∣ maskPolynomial C := by
    by_contra hm
    have hpC := (even_squared_board_forces_opposite_odd_pure_zeros hQ hR hQ2 hR2 hQR C D hCD hBD).1
    have hpD := (even_squared_board_forces_opposite_odd_pure_zeros hQ hR hQ2 hR2 hQR D C
      (isSpectrum_swap hCD) hBC).1
    have hsC : ¬ cyclotomic (Q^2) ℤ ∣ maskPolynomial C := by
      intro he
      have hdiv := card_dvd_of_prime_power_modes hQ C ({0,1} : Finset ℕ) (by
        intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simpa using hpC
        · exact he)
      have hdiv' : Q^2 ∣ C.card := by simpa using hdiv
      rw [hc,pow_two] at hdiv'
      exact hQR (((Nat.dvd_prime hR).mp (Nat.dvd_of_mul_dvd_mul_left hQ.pos hdiv')).resolve_left hQ.ne_one)
    have hMix := router_board_unsigned_nonzero hQ hR hQ2 hR2 hQR C hBC
    obtain ⟨a,v,Y,Z,hY,hYc,hZ,hZc,hboard⟩ := hBD
    exact even_square_odd_divisor_board_branch_contradiction hQ hR hQ2 hR2 hQR C D hCD
      (hCD.1.trans hc) hTD hpD hm hsC hMix a v Y Z hY hYc hZ hZc hboard
  exact ⟨go A B h hs hTB hBA hBB, go B A (isSpectrum_swap h) (h.1.trans hs) hTA hBB hBA⟩

private theorem router_crt_natCast {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (k : ℕ) : evenSquareCRTEq hQ hR hQ2 hR2 hQR (k : ZMod (2^2*Q^2*R)) =
      (((k : ZMod 4),(k : ZMod (Q*Q))),(k : ZMod R)) := by
  have hc : (2 ^ 2).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have hn : (2 ^ 2 * (Q * Q)).Coprime R := by
    simpa only [pow_two] using
      (((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2).mul_left
        (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2)
  let g : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+* EvenSquareCRT Q R :=
    (ZMod.ringEquivCongr (show 2 ^ 2 * Q ^ 2 * R = 4 * (Q * Q) * R by ring)).trans
      ((ZMod.chineseRemainder hn).trans ((ZMod.chineseRemainder hc).prodCongr (RingEquiv.refl (ZMod R))))
  change g (k : ZMod (2^2*Q^2*R)) = (k : EvenSquareCRT Q R)
  exact map_natCast g k

private theorem router_distinct_qLow_order {Q : ℕ} [NeZero Q] [NeZero (Q*Q)]
    (hQ : Nat.Prime Q) {y y' : ZMod (Q*Q)} (hl : qLow Q y ≠ qLow Q y') :
    addOrderOf (y-y') = Q^2 := by
  have hn : y ≠ y' := fun he => hl (congrArg (qLow Q) he)
  rcases primeSquare_order_ne_zero hQ (sub_ne_zero.mpr hn) with h | h
  · have hh := primeSquare_cast_eq_zero_of_small_order
      (show addOrderOf (y-y') ∣ Q from h.symm ▸ dvd_refl Q)
    change qLow Q (y-y') = 0 at hh
    rw [map_sub,sub_eq_zero] at hh
    exact (hl hh).elim
  · exact h

private theorem router_parity_diff_order (x x' : ZMod 4) (h : evenParity x ≠ evenParity x') :
    addOrderOf (x-x') = 4 := by
  have hm : (x-x').val = 1 ∨ (x-x').val = 3 :=
    (show ∀ a b : ZMod 4, evenParity a ≠ evenParity b →
      (a-b).val = 1 ∨ (a-b).val = 3 by decide) x x' h
  conv_lhs => rw [← ZMod.natCast_zmod_val (x-x')]
  rw [ZMod.addOrderOf_coe _ (by decide : 4 ≠ 0)]
  rcases hm with hm | hm <;> rw [hm] <;> decide

set_option maxHeartbeats 1600000 in
/-- At odd divisor size QR and three joint QR zeros, each actual
low-Q/singleton slice is a singleton. Against a missing 4Q² mode,
the whole z-slice has one parity. Any two different active parities
would then contradict the primitive zero by the mixed rectangle. -/
theorem even_squared_odd_divisor_uniform_QR_forces_parity_plane {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hAQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hAR : cyclotomic R ℤ ∣ maskPolynomial A)
    (hAQR : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hmB : ¬ cyclotomic (2^2*Q^2) ℤ ∣ maskPolynomial B) :
    ∃ u : ZMod 2, ∀ a ∈ A, (lowTriple 2 Q R a).1 = u := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (1 < Q) := ⟨hQ.one_lt⟩
  let n := 2^2*Q^2*R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let C (x : ZMod 4) (y : ZMod (Q*Q)) (z : ZMod R) : ZMod n := e.symm ((x,y),z)
  have hdQ : Q ∣ n := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_left _ (2^2)).trans (Nat.dvd_mul_right _ R))
  have hdR : R ∣ n := Nat.dvd_mul_left _ _
  have hdQR : Q*R ∣ n := ⟨4*Q,by dsimp [n]; ring⟩
  have hqcast (b : ZMod n) : qLow Q (e b).1.2 = ZMod.castHom hdQ (ZMod Q) b := by
    rw [← ZMod.natCast_zmod_val b,router_crt_natCast hQ hR hQ2 hR2 hQR]
    change qLow Q ((b.val : ℕ) : ZMod (Q*Q)) = ZMod.castHom hdQ (ZMod Q) ((b.val : ℕ) : ZMod n)
    rw [map_natCast,map_natCast]
  have hrcast (b : ZMod n) : (e b).2 = ZMod.castHom hdR (ZMod R) b := by
    rw [← ZMod.natCast_zmod_val b,router_crt_natCast hQ hR hQ2 hR2 hQR,map_natCast]
  have hparcast (b : ZMod n) : evenParity (e b).1.1 = (lowTriple 2 Q R b).1 := by
    rw [← ZMod.natCast_zmod_val b,router_crt_natCast hQ hR hQ2 hR2 hQR]
    change evenParity ((b.val : ℕ) : ZMod 4) =
      ZMod.castHom (Nat.dvd_mul_left 2 (2*Q^2*R) |>.trans
        (show (2*Q^2*R)*2 ∣ n from ⟨1,by dsimp [n]; ring⟩)) (ZMod 2) ((b.val : ℕ) : ZMod n)
    rw [map_natCast,map_natCast]
  let F (v : ZMod Q) (z : ZMod R) := A.filter (fun b => qLow Q (e b).1.2 = v ∧ (e b).2 = z)
  have hF (v : ZMod Q) (z : ZMod R) : (F v z).card = 1 := by
    have hh := card_joint_prime_residue_filter_of_three_modes (k := 1)
      hQ hR hQR hdQR hdQ hdR A (by simpa using hs) hAQ hAR hAQR v z
    simpa only [F,hqcast,hrcast] using hh
  have hthere (v : ZMod Q) (z : ZMod R) : ∃ x y, qLow Q y = v ∧ C x y z ∈ A := by
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (hF v z ▸ (by decide : 0 < (1 : ℕ)))
    obtain ⟨hbA,hbq,hbz⟩ := Finset.mem_filter.mp hb
    refine ⟨(e b).1.1,(e b).1.2,hbq,?_⟩
    rw [← hbz]
    change e.symm (e b) ∈ A
    rwa [e.symm_apply_apply]
  have hunique {x x' : ZMod 4} {y y' : ZMod (Q*Q)} {z : ZMod R}
      (hq : qLow Q y = qLow Q y') (ha : C x y z ∈ A) (ha' : C x' y' z ∈ A) :
      ((x,y),z) = ((x',y'),z) := by
    have hone : (F (qLow Q y) z).card ≤ 1 := le_of_eq (hF _ _)
    suffices C x y z = C x' y' z from e.symm.injective this
    exact Finset.card_le_one.mp hone (C x y z) (Finset.mem_filter.mpr ⟨ha,by
      change qLow Q (e (e.symm _)).1.2 = _ ∧ (e (e.symm _)).2 = _
      rw [e.apply_symm_apply]; exact ⟨rfl,rfl⟩⟩)
      (C x' y' z) (Finset.mem_filter.mpr ⟨ha',by
      change qLow Q (e (e.symm _)).1.2 = _ ∧ (e (e.symm _)).2 = _
      rw [e.apply_symm_apply]; exact ⟨hq.symm,rfl⟩⟩)
  have h4Q : (4 : ℕ).Coprime (Q^2) :=
    Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have h4Qmul : Nat.lcm 4 (Q^2) = 2^2*Q^2 := h4Q.lcm_eq_mul
  have hcross {x x' : ZMod 4} {y y' : ZMod (Q*Q)} {z : ZMod R}
      (ha : C x y z ∈ A) (ha' : C x' y' z ∈ A)
      (hp : evenParity x ≠ evenParity x') : qLow Q y = qLow Q y' := by
    by_contra hq
    apply hmB
    refine router_force_crt_difference e B A (isSpectrum_swap h) ha ha'
      (by nlinarith [hQ.two_le]) ?_
    change addOrderOf (((x,y),z) - ((x',y'),z)) = _
    simp only [Prod.addOrderOf,Prod.mk_sub_mk,sub_self,addOrderOf_zero,Nat.lcm_one_right]
    rw [router_parity_diff_order _ _ hp,router_distinct_qLow_order hQ hq,h4Qmul]
  have hsame {x x' : ZMod 4} {y y' : ZMod (Q*Q)} {z : ZMod R}
      (ha : C x y z ∈ A) (ha' : C x' y' z ∈ A) :
      evenParity x = evenParity x' := by
    by_contra hn
    have hh := hcross ha ha' hn
    obtain ⟨v,hv⟩ := exists_ne (qLow Q y)
    obtain ⟨u,w,hw,hm⟩ := hthere v z
    apply hv
    by_cases hp : evenParity u = evenParity x
    · exact hw.symm.trans ((hcross hm ha' (hp.trans_ne hn)).trans hh.symm)
    · exact hw.symm.trans (hcross hm ha hp)
  obtain ⟨x,y,_,hy⟩ := hthere (0 : ZMod Q) (0 : ZMod R)
  refine ⟨evenParity x,?_⟩
  intro b hb
  rw [← hparcast]
  by_contra hbpar
  let zz := (e b).2
  have hb' : C (e b).1.1 (e b).1.2 zz ∈ A := by
    change e.symm (e b) ∈ A
    rwa [e.symm_apply_apply]
  have hnone (u : ZMod 4) (w : ZMod (Q*Q)) (hu : evenParity u = evenParity x) :
      C u w zz ∉ A := by
    intro he
    exact hbpar ((hsame hb' he).trans hu)
  let s := C 2 0 0
  let t := C 0 (Q : ZMod (Q*Q)) 0
  let w := C 0 0 zz
  have hs0 : 2 • s = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero,show e s = ((2,0),0) from e.apply_symm_apply _]
    change ((2 • (2 : ZMod 4),2 • (0 : ZMod (Q*Q))),2 • (0 : ZMod R)) = ((0,0),0)
    rw [show 2 • (2 : ZMod 4) = 0 by decide,nsmul_zero,nsmul_zero]
  have ht0 : Q • t = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero,show e t = ((0,(Q : ZMod (Q*Q))),0) from e.apply_symm_apply _]
    change ((Q • (0 : ZMod 4),Q • (Q : ZMod (Q*Q))),Q • (0 : ZMod R)) = ((0,0),0)
    rw [nsmul_eq_mul Q (Q : ZMod (Q*Q)),← Nat.cast_mul,ZMod.natCast_self,nsmul_zero,nsmul_zero]
  have hw0 : R • w = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero,show e w = ((0,0),zz) from e.apply_symm_apply _]
    change ((R • (0 : ZMod 4),R • (0 : ZMod (Q*Q))),R • zz) = ((0,0),0)
    rw [nsmul_zero,nsmul_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hcadd x₀ y₀ z₀ x₁ y₁ z₁ : C x₀ y₀ z₀ + C x₁ y₁ z₁ =
      C (x₀+x₁) (y₀+y₁) (z₀+z₁) := by
    dsimp only [C]
    rw [← map_add]
    rfl
  have hQne : (Q : ZMod (Q*Q)) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
    have hle := Nat.le_of_dvd hQ.pos hd
    have hgt : Q*1 < Q*Q := Nat.mul_lt_mul_of_pos_left hQ.one_lt hQ.pos
    omega
  have hyn : y+Q ≠ y := fun he => hQne (add_left_cancel (he.trans (add_zero y).symm))
  have hxn := (show ∀ c : ZMod 4, c+2 ≠ c by decide) x
  have hxp := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) x
  have hqy : qLow Q (y+Q) = qLow Q y := by rw [map_add,map_natCast,ZMod.natCast_self,add_zero]
  have hn₁ : C (x+2) y 0 ∉ A := fun hmem =>
    hxn (congrArg (fun u : EvenSquareCRT Q R => u.1.1) (hunique rfl hmem hy))
  have hn₂ : C x (y+Q) 0 ∉ A := fun hmem =>
    hyn (congrArg (fun u : EvenSquareCRT Q R => u.1.2) (hunique hqy hmem hy))
  have hn₃ : C (x+2) (y+Q) 0 ∉ A := fun hmem =>
    hxn (congrArg (fun u : EvenSquareCRT Q R => u.1.1) (hunique hqy hmem hy))
  have he := full_mode_mixed_difference_periodic Nat.prime_two hQ hR A hTA s t w hs0 ht0 hw0 (C x y 0)
  simp only [s,t,w,hcadd,add_zero,zero_add] at he
  norm_num [indicator_apply,hy,hn₁,hn₂,hn₃,hnone x y rfl,hnone x (y+Q) rfl,
    hnone (x+2) y hxp,hnone (x+2) (y+Q) hxp] at he

/-- The genuine two-board odd-divisor branch reduces to a proper parity
coset, with no assumed low, square, or mixed mode. -/
theorem even_squared_odd_divisor_two_boards_forces_parity_plane {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hBA : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) A)
    (hBB : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    ∃ u : ZMod 2, ∀ a ∈ A, (lowTriple 2 Q R a).1 = u := by
  obtain ⟨hAQ,hAR⟩ := even_squared_board_forces_opposite_odd_pure_zeros hQ hR hQ2 hR2 hQR A B h hBB
  have hAQR := (even_squared_odd_divisor_two_boards_force_both_QR_zeros
    hQ hR hQ2 hR2 hQR A B h hs hTA hTB hBA hBB).1
  exact even_squared_odd_divisor_uniform_QR_forces_parity_plane
    hQ hR hQ2 hR2 hQR A B h hs hAQ hAR hAQR hTA (router_board_unsigned_nonzero hQ hR hQ2 hR2 hQR B hBB)

end FugledeP2Q2R
#print axioms FugledeP2Q2R.even_squared_board_forces_opposite_odd_pure_zeros
#print axioms FugledeP2Q2R.even_squared_odd_divisor_two_boards_force_both_QR_zeros
#print axioms FugledeP2Q2R.even_squared_odd_divisor_uniform_QR_forces_parity_plane
#print axioms FugledeP2Q2R.even_squared_odd_divisor_two_boards_forces_parity_plane
