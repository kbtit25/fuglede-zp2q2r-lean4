module

public import EvenSquaredBalancedDispatch

/-! A nonplanar balanced lone-top pair has no singleton line in the
top-zero side, by the actual central-and-two-arms packing bound. -/

public section
open Polynomial
namespace FugledeP2Q2R

private theorem cap_quad_parity (a b : ZMod 4) :
    evenParity a = evenParity b → a = b ∨ a = b+2 := by decide +revert

private theorem cap_center_other (a b c : ZMod 4) :
    evenParity b = evenParity a → evenParity c = evenParity a → b ≠ a → c ≠ a → b = c := by
  decide +revert

private theorem cap_qfiber {Q : ℕ} [NeZero Q] [NeZero (Q*Q)] (v : ZMod Q) :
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
  rw [hset, Finset.card_product]
  simp

private theorem cap_y_order {Q : ℕ} (hQ : Nat.Prime Q)
    [NeZero Q] [NeZero (Q*Q)] {a b : ZMod (Q*Q)}
    (h : qLow Q a ≠ qLow Q b) : addOrderOf (a-b) = Q^2 := by
  have hn : a ≠ b := fun hh => h (congrArg (qLow Q) hh)
  rcases primeSquare_order_ne_zero hQ (sub_ne_zero.mpr hn) with h1 | h2
  · have hh := primeSquare_cast_eq_zero_of_small_order
      (show addOrderOf (a-b) ∣ Q from h1.symm ▸ dvd_refl Q)
    change qLow Q (a-b) = 0 at hh
    rw [map_sub, sub_eq_zero] at hh
    exact (h hh).elim
  · exact h2

private theorem cap_force {Q R l : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    {a b : EvenSquareCRT Q R} (ha : e.symm a ∈ B) (hb : e.symm b ∈ B)
    (hl : l ≠ 1) (ho : addOrderOf (a-b) = l) :
    cyclotomic l ℤ ∣ maskPolynomial A := by
  have he : addOrderOf (e.symm a - e.symm b) = l := by rwa [← map_sub, AddEquiv.addOrderOf_eq]
  have hab : e.symm a ≠ e.symm b := by
    intro ha'
    rw [ha',sub_self,addOrderOf_zero] at he
    exact hl he.symm
  simpa only [he] using isSpectrum_difference_forces_cyclotomic A B h _ ha _ hb hab

/-- If the top-zero set contains a whole R-line, the center projects
injectively to a set of size QR, and the two arms have at most Q points
each. Thus a balanced pair cannot have such an R-line. -/
theorem even_square_no_R_line_balanced_lone_top {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * Q * R)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (b : ZMod (Q * Q))
    (hnparity : ¬ ∀ x y z,
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B → evenParity x = evenParity a)
    (hnq : ¬ ∀ x y z,
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B → qLow Q y = qLow Q b) :
    ¬ ∀ z : ZMod R, (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((a,b),z) ∈ B := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  intro hline
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let M (c : EvenSquareCRT Q R) := e.symm c ∈ B
  let v := qLow Q b
  let u := evenParity a
  push Not at hnparity hnq
  obtain ⟨z₀,x₀,hx₀,hopp,haway⟩ := even_square_checkerboard_arms_are_full_Q_lines
    hQ hR hQ2 hR2 hQR A B h hTopA hTopB hA2 u v
    (fun z => ⟨a,b,rfl,rfl,hline z⟩) hnparity hnq
  have hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A := by
    have hl : qLow Q (b+(Q : ℕ)) = v := by
      rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
    have hB₁ := (hopp x₀ b z₀ hx₀).mpr ⟨rfl,rfl,rfl⟩
    have hB₂ := (hopp x₀ (b+(Q : ℕ)) z₀ hx₀).mpr ⟨rfl,hl,rfl⟩
    refine cap_force e A B h hB₂ hB₁ hQ.ne_one ?_
    have hord := addOrderOf_cast_cofactor (show Q ∣ Q*Q from Nat.dvd_mul_right _ _)
    rw [Nat.mul_div_cancel_left _ hQ.pos] at hord
    change addOrderOf ((Q : ℕ) : ZMod (Q*Q)) = Q at hord
    simp [Prod.addOrderOf, add_sub_cancel_left, hord]
  have hQ2m : ¬ cyclotomic (Q^2) ℤ ∣ maskPolynomial A := by
    intro hQsq
    have hdiv := card_dvd_of_prime_power_modes hQ A {0,1} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa using hQ0
      · simpa using hQsq)
    have hdiv' : Q^2 ∣ A.card := by simpa using hdiv
    rw [hsize, pow_two, show 2 * Q * R = Q * (2 * R) by ac_rfl] at hdiv'
    exact hQ.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hQ Nat.prime_two).mpr hQ2).mul_right ((Nat.coprime_primes hQ hR).mpr hQR))
      (Nat.dvd_of_mul_dvd_mul_left hQ.pos hdiv')
  have hsame_low {x y y'} (h1 : M ((x,y),z₀)) (h2 : M ((x,y'),z₀)) :
      qLow Q y = qLow Q y' := by
    by_contra hn
    apply hQ2m
    refine cap_force e A B h h1 h2 (by nlinarith [hQ.two_le]) ?_
    simp [Prod.addOrderOf, cap_y_order hQ hn]
  obtain ⟨x₁,y₁,z₁,hm₁,hy₁⟩ := hnq
  have haSpec {x y z} (hy : qLow Q y ≠ v) (hm : M ((x,y),z)) :
      x ≠ a := by
    have hz := (haway x y z hy hm).2.1
    subst z
    rintro rfl
    exact hy (hsame_low hm (hline z₀))
  have haway_unique {x y z} (hy : qLow Q y ≠ v) (hm : M ((x,y),z)) :
      x = x₁ ∧ qLow Q y = qLow Q y₁ ∧ z = z₀ := by
    obtain ⟨hxu,hz,_⟩ := haway x y z hy hm
    obtain ⟨hx₁u,hz₁,_⟩ := haway x₁ y₁ z₁ hy₁ hm₁
    have he := cap_center_other a x x₁ hxu hx₁u (haSpec hy hm) (haSpec hy₁ hm₁)
    subst z z₁ x
    exact ⟨rfl,hsame_low hm hm₁,rfl⟩
  let S := B.map e.toEmbedding
  have hS (c : EvenSquareCRT Q R) : c ∈ S ↔ M c := by
    simp only [S, Finset.mem_map, M]
    constructor
    · rintro ⟨d,hd,he⟩
      change e d = c at he
      rw [← he,e.symm_apply_apply]
      exact hd
    · intro hm
      exact ⟨e.symm c,hm,e.apply_symm_apply _⟩
  let C := S.filter fun c => evenParity c.1.1 = u ∧ qLow Q c.1.2 = v
  let D := S.filter fun c => evenParity c.1.1 ≠ u
  let E := S.filter fun c => qLow Q c.1.2 ≠ v
  let Y (d : ZMod Q) := Finset.univ.filter fun y : ZMod (Q*Q) => qLow Q y = d
  have hc : C.card ≤ Q*R := by
    have hh : C.card ≤ ((Y v) ×ˢ (Finset.univ : Finset (ZMod R))).card := by
      apply Finset.card_le_card_of_injOn (fun (c : EvenSquareCRT Q R) => (c.1.2,c.2))
      · rintro ⟨⟨x,y⟩,z⟩ hc
        have hy := ((Finset.mem_filter.mp hc).2).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,Finset.mem_univ _⟩
      · rintro ⟨⟨x,y⟩,z⟩ hx ⟨⟨x',y'⟩,z'⟩ hx' hh
        have heY : y = y' := congrArg Prod.fst hh
        have heZ : z = z' := congrArg Prod.snd hh
        subst y' z'
        obtain ⟨hxS,hxC,_⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx'S,hx'C,_⟩ := Finset.mem_filter.mp hx'
        rcases cap_quad_parity x x' (hxC.trans hx'C.symm) with rfl | heX
        · rfl
        · exfalso
          apply hA2
          change ((x,y),z) ∈ S at hxS
          rw [heX] at hxS
          refine cap_force e A B h ((hS _).mp hxS) ((hS _).mp hx'S) (by decide) ?_
          have hord : addOrderOf (2 : ZMod 4) = 2 := by
            change addOrderOf ((2 : ℕ) : ZMod 4) = 2
            rw [ZMod.addOrderOf_coe _ (by decide : 4 ≠ 0)]
            decide
          simp [Prod.addOrderOf, add_sub_cancel_left, hord]
    simpa [Y,Finset.card_product,cap_qfiber,ZMod.card] using hh
  have hd : D.card ≤ Q := by
    have hh : D.card ≤ (Y v).card := by
      apply Finset.card_le_card_of_injOn (fun (c : EvenSquareCRT Q R) => c.1.2)
      · rintro ⟨⟨x,y⟩,z⟩ hm
        obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hm
        have ho := (hopp x y z hx).mp ((hS _).mp hs)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho.2.1⟩
      · rintro ⟨⟨x,y⟩,z⟩ hm ⟨⟨x',y'⟩,z'⟩ hm' hh
        obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hm
        obtain ⟨hs',hx'⟩ := Finset.mem_filter.mp hm'
        obtain ⟨rfl,_,rfl⟩ := (hopp x y z hx).mp ((hS _).mp hs)
        obtain ⟨rfl,_,rfl⟩ := (hopp x' y' z' hx').mp ((hS _).mp hs')
        exact Prod.ext (Prod.ext rfl hh) rfl
    simpa [Y,cap_qfiber] using hh
  have he : E.card ≤ Q := by
    have hh : E.card ≤ (Y (qLow Q y₁)).card := by
      apply Finset.card_le_card_of_injOn (fun (c : EvenSquareCRT Q R) => c.1.2)
      · rintro ⟨⟨x,y⟩,z⟩ hm
        obtain ⟨hs,hy⟩ := Finset.mem_filter.mp hm
        have ho := haway_unique hy ((hS _).mp hs)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho.2.1⟩
      · rintro ⟨⟨x,y⟩,z⟩ hm ⟨⟨x',y'⟩,z'⟩ hm' hh
        obtain ⟨hs,hy⟩ := Finset.mem_filter.mp hm
        obtain ⟨hs',hy'⟩ := Finset.mem_filter.mp hm'
        obtain ⟨rfl,_,rfl⟩ := haway_unique hy ((hS _).mp hs)
        obtain ⟨rfl,_,rfl⟩ := haway_unique hy' ((hS _).mp hs')
        exact Prod.ext (Prod.ext rfl hh) rfl
    simpa [Y,cap_qfiber] using hh
  have hcov : S ⊆ (C ∪ D) ∪ E := by
    intro c hm
    by_cases hx : evenParity c.1.1 = u
    · by_cases hy : qLow Q c.1.2 = v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hx,hy⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hy⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hx⟩))
  have hle : S.card ≤ Q*R+Q+Q := calc
    S.card ≤ ((C ∪ D) ∪ E).card := Finset.card_le_card hcov
    _ ≤ (C ∪ D).card + E.card := Finset.card_union_le _ _
    _ ≤ (C.card + D.card) + E.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ Q*R+Q+Q := Nat.add_le_add (Nat.add_le_add hc hd) he
  have hs : S.card = 2*Q*R := by
    change (B.map e.toEmbedding).card = _
    rw [Finset.card_map, h.1, hsize]
  rw [hs] at hle
  have hr : 2 < R := lt_of_le_of_ne hR.two_le hR2.symm
  have hn : 2*Q < Q*R := by
    rw [mul_comm 2 Q]
    exact Nat.mul_lt_mul_of_pos_left hr hQ.pos
  nlinarith

private theorem cap_mod_annihilator {m l : ℕ} (hm : m.Coprime l) (a : ZMod m)
    (ha : l • a = 0) : a = 0 := by
  have hm0 : m • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hmd : addOrderOf a ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm0
  have hld : addOrderOf a ∣ l := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp (hm ▸ Nat.dvd_gcd hmd hld))

/-- With neither parity nor low Q constant, every occupied low cell
must be a family of Q-lines, so the whole set has actual Q-period.
There is no hypothesis on either odd pure mode. -/
theorem even_square_balanced_lone_top_Q_period {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * Q * R)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hnparity : ∀ a : ZMod 4, ¬ ∀ x y z,
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B → evenParity x = evenParity a)
    (hnq : ∀ v : ZMod Q, ¬ ∀ x y z,
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B → qLow Q y = v) :
    ∀ b ∈ B, ∀ t, Q • t = 0 → b + t ∈ B := by
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  have h4Q : (4 : ℕ).Coprime Q := by
    simpa using ((Nat.coprime_primes Nat.prime_two hQ).mpr hQ2.symm).pow_left 2
  have hRQc := (Nat.coprime_primes hR hQ).mpr hQR.symm
  intro b hb t ht
  generalize hbC : e b = xyz
  generalize htC : e t = uvw
  rcases xyz with ⟨⟨x,y⟩,z⟩
  rcases uvw with ⟨⟨u,v⟩,w⟩
  have hb' : e.symm ((x,y),z) ∈ B := by
    rw [← hbC, AddEquiv.symm_apply_apply]
    exact hb
  have he' : e.symm ((x+u,y+v),z+w) = b + t := by
    apply e.injective
    rw [e.apply_symm_apply,map_add,hbC,htC]
    rfl
  rw [← he']
  have ht' : e (Q • t) = Q • ((u,v),w) := by rw [map_nsmul,htC]
  rw [ht,map_zero] at ht'
  have hu := cap_mod_annihilator h4Q u (congrArg (fun a : EvenSquareCRT Q R => a.1.1) ht'.symm)
  have hv : Q • v = 0 := congrArg (fun a : EvenSquareCRT Q R => a.1.2) ht'.symm
  have hw := cap_mod_annihilator hRQc w (congrArg (fun a : EvenSquareCRT Q R => a.2) ht'.symm)
  rw [hu,hw,add_zero,add_zero]
  have hv' := primeSquare_cast_eq_zero_of_small_order
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv)
  change qLow Q v = 0 at hv'
  have hlow : qLow Q (y + v) = qLow Q y := by rw [map_add, hv', add_zero]
  rcases even_square_lone_top_balanced_cell_lines hQ hR hQ2 hR2 hQR A B h hsize
      hTopA hTopB hA2 x (qLow Q y) (hnparity x) (hnq (qLow Q y)) with hQline | hRline
  · exact (hQline y (y+v) z rfl hlow).1.mp hb'
  · exact (even_square_no_R_line_balanced_lone_top hQ hR hQ2 hR2 hQR A B h hsize
      hTopA hTopB hA2 x y (hnparity x) (hnq (qLow Q y))
      (fun z' => (hRline y z z' rfl).1.mp hb')).elim

end FugledeP2Q2R
#print axioms FugledeP2Q2R.even_square_no_R_line_balanced_lone_top
#print axioms FugledeP2Q2R.even_square_balanced_lone_top_Q_period
