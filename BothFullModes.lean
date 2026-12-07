module

public import PrimeSquareFiberBound
public import SpectralCellRectangles
public import UniqueFiberForcesLowMode

/-! High-digit packing and actual line coverage for spectral pairs with
both top modes zero. -/

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

private def crtSquares {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P ^ 2 * Q ^ 2 * R) ≃+* (ZMod (P * P) × ZMod (Q * Q)) × ZMod R := by
  have h₁ : ((P * P) * (Q * Q)).Coprime R := by
    simpa only [pow_two, pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left
        (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  have h₂ : (P * P).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  exact (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans
      ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod R))))

private theorem crtSquares_low {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
    let e := crtSquares hP hQ hR hPQ hPR hQR
    (ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P) (e x).1.1,
      ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (e x).1.2, (e x).2) =
      lowTriple P Q R x := by
  dsimp only
  let e := (crtSquares hP hQ hR hPQ hPR hQR).toRingHom
  let f := (RingHom.fst (ZMod (P * P) × ZMod (Q * Q)) (ZMod R)).comp e
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P)).comp
        ((RingHom.fst (ZMod (P * P)) (ZMod (Q * Q))).comp f)) _) x
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q)).comp
        ((RingHom.snd (ZMod (P * P)) (ZMod (Q * Q))).comp f)) _) x
  · exact DFunLike.congr_fun (RingHom.ext_zmod
      ((RingHom.snd (ZMod (P * P) × ZMod (Q * Q)) (ZMod R)).comp e) _) x

private theorem fixed_residue_card_le {p : ℕ} [NeZero p] [NeZero (p * p)]
    (S : Finset (ZMod (p * p))) (v : ZMod p)
    (hS : ∀ x ∈ S, ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) x = v) :
    S.card ≤ p := by
  have hi : Set.InjOn (fun x => (cyclicDigits p p x).2) (↑S : Set _) := by
    intro a ha b hb hh
    apply (cyclicDigits p p).injective
    exact Prod.ext (by rw [cyclicDigits_fst, cyclicDigits_fst, hS a ha, hS b hb]) hh
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans (Fintype.card_fin p).le

private theorem product_card_le_mul_of_fiber
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (u v : ℕ) (hX : (S.image Prod.fst).card ≤ u)
    (hY : ∀ x : X, ((S.filter (fun a => a.1 = x)).image Prod.snd).card ≤ v) :
    S.card ≤ u * v := by
  have hi (x : X) :
      Set.InjOn (Prod.snd : X × Y → Y) (↑(S.filter (fun a => a.1 = x)) : Set _) := by
    intro a ha b hb hh
    exact Prod.ext (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm) hh
  calc
    S.card = ∑ x ∈ S.image Prod.fst, (S.filter (fun a => a.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image.mpr ⟨a,ha,rfl⟩)
    _ ≤ ∑ _ ∈ S.image Prod.fst, v := Finset.sum_le_sum fun x _ =>
      (Finset.card_image_of_injOn (hi x)).symm.trans_le (hY x)
    _ = (S.image Prod.fst).card * v := by simp
    _ ≤ u * v := Nat.mul_le_mul_right _ hX

private theorem square_cylinder_cap {n p q r : ℕ} [NeZero n]
    [NeZero p] [NeZero (p * p)] [NeZero q] [NeZero (q * q)]
    (hq : Nat.Prime q) (e : ZMod n ≃+* (ZMod (p * p) × ZMod (q * q)) × ZMod r)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B) (hval : ¬q ^ 2 ∣ A.card)
    (S : Finset (ZMod (p * p) × ZMod (q * q))) (z : ZMod r) (v : ZMod p)
    (hS : ∀ u ∈ S, e.symm (u, z) ∈ B)
    (hrow : ∀ u ∈ S, ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) u.1 = v) :
    S.card ≤ p * q := by
  refine product_card_le_mul_of_fiber S p q (fixed_residue_card_le _ v ?_) ?_
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact hrow u hu
  · intro x
    let d : ZMod (q * q) →+ ZMod n :=
      { toFun := fun y => e.symm ((0, y), 0)
        map_zero' := by
          change e.symm 0 = 0
          rw [map_zero]
        map_add' := fun a b => by
          rw [← map_add]
          congr 1
          simp }
    have hd : Function.Injective d := fun a b he =>
      congrArg (fun u : (ZMod (p * p) × ZMod (q * q)) × ZMod r => u.1.2)
        (e.symm.injective he)
    apply card_le_prime_in_spectral_square_coset hq A B h hval d hd (e.symm ((x, 0), z))
    intro y hy
    obtain ⟨u, hu, hüy⟩ := Finset.mem_image.mp hy
    obtain ⟨hu, hux⟩ := Finset.mem_filter.mp hu
    have heu : u = (x, y) := Prod.ext hux hüy
    change e.symm ((0, y), 0) + e.symm ((x, 0), z) ∈ B
    rw [← map_add]
    have hh : (((0, y), 0) + ((x, 0), z) :
        (ZMod (p * p) × ZMod (q * q)) × ZMod r) = (u, z) := by rw [heu]; simp
    rw [hh]
    exact hS u hu

private def layerGrid {n p q r : ℕ}
    (e : ZMod n ≃+* (ZMod (p * p) × ZMod (q * q)) × ZMod r)
    (B : Finset (ZMod n)) (z : ZMod r) :
    Finset (ZMod (p * p) × ZMod (q * q)) :=
  (B.filter (fun b => (e b).2 = z)).image (fun b => (e b).1)

private theorem mem_layerGrid {n p q r : ℕ}
    (e : ZMod n ≃+* (ZMod (p * p) × ZMod (q * q)) × ZMod r)
    (B : Finset (ZMod n)) (z : ZMod r) (u : ZMod (p * p) × ZMod (q * q)) :
    u ∈ layerGrid e B z ↔ e.symm (u, z) ∈ B := by
  constructor
  · intro hu
    obtain ⟨b,hb,hbu⟩ := Finset.mem_image.mp hu
    obtain ⟨hb,hbz⟩ := Finset.mem_filter.mp hb
    have he : e b = (u, z) := Prod.ext hbu hbz
    simpa only [← he, RingEquiv.symm_apply_apply] using hb
  · intro hu
    exact Finset.mem_image.mpr ⟨e.symm (u,z), Finset.mem_filter.mpr
      ⟨hu, by simp⟩, by simp⟩

/-- If one mixed square-square mode is nonzero, every actual singleton
layer of the spectral partner is bounded by P*Q. The order of each
forbidden difference is computed in the original cyclic group. -/
theorem layer_card_le_of_missing_double_square {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hmix : ¬cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A) (z : ZMod R) :
    (B.filter (fun b => (lowTriple P Q R b).2.2 = z)).card ≤ P * Q := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := crtSquares hP hQ hR hPQ hPR hQR
  let fP := ZMod.castHom (Nat.dvd_mul_right P P) (ZMod P)
  let fQ := ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q)
  have hlow (b : ZMod (P ^ 2 * Q ^ 2 * R)) :
      (fP (e b).1.1, fQ (e b).1.2, (e b).2) = lowTriple P Q R b :=
    crtSquares_low hP hQ hR hPQ hPR hQR b
  let S := layerGrid e B z
  have hcard : S.card = (B.filter (fun b => (lowTriple P Q R b).2.2 = z)).card := by
    unfold S layerGrid
    rw [Finset.card_image_of_injOn]
    · simp only [← hlow]
    · intro a ha b hb he
      apply e.injective
      exact Prod.ext he (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
  rw [← hcard]
  by_cases hS : S.Nonempty
  · let T := (fun v : ZMod (P * P) × ZMod (Q * Q) => (fP v.1, fQ v.2)) '' (↑S : Set _)
    have hT : T.Nonempty := Set.image_nonempty.mpr (Finset.coe_nonempty.mpr hS)
    have hpair : ∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 ∨ u.2 = v.2 := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      by_contra! hh
      let a := e.symm (u, z)
      let b := e.symm (v, z)
      have ha : a ∈ B := (mem_layerGrid e B z u).mp hu
      have hb : b ∈ B := (mem_layerGrid e B z v).mp hv
      have hla : lowTriple P Q R a = (fP u.1, fQ u.2, z) := by
        rw [← hlow, show e a = (u, z) from e.apply_symm_apply _]
      have hlb : lowTriple P Q R b = (fP v.1, fQ v.2, z) := by
        rw [← hlow, show e b = (v, z) from e.apply_symm_apply _]
      have hab : a ≠ b := by
        intro hEq
        exact hh.1 (congrArg (fun u : ZMod P × ZMod Q × ZMod R => u.1) (hla.symm.trans ((congrArg _ hEq).trans hlb)))
      have hord := double_square_order_of_low_coordinates hP hQ hR (a - b)
        (by simpa only [lowTriple_sub, hla, hlb, Prod.fst_sub] using sub_ne_zero.mpr hh.1)
        (by simpa only [lowTriple_sub, hla, hlb, Prod.snd_sub, Prod.fst_sub] using sub_ne_zero.mpr hh.2)
        (by simp only [lowTriple_sub, hla, hlb, Prod.snd_sub, sub_self])
      exact hmix (by simpa only [hord] using isSpectrum_difference_forces_cyclotomic A B h a ha b hb hab)
    rcases single_coordinate_of_intersecting T hT hpair with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact square_cylinder_cap hQ e A B h hQval S z v
        (fun u => (mem_layerGrid e B z u).mp)
        (fun u hu => hv _ ⟨u,hu,rfl⟩)
    · let σ := (RingEquiv.prodComm : (ZMod (P * P) × ZMod (Q * Q)) ≃+* (ZMod (Q * Q) × ZMod (P * P))).prodCongr
        (RingEquiv.refl (ZMod R))
      let e' := e.trans σ
      let S' := S.map (Equiv.prodComm (ZMod (P * P)) (ZMod (Q * Q))).toEmbedding
      have hb := square_cylinder_cap hP e' A B h hPval S' z v (by
        intro u hu
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
        exact (mem_layerGrid e B z a).mp ha) (by
        intro u hu
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
        exact hv _ ⟨a,ha,rfl⟩)
      simpa only [S', Finset.card_map, mul_comm Q P] using hb
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- A missing square-square mixed mode bounds the total spectral size
by P*Q*R. Uniform singleton layers are not needed. -/
theorem card_le_of_missing_double_square {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hmix : ¬cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A) :
    A.card ≤ P * Q * R := by
  classical
  let : NeZero R := ⟨hR.ne_zero⟩
  calc
    A.card = B.card := h.1.symm
    _ = ∑ z : ZMod R, (B.filter (fun b => (lowTriple P Q R b).2.2 = z)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : ZMod R, P * Q := Finset.sum_le_sum fun z _ =>
      layer_card_le_of_missing_double_square hP hQ hR hPQ hPR hQR A B h hPval hQval hmix z
    _ = P * Q * R := by simp [ZMod.card, mul_comm]

/-- Above the balanced size and below both square-prime valuations,
both square-square mixed modes vanish. -/
theorem both_double_square_modes_of_large_card {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card) :
    (cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B) := by
  classical
  constructor
  · by_contra hmix
    exact hlarge.not_ge
      (card_le_of_missing_double_square hP hQ hR hPQ hPR hQR A B h hPval hQval hmix)
  · by_contra hmix
    exact hlarge.not_ge (h.1 ▸ card_le_of_missing_double_square hP hQ hR hPQ hPR hQR
      B A (isSpectrum_swap h) (h.1.symm ▸ hPval) (h.1.symm ▸ hQval) hmix)

/-- A missing pure low order in one member forces the opposite member
to be closed under the other prime step once both top modes of that
opposite member vanish. This uses the actual indicator rectangle. -/
theorem prime_step_periodic_of_missing_low_mode {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hmix : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B)
    (htop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B) :
    let n := P ^ 2 * Q ^ 2 * R
    let s : ZMod n := (n / P : ℕ)
    let t : ZMod n := (n / Q : ℕ)
    ((¬cyclotomic P ℤ ∣ maskPolynomial A) → ∀ b ∈ B, b + t ∈ B) ∧
      ((¬cyclotomic Q ℤ ∣ maskPolynomial A) → ∀ b ∈ B, b + s ∈ B) := by
  dsimp only
  let n := P ^ 2 * Q ^ 2 * R
  let s : ZMod n := (n / P : ℕ)
  let t : ZMod n := (n / Q : ℕ)
  have hp : P ∣ n := dvd_trans (dvd_pow_self P (by decide))
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
  have hq : Q ∣ n := dvd_trans (dvd_pow_self Q (by decide))
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
  have hso : addOrderOf s = P := addOrderOf_cast_cofactor hp
  have hto : addOrderOf t = Q := addOrderOf_cast_cofactor hq
  have hs : P • s = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hso])
  have ht : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hto])
  have hr := mask_two_top_orders_imply_rectangle hP hQ hR B hmix htop s t hs ht
  have forbid (b x : ZMod n) (hb : b ∈ B) (d : ℕ)
      (hd : d ≠ 1) (ho : addOrderOf x = d)
      (hz : ¬cyclotomic d ℤ ∣ maskPolynomial A) : b + x ∉ B := by
    intro hbx
    have hne : b + x ≠ b := by
      intro he
      have hx := add_left_cancel (he.trans (add_zero b).symm)
      rw [hx, addOrderOf_zero] at ho
      exact hd ho.symm
    apply hz
    simpa only [add_sub_cancel_left, ho] using
      isSpectrum_difference_forces_cyclotomic A B h (b + x) hbx b hb hne
  constructor
  · intro hlow b hb
    have hr' := hr b
    rw [add_right_comm b s t, add_comm (indicator B (b + s))] at hr'
    exact member_shift_of_binary_rectangle_forbidden_opposite B b t s hb
      (forbid b s hb P hP.ne_one hso hlow) hr'
  · intro hlow b hb
    exact member_shift_of_binary_rectangle_forbidden_opposite B b s t hb
      (forbid b t hb Q hQ.ne_one hto hlow) (hr b)

/-- Each actual point belongs to a complete line in one of the squared
prime directions. Here arbitrary torsion steps give the full line, not
just a neighboring point. -/
theorem pure_torsion_line_through_point_of_two_top_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hmix : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (htop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (a : ZMod (P ^ 2 * Q ^ 2 * R)) (ha : a ∈ A) :
    (∀ s : ZMod (P ^ 2 * Q ^ 2 * R), P • s = 0 → a + s ∈ A) ∨
      (∀ t : ZMod (P ^ 2 * Q ^ 2 * R), Q • t = 0 → a + t ∈ A) := by
  classical
  by_cases hs : ∀ s : ZMod (P ^ 2 * Q ^ 2 * R), P • s = 0 → a + s ∈ A
  · exact Or.inl hs
  · right
    push Not at hs
    obtain ⟨s,hso,hsno⟩ := hs
    intro t ht
    have hr := mask_two_top_orders_imply_rectangle hP hQ hR A hmix htop s t hso ht a
    rw [add_right_comm a s t, add_comm (indicator A (a + s))] at hr
    exact member_shift_of_binary_rectangle_forbidden_opposite A a t s ha hsno hr

/-- The large-cardinality both-top-zero branch reduces to either a genuine
prime period or all four squared-prime low modes vanishing. -/
theorem both_top_zero_large_card_periodic_or_low_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card)
    (htopA : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (htopB : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B) :
    let n := P ^ 2 * Q ^ 2 * R
    let s : ZMod n := (n / P : ℕ)
    let t : ZMod n := (n / Q : ℕ)
    (∀ a ∈ A, a + s ∈ A) ∨ (∀ a ∈ A, a + t ∈ A) ∨
      (∀ b ∈ B, b + s ∈ B) ∨ (∀ b ∈ B, b + t ∈ B) ∨
      (cyclotomic P ℤ ∣ maskPolynomial A) ∧ (cyclotomic Q ℤ ∣ maskPolynomial A) ∧
        (cyclotomic P ℤ ∣ maskPolynomial B) ∧ (cyclotomic Q ℤ ∣ maskPolynomial B) := by
  classical
  dsimp only
  obtain ⟨hmixA,hmixB⟩ := both_double_square_modes_of_large_card
    hP hQ hR hPQ hPR hQR A B h hPval hQval hlarge
  obtain ⟨hBt,hBs⟩ := prime_step_periodic_of_missing_low_mode hP hQ hR A B h hmixB htopB
  obtain ⟨hAt,hAs⟩ := prime_step_periodic_of_missing_low_mode hP hQ hR B A (isSpectrum_swap h)
    hmixA htopA
  by_cases hAp : cyclotomic P ℤ ∣ maskPolynomial A
  · by_cases hAq : cyclotomic Q ℤ ∣ maskPolynomial A
    · by_cases hBp : cyclotomic P ℤ ∣ maskPolynomial B
      · by_cases hBq : cyclotomic Q ℤ ∣ maskPolynomial B
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hAp,hAq,hBp,hBq⟩)))
        · exact Or.inl (hAs hBq)
      · exact Or.inr (Or.inl (hAt hBp))
    · exact Or.inr (Or.inr (Or.inl (hBs hAq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hBt hAp))))

end FugledeP2Q2R
