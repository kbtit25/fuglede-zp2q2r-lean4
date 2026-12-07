module

public import EvenSquaredBalanced

/-! Exact checkerboards in the balanced lone-top even-square case. -/

@[expose] public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private theorem closure_parity_add_two (x : ZMod 4) : evenParity (x + 2) = evenParity x := by
  decide +revert

private theorem residueCount_qsq_crt {Q R : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (y : ZMod (Q * Q))
    (S : Finset (ZMod 4 × ZMod R))
    (hS : ∀ x z, (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ↔ (x,z) ∈ S) :
    residueCount (show Q*Q ∣ 2 ^ 2 * Q ^ 2 * R from ⟨4*R, by ring⟩) B y = S.card := by
  classical
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let hd : Q*Q ∣ 2 ^ 2 * Q ^ 2 * R := ⟨4*R, by ring⟩
  have hcast (a : ZMod (2 ^ 2 * Q ^ 2 * R)) :
      ZMod.castHom hd (ZMod (Q * Q)) a = (e a).1.2 := by
    have hc : (2 ^ 2).Coprime (Q * Q) := by
      simpa only [pow_two] using Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
    have hd' : (2 ^ 2 * (Q * Q)).Coprime R := by
      simpa only [pow_two] using
        (((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2).mul_left
          (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2)
    let g : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+* EvenSquareCRT Q R :=
      (ZMod.ringEquivCongr (show 2 ^ 2 * Q ^ 2 * R = 4 * (Q * Q) * R by ring)).trans
        ((ZMod.chineseRemainder hd').trans ((ZMod.chineseRemainder hc).prodCongr
          (RingEquiv.refl (ZMod R))))
    change ZMod.castHom hd (ZMod (Q * Q)) a = (g a).1.2
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
    rfl
  let f (xz : ZMod 4 × ZMod R) := e.symm ((xz.1,y),xz.2)
  have hinj : Function.Injective f := by
    intro a b he
    have hh := e.symm.injective he
    exact Prod.ext (congrArg (fun c : EvenSquareCRT Q R => c.1.1) hh)
      (congrArg (fun c : EvenSquareCRT Q R => c.2) hh)
  have heq : B.filter (fun a => ZMod.castHom hd (ZMod (Q*Q)) a = y) = S.image f := by
    ext a
    rw [Finset.mem_filter, Finset.mem_image, hcast]
    constructor
    · rintro ⟨ha,hy⟩
      change (e a).1.2 = y at hy
      refine ⟨((e a).1.1,(e a).2), ?_, ?_⟩
      · apply (hS _ _).mp
        rw [← hy]
        change e.symm (e a) ∈ B
        simpa only [AddEquiv.symm_apply_apply] using ha
      · change e.symm (((e a).1.1,y),(e a).2) = a
        rw [← hy]
        exact e.symm_apply_apply a
    · rintro ⟨⟨x,z⟩,hx,rfl⟩
      exact ⟨(hS _ _).mpr hx, by simp only [f, AddEquiv.apply_symm_apply]⟩
  rw [residueCount, heq, Finset.card_image_of_injective _ hinj]

private theorem count_disjoint_parity_line {Q R : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (y : ZMod (Q * Q))
    (x a : ZMod 4) (z₀ : ZMod R) (S : Finset (ZMod R)) (hxa : x ≠ a)
    (hS : ∀ b z, (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((b,y),z) ∈ B ↔
      (b = x ∧ z ∈ S) ∨ (b = a ∧ z = z₀)) :
    residueCount (show Q*Q ∣ 2 ^ 2 * Q ^ 2 * R from ⟨4*R, by ring⟩) B y = S.card + 1 := by
  classical
  let U := insert (a,z₀) ({x} ×ˢ S : Finset (ZMod 4 × ZMod R))
  have hU : ∀ b z, (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((b,y),z) ∈ B ↔ (b,z) ∈ U := by
    intro b z
    simpa only [U, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq, or_comm]
      using hS b z
  rw [residueCount_qsq_crt hQ hR hQ2 hR2 hQR B y U hU]
  have hn : (a,z₀) ∉ ({x} ×ˢ S : Finset (ZMod 4 × ZMod R)) := by
    simp [hxa]
  rw [Finset.card_insert_of_notMem hn, Finset.card_product, Finset.card_singleton, one_mul]

/-- A balanced genuine lone-top pair with an exact checkerboard is confined
to a single low parity or a single low-Q residue on its top-zero side.
The high-Q marginal includes every point on the opposite parity; its
uniform unit contribution cannot cancel the odd-R checkerboard counts. -/
theorem lone_top_even_square_checkerboard_balanced {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * Q * R)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (x₀ : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q * Q))) (Z : Finset (ZMod R))
    (hY : ∃ y ∈ Y, qLow Q y = v) (hYc : ∃ y ∉ Y, qLow Q y = v)
    (hboard : ∀ x y z, evenParity x = evenParity x₀ → qLow Q y = v →
      ((evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ↔
        (x = x₀ ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = x₀+2 ∧ y ∉ Y ∧ z ∉ Z))) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    (∀ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      e.symm ((x,y),z) ∈ B → evenParity x = evenParity x₀) ∨
    (∀ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      e.symm ((x,y),z) ∈ B → qLow Q y = v) := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let M (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R) := e.symm ((x,y),z) ∈ B
  have hboard' : ∀ x y z, evenParity x = evenParity x₀ → qLow Q y = v →
      (M x y z ↔ (x = x₀ ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = x₀+2 ∧ y ∉ Y ∧ z ∉ Z)) := hboard
  obtain ⟨y₁, hy₁, hv₁⟩ := hY
  obtain ⟨y₂, hy₂, hv₂⟩ := hYc
  have hcover z : ∃ x y, evenParity x = evenParity x₀ ∧ qLow Q y = v ∧ M x y z := by
    by_cases hz : z ∈ Z
    · exact ⟨x₀,y₁,rfl,hv₁,(hboard' _ _ _ rfl hv₁).mpr (Or.inl ⟨rfl,hy₁,hz⟩)⟩
    · exact ⟨x₀+2,y₂,closure_parity_add_two _,hv₂,
        (hboard' _ _ _ (closure_parity_add_two _) hv₂).mpr (Or.inr ⟨rfl,hy₂,hz⟩)⟩
  dsimp only
  change (∀ x y z, M x y z → _ ) ∨ (∀ x y z, M x y z → _ )
  by_contra! hnone
  obtain ⟨z₀,a,ha,hopp,haway⟩ := even_square_checkerboard_arms_are_full_Q_lines
    hQ hR hQ2 hR2 hQR A B h hTopA hTopB hA2 (evenParity x₀) v hcover hnone.1 hnone.2
  obtain ⟨b,y,z,hm,hv⟩ := hnone.2
  have hsB : B.card = 2 * Q * R := by
    exact h.1.trans hsize
  have hLow := (even_square_balanced_noncentral_residue_nonzero hQ hR hQ2 hR2 hQR B hsB
    (qLow Q y) b z₀ fun y' hy' b' z' => (haway b y z hv hm).2.2 b' y' z' hy').2
  have hsq := even_square_balanced_square_mode_zero hQ hR hQ2 hR2 hQR A B h hsize hLow
  let d : Q * Q ∣ 2 ^ 2 * Q ^ 2 * R := ⟨4 * R, by ring⟩
  have hcount := square_mode_uniform_high_residueCount hQ B d hsq y₁ y₂ (hv₁.trans hv₂.symm)
  have hC₁ : residueCount d B y₁ = Z.card + 1 := by
    apply count_disjoint_parity_line hQ hR hQ2 hR2 hQR B y₁ x₀ a z₀ Z
      (fun h => ha (congrArg evenParity h.symm))
    intro b z
    by_cases hb : evenParity b = evenParity x₀
    · have hb' : b ≠ a := fun h => ha ((congrArg evenParity h).symm.trans hb)
      simpa only [hy₁, and_true, true_and, hb', false_and, or_false, not_true_eq_false,
        and_false] using hboard' b y₁ z hb hv₁
    · have hb' : b ≠ x₀ := fun h => hb (congrArg evenParity h)
      simpa only [hv₁, hb', false_and, false_or, true_and] using hopp b y₁ z hb
  have hC₂ : residueCount d B y₂ = ((Finset.univ : Finset (ZMod R)) \ Z).card + 1 := by
    apply count_disjoint_parity_line hQ hR hQ2 hR2 hQR B y₂ (x₀+2) a z₀ _
      (fun h => ha ((congrArg evenParity h).symm.trans (closure_parity_add_two _)))
    intro b z
    by_cases hb : evenParity b = evenParity x₀
    · have hb' : b ≠ a := fun h => ha ((congrArg evenParity h).symm.trans hb)
      simpa only [hy₂, and_true, true_and, hb', false_and, or_false, and_false,
        false_or, not_false_eq_true, Finset.mem_sdiff, Finset.mem_univ] using hboard' b y₂ z hb hv₂
    · have hb' : b ≠ x₀ + 2 := fun h => hb ((congrArg evenParity h).trans (closure_parity_add_two _))
      simpa only [hv₂, hb', false_and, false_or, true_and] using hopp b y₂ z hb
  rw [hC₁, hC₂, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card] at hcount
  have hc : Z.card ≤ R := (Finset.card_le_univ _).trans_eq (ZMod.card R)
  have hOdd := hR.odd_of_ne_two hR2
  obtain ⟨k,hk⟩ := hOdd
  omega

end FugledeP2Q2R

#print axioms FugledeP2Q2R.lone_top_even_square_checkerboard_balanced
