module

public import EvenSquaredCheckerboard
public import PrimeEquidistribution
public import TopOrderReduction
public import CyclicDigits

/-! Actual line counts in the balanced even-square lone-top geometry. -/

@[expose] public section

open Polynomial Fuglede.Zp2q2r
open scoped BigOperators ZMod

namespace FugledeP2Q2R

private theorem crt_natCast {Q R : ℕ} (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R) (n : ℕ) :
    evenSquareCRTEq hQ hR hQ2 hR2 hQR (n : ZMod (2 ^ 2 * Q ^ 2 * R)) =
      (((n : ZMod 4), (n : ZMod (Q * Q))), (n : ZMod R)) := by
  have hc : (2 ^ 2).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have hd : (2 ^ 2 * (Q * Q)).Coprime R := by
    simpa only [pow_two] using
      (((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2).mul_left
        (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2)
  let g : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+* EvenSquareCRT Q R :=
    (ZMod.ringEquivCongr (show 2 ^ 2 * Q ^ 2 * R = 4 * (Q * Q) * R by ring)).trans
      ((ZMod.chineseRemainder hd).trans ((ZMod.chineseRemainder hc).prodCongr
        (RingEquiv.refl (ZMod R))))
  change g (n : ZMod (2 ^ 2 * Q ^ 2 * R)) = (n : EvenSquareCRT Q R)
  exact map_natCast g n

private theorem crt_lowTriple {Q R : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (a : ZMod (2 ^ 2 * Q ^ 2 * R)) :
    let c := evenSquareCRTEq hQ hR hQ2 hR2 hQR a
    lowTriple 2 Q R a = (evenParity c.1.1, qLow Q c.1.2, c.2) := by
  dsimp only
  rw [← ZMod.natCast_zmod_val a, crt_natCast]
  simp only [lowTriple, evenParity, qLow, map_natCast]

private theorem card_qLow_fiber {Q : ℕ} [NeZero Q] [NeZero (Q * Q)] (v : ZMod Q) :
    (Finset.univ.filter fun y : ZMod (Q * Q) => qLow Q y = v).card = Q := by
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

private theorem force_crt_pair {Q R : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (k : ℕ) (hk : k ≠ 1) {a b : EvenSquareCRT Q R}
    (ha : e.symm a ∈ B) (hb : e.symm b ∈ B)
    (ho : addOrderOf (a - b) = k) :
    cyclotomic k ℤ ∣ maskPolynomial A := by
  have ho' : addOrderOf (e.symm a - e.symm b) = k := by
    rw [← map_sub, AddEquiv.addOrderOf_eq, ho]
  have hne : e.symm a ≠ e.symm b := by
    intro he
    rw [he, sub_self, addOrderOf_zero] at ho'
    exact hk ho'.symm
  simpa only [ho'] using isSpectrum_difference_forces_cyclotomic A B h _ ha _ hb hne

private theorem parity_unique_other (u a b : ZMod 2) : a ≠ u → b ≠ u → a = b := by decide +revert

private theorem parity_eq_iff (a b : ZMod 4) :
    evenParity a = evenParity b ↔ a = b ∨ a = b + 2 := by decide +revert

/-- Given points on both arms of the cross, all noncentral cells lie at
one actual singleton coordinate, and any such occupied cell is exactly
one full Q-line. -/
theorem even_square_checkerboard_arms_are_full_Q_lines {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (u : ZMod 2) (v : ZMod Q)
    (hcover : ∀ z : ZMod R, ∃ (x : ZMod 4) (y : ZMod (Q * Q)),
      evenParity x = u ∧ qLow Q y = v ∧
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B)
    (hopp : ∃ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ∧ evenParity x ≠ u)
    (haway : ∃ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ∧ qLow Q y ≠ v) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    ∃ (z₀ : ZMod R) (x₀ : ZMod 4), evenParity x₀ ≠ u ∧
      (∀ x y z, evenParity x ≠ u → (e.symm ((x,y),z) ∈ B ↔
        x = x₀ ∧ qLow Q y = v ∧ z = z₀)) ∧
      (∀ x y z, qLow Q y ≠ v → e.symm ((x,y),z) ∈ B →
        evenParity x = u ∧ z = z₀ ∧
        ∀ (a : ZMod 4) (b : ZMod (Q * Q)) (c : ZMod R), qLow Q b = qLow Q y →
          (e.symm ((a,b),c) ∈ B ↔ a = x ∧ c = z₀)) := by
  classical
  dsimp only
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let M (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R) := e.symm ((x,y),z) ∈ B
  have hcompare {x x' : ZMod 4} {y y' : ZMod (Q * Q)} {z z' : ZMod R}
      (ha : M x y z) (hb : M x' y' z') :
      evenParity x = evenParity x' ∨ qLow Q y = qLow Q y' ∨ z = z' := by
    have ht := lowTriple_agree_of_missing_top Nat.prime_two hQ hR A B h hTopA _ ha _ hb
    simpa only [crt_lowTriple hQ hR hQ2 hR2 hQR, e, AddEquiv.apply_symm_apply,
      Prod.fst, Prod.snd] using ht
  have haxis {x y z} (hm : M x y z) : evenParity x = u ∨ qLow Q y = v := by
    obtain ⟨a,b,ha,hb,hm'⟩ := hcover (z+1)
    rcases hcompare hm hm' with hx | hy | hz
    · exact Or.inl (hx.trans ha)
    · exact Or.inr (hy.trans hb)
    · let : NeZero R := ⟨hR.ne_zero⟩
      let : Fact (1 < R) := ⟨hR.one_lt⟩
      exact (one_ne_zero (add_left_cancel (hz.symm.trans (add_zero z).symm))).elim
  obtain ⟨x₁,y₁,z₁,hm₁,hx₁⟩ := hopp
  obtain ⟨x₂,y₂,z₂,hm₂,hy₂⟩ := haway
  have hy₁ := (haxis hm₁).resolve_left hx₁
  have hx₂ := (haxis hm₂).resolve_right hy₂
  have hshared {x y z a b c} (hm : M x y z) (hn : M a b c)
      (hx : evenParity x ≠ u) (hb : qLow Q b ≠ v) : z = c :=
    ((hcompare hm hn).resolve_left (fun hh => hx (hh.trans ((haxis hn).resolve_right hb)))).resolve_left
      (fun hh => hb (hh.symm.trans ((haxis hm).resolve_left hx)))
  have hz₁₂ := hshared hm₁ hm₂ hx₁ hy₂
  have hforbid {x y z} (ha : M (x+2) y z) (hb : M x y z) : False := by
    apply hA2
    apply force_crt_pair e A B h 2 (by decide) ha hb
    simp only [Prod.mk_sub_mk, Prod.addOrderOf,
      sub_self, addOrderOf_zero, Nat.lcm_one_right]
    rw [add_sub_cancel_left]
    change addOrderOf (↑(2 : ℕ) : ZMod 4) = 2
    rw [ZMod.addOrderOf_coe _ (by decide : 4 ≠ 0)]
    decide
  have hcOpp {x y z} (hx : evenParity x ≠ u) (hmem : M x y z) : z = z₁ :=
    (hshared hmem hm₂ hx hy₂).trans hz₁₂.symm
  have hlineOpp : ∀ y, qLow Q y = v → M x₁ y z₁ := by
    intro y hv
    exact even_square_singleton_cell_full_Q_line hQ hR e A B h hTopB hA2 hm₁
      (fun a b c ha _ hm => hcOpp (fun he => hx₁ (ha.symm.trans he)) hm) y (hv.trans hy₁.symm)
  refine ⟨z₁,x₁,hx₁,?_,?_⟩
  · intro x y z hx
    constructor
    · intro hm
      have hy := (haxis hm).resolve_left hx
      have hz := hcOpp hx hm
      subst z
      have he := parity_unique_other _ _ _ hx hx₁
      rcases (parity_eq_iff x x₁).mp he with rfl | rfl
      · exact ⟨rfl,hy,rfl⟩
      · exact (hforbid hm (hlineOpp y hy)).elim
    · rintro ⟨rfl,hy,rfl⟩
      exact hlineOpp y hy
  · intro x y z hy hm
    have hx := (haxis hm).resolve_right hy
    have hz := (hshared hm₁ hm hx₁ hy).symm
    subst z
    have hline : ∀ b, qLow Q b = qLow Q y → M x b z₁ :=
      even_square_singleton_cell_full_Q_line hQ hR e A B h hTopB hA2 hm
        (fun _ b _ _ hb heen => (hshared hm₁ heen hx₁ (fun hv => hy (hb.symm.trans hv))).symm)
    refine ⟨hx,rfl,?_⟩
    intro a b c hb
    constructor
    · intro hm'
      have hb' : qLow Q b ≠ v := fun hv => hy (hb.symm.trans hv)
      have ha := (haxis hm').resolve_right hb'
      have hc := (hshared hm₁ hm' hx₁ hb').symm
      subst c
      rcases (parity_eq_iff a x).mp (ha.trans hx.symm) with rfl | rfl
      · exact ⟨rfl,rfl⟩
      · exact (hforbid hm' (hline b hb)).elim
    · rintro ⟨rfl,rfl⟩
      exact hline b hb


private theorem crt_qCast {Q R d : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (hd : d ∣ 2 ^ 2 * Q ^ 2 * R) (hq : d ∣ Q * Q) (a : ZMod (2 ^ 2 * Q ^ 2 * R)) :
    ZMod.castHom hd (ZMod d) a =
      ZMod.castHom hq (ZMod d) (evenSquareCRTEq hQ hR hQ2 hR2 hQR a).1.2 := by
  rw [← ZMod.natCast_zmod_val a, crt_natCast]
  simp only [map_natCast]

/-- An actual occupied noncentral residue in a lone-top cross has mass
exactly Q, not a weighted count. Consequently its pure low-Q mode is
nonzero at balanced size. -/
theorem even_square_balanced_noncentral_residue_nonzero {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)] (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (hsize : B.card = 2 * Q * R)
    (v : ZMod Q) (x : ZMod 4) (z : ZMod R)
    (hline : ∀ y, qLow Q y = v →
      ∀ (a : ZMod 4) (c : ZMod R),
        ((evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((a,y),c) ∈ B ↔ a = x ∧ c = z)) :
    residueCount (show Q ∣ 2 ^ 2 * Q ^ 2 * R from ⟨4 * Q * R, by ring⟩) B v = Q ∧
      ¬ cyclotomic Q ℤ ∣ maskPolynomial B := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let f (y : ZMod (Q * Q)) := e.symm ((x,y),z)
  let hd : Q ∣ 2 ^ 2 * Q ^ 2 * R := ⟨4 * Q * R, by ring⟩
  have hinj : Function.Injective f := by
    intro a b he
    exact congrArg (fun c : EvenSquareCRT Q R => c.1.2) (e.symm.injective he)
  have hS : B.filter (fun a => ZMod.castHom hd (ZMod Q) a = v) =
      (Finset.univ.filter (fun y => qLow Q y = v)).image f := by
    ext a
    rw [Finset.mem_filter, Finset.mem_image]
    have hf := crt_qCast hQ hR hQ2 hR2 hQR hd (Nat.dvd_mul_right Q Q) a
    change ZMod.castHom hd (ZMod Q) a = qLow Q (e a).1.2 at hf
    rw [hf]
    constructor
    · rintro ⟨ha,hq⟩
      refine ⟨(e a).1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, ?_⟩
      have hmem : e.symm (e a) ∈ B := by simpa only [AddEquiv.symm_apply_apply] using ha
      have hh := (hline _ hq (e a).1.1 (e a).2).mp hmem
      change e.symm ((x, (e a).1.2),z) = a
      rw [← hh.1, ← hh.2]
      exact e.symm_apply_apply a
    · rintro ⟨b,hb,rfl⟩
      have hv := (Finset.mem_filter.mp hb).2
      exact ⟨(hline b hv x z).mpr ⟨rfl,rfl⟩,
        by simpa only [f, AddEquiv.apply_symm_apply] using hv⟩
  have hcount : residueCount hd B v = Q := by
    rw [residueCount, hS, Finset.card_image_of_injective _ hinj, card_qLow_fiber]
  refine ⟨hcount, ?_⟩
  intro hz
  have hEq := card_eq_prime_mul_residueCount hQ B hd hz v
  rw [hsize, hcount, show 2 * Q * R = Q * (2 * R) by ring] at hEq
  have htwo := Nat.eq_of_mul_eq_mul_left hQ.pos hEq
  have hdvd : 2 ∣ Q := ⟨R, htwo.symm⟩
  exact hQ2 (((Nat.dvd_prime hQ).mp hdvd).resolve_left (by decide)).symm

/-- If both Q-power modes of the spectrum vanish, deleting Q² from
the primal side is injective. Balanced size exceeds the target's size. -/
theorem even_square_balanced_square_mode_zero {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)] (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hsize : A.card = 2 * Q * R) (hBQ : ¬ cyclotomic Q ℤ ∣ maskPolynomial B) :
    cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial B := by
  classical
  by_contra hBQ2
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let f (a : ZMod (2 ^ 2 * Q ^ 2 * R)) := ((e a).1.1,(e a).2)
  have hinj : Set.InjOn f (↑A : Set _) := by
    intro a ha b hb he
    have hx : (e a).1.1 = (e b).1.1 := congrArg (fun p : ZMod 4 × ZMod R => p.1) he
    have hz : (e a).2 = (e b).2 := congrArg (fun p : ZMod 4 × ZMod R => p.2) he
    by_contra hne
    have hy : (e a).1.2 ≠ (e b).1.2 := by
      intro hy
      exact hne (e.injective (Prod.ext (Prod.ext hx hy) hz))
    let : NeZero Q := ⟨hQ.ne_zero⟩
    let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
    have ho : addOrderOf (e a - e b) = addOrderOf ((e a).1.2 - (e b).1.2) := by
      simp only [Prod.addOrderOf, Prod.fst_sub, Prod.snd_sub, hx, hz, sub_self, addOrderOf_zero,
        Nat.lcm_one_left, Nat.lcm_one_right]
    have hf := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h) a ha b hb hne
    rw [← AddEquiv.addOrderOf_eq e, map_sub, ho] at hf
    rcases primeSquare_order_ne_zero hQ (sub_ne_zero.mpr hy) with hh | hh
    · exact hBQ (by simpa only [hh] using hf)
    · exact hBQ2 (by simpa only [hh] using hf)
  let : NeZero R := ⟨hR.ne_zero⟩
  have hcap : A.card ≤ 4 * R := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans (by simp [Fintype.card_prod, ZMod.card])
  have hq : 2 < Q := by have := hQ.two_le; omega
  have hbig : 4 * R < 2 * Q * R :=
    Nat.mul_lt_mul_of_pos_right (by omega) hR.pos
  exact (not_lt_of_ge (hsize ▸ hcap)) hbig


private theorem balanced_residue_dft {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (B : Finset (ZMod (m * k))) (b : ZMod m) :
    𝓕 (fun x : ZMod m => (residueCount (Nat.dvd_mul_right m k) B x : ℂ)) b =
      ∑ a ∈ B, character (m * k) a (scaledPoint m k (-b)) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  rw [dft_eq_sum_character]
  have hh (a : ZMod (m * k)) :
      character (m * k) a (scaledPoint m k (-b)) = character m (f a) (-b) := by
    calc
      _ = character (m * k) (scaledPoint m k (-b)) a := by simp only [character_eq_stdAddChar,mul_comm]
      _ = character m (-b) (f a) := character_scaledPoint (-b) a
      _ = _ := by simp only [character_eq_stdAddChar,mul_comm]
  simp only [hh]
  rw [← Finset.sum_fiberwise B f (fun a => character m (f a) (-b))]
  apply Finset.sum_congr rfl
  intro x _
  change character m x (-b) * ↑(B.filter (fun a => f a = x)).card =
    ∑ a ∈ B.filter (fun a => f a = x), character m (f a) (-b)
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

/-- A pure Q² zero makes the unsigned Q² marginal constant within each
low-Q residue. The weights are actual counts, not signed counts. -/
theorem square_mode_uniform_high_residueCount {n Q : ℕ} [NeZero n] [NeZero Q] [NeZero (Q * Q)]
    (hQ : Nat.Prime Q) (B : Finset (ZMod n)) (hd : Q * Q ∣ n)
    (hmode : cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial B) (a b : ZMod (Q * Q))
    (hab : qLow Q a = qLow Q b) : residueCount hd B a = residueCount hd B b := by
  obtain ⟨k,hk⟩ := hd
  subst n
  let : NeZero k := ⟨fun hz => (NeZero.ne ((Q * Q) * k)) (by simp [hz])⟩
  let F : ZMod (Q * Q) → ℂ := fun x => residueCount (Nat.dvd_mul_right (Q * Q) k) B x
  have hper : ∀ x, F (x + (a - b)) = F x := by
    apply (periodic_iff_fourier_support F (a-b)).mpr
    intro w hw
    have hkill : Q • w = 0 := by
      by_cases hzero : w = 0
      · simp [hzero]
      · rcases primeSquare_order_ne_zero hQ (x := w) hzero with h | h
        · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])
        · exfalso
          apply hw
          change 𝓕 (fun x : ZMod (Q * Q) => (residueCount (Nat.dvd_mul_right (Q * Q) k) B x : ℂ)) w = 0
          rw [balanced_residue_dft, spectral_sum_zero_iff_cyclotomic_order,
            scaledPoint_addOrder, addOrderOf_neg, h]
          exact hmode
    have hz : qLow Q (a-b) = 0 := by rw [map_sub, hab, sub_self]
    have htc : ((a-b).val : ZMod Q) = 0 := by
      rw [← map_natCast (qLow Q), ZMod.natCast_zmod_val]
      exact hz
    obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp htc
    have ht : (↑(Q*j) : ZMod (Q * Q)) = a-b := by rw [← hj, ZMod.natCast_zmod_val]
    have hp : (Q : ZMod (Q * Q)) * w = 0 := by simpa only [nsmul_eq_mul] using hkill
    rw [character_eq_stdAddChar, ← ht, Nat.cast_mul,
      show (Q : ZMod (Q * Q)) * j * w = (Q : ZMod (Q * Q)) * w * j by ac_rfl,
      hp, zero_mul, AddChar.map_zero_eq_one]
  have heq := hper b
  rw [show b + (a-b) = a by abel] at heq
  exact Nat.cast_injective (R := ℂ) heq

end FugledeP2Q2R
