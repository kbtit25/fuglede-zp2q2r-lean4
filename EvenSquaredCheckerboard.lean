module

public import EvenDivisor
public import SpectrumDigits

/-! A lone primitive nonzero mode at the even square coordinate.
Only the board's projection onto every singleton residue is needed
for the odd-cardinality obstruction. -/

@[expose] public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

abbrev EvenSquareCRT (Q R : ℕ) := (ZMod 4 × ZMod (Q * Q)) × ZMod R

/-- The actual Chinese-remainder coordinate map at the even square. -/
noncomputable def evenSquareCRTEq {Q R : ℕ} (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R) :
    ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R := by
  have hc : (2 ^ 2).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have hd : (2 ^ 2 * (Q * Q)).Coprime R := by
    simpa only [pow_two] using
      (((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2).mul_left
        (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2)
  exact ((ZMod.ringEquivCongr (show 2 ^ 2 * Q ^ 2 * R = 4 * (Q * Q) * R by ring)).trans
    ((ZMod.chineseRemainder hd).trans ((ZMod.chineseRemainder hc).prodCongr
      (RingEquiv.refl (ZMod R))))).toAddEquiv

def evenParity : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide) (ZMod 2)

def qLow (Q : ℕ) : ZMod (Q * Q) →+* ZMod Q :=
  ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q)

private theorem parity_add_two (x : ZMod 4) : evenParity (x + 2) = evenParity x := by
  decide +revert

private theorem parity_diff_order (x y : ZMod 4) :
    evenParity x ≠ evenParity y → addOrderOf (x - y) = 4 := by
  intro h
  have hm : (x - y).val = 1 ∨ (x - y).val = 3 := by
    revert h
    decide +revert
  conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
  rw [ZMod.addOrderOf_coe _ (by decide : 4 ≠ 0)]
  rcases hm with hm | hm <;> rw [hm] <;> decide

private theorem two_diff_order (x : ZMod 4) : addOrderOf (x + 2 - x) = 2 := by
  rw [add_sub_cancel_left]
  change addOrderOf (↑(2 : ℕ) : ZMod 4) = 2
  rw [ZMod.addOrderOf_coe _ (by decide : 4 ≠ 0)]
  decide

private theorem prime_diff_order {r : ℕ} (hr : Nat.Prime r) {x y : ZMod r} (h : x ≠ y) :
    addOrderOf (x - y) = r := by
  have hd : addOrderOf (x - y) ∣ r := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact ((Nat.dvd_prime hr).mp hd).resolve_left
    (fun hh => h (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hh)))

private theorem order_of_crt_sub {Q R : ℕ}
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    (x x' : ZMod 4) (y y' : ZMod (Q * Q)) (z z' : ZMod R) :
    addOrderOf (e.symm ((x,y),z) - e.symm ((x',y'),z')) =
      Nat.lcm (Nat.lcm (addOrderOf (x - x')) (addOrderOf (y - y')))
        (addOrderOf (z - z')) := by
  rw [← map_sub, AddEquiv.addOrderOf_eq, Prod.addOrderOf, Prod.addOrderOf]
  rfl

private theorem top_diff_in_crt {Q R : ℕ}
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    {x x' : ZMod 4} {y y' : ZMod (Q * Q)} {z z' : ZMod R}
    (hx : evenParity x ≠ evenParity x') (hy : qLow Q y ≠ qLow Q y') (hz : z ≠ z') :
    addOrderOf (e.symm ((x,y),z) - e.symm ((x',y'),z')) = 2 ^ 2 * Q ^ 2 * R := by
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  have hoQ : addOrderOf (y-y') = Q ^ 2 := by
    have hne : y ≠ y' := fun hh => hy (congrArg (qLow Q) hh)
    rcases primeSquare_order_ne_zero hQ (sub_ne_zero.mpr hne) with h1 | h2
    · have hh := primeSquare_cast_eq_zero_of_small_order
        (show addOrderOf (y-y') ∣ Q from h1.symm ▸ dvd_refl Q)
      change qLow Q (y-y') = 0 at hh
      rw [map_sub, sub_eq_zero] at hh
      exact (hy hh).elim
    · exact h2
  have hc := Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have hd := (((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2).mul_left
    (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2)
  rw [order_of_crt_sub, parity_diff_order _ _ hx, hoQ, prime_diff_order hR hz]
  change Nat.lcm (Nat.lcm (2 ^ 2) (Q ^ 2)) R = _
  rw [hc.lcm_eq_mul, hd.lcm_eq_mul]

private theorem spectral_mode_from_crt_pair {Q R : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (k : ℕ) (hk : k ≠ 1) {a b : EvenSquareCRT Q R}
    (ha : e.symm a ∈ B) (hb : e.symm b ∈ B)
    (ho : addOrderOf (e.symm a - e.symm b) = k) :
    cyclotomic k ℤ ∣ maskPolynomial A := by
  have hne : e.symm a ≠ e.symm b := by
    intro he
    rw [he, sub_self, addOrderOf_zero] at ho
    exact hk ho.symm
  rw [← ho]
  exact isSpectrum_difference_forces_cyclotomic A B h _ ha _ hb hne

private theorem three_coordinates_agree {Q R : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    {x x' : ZMod 4} {y y' : ZMod (Q * Q)} {z z' : ZMod R}
    (ha : e.symm ((x,y),z) ∈ B) (hb : e.symm ((x',y'),z') ∈ B) :
    evenParity x = evenParity x' ∨ qLow Q y = qLow Q y' ∨ z = z' := by
  by_contra! hn
  exact hTopA (spectral_mode_from_crt_pair e A B h _ (by
    have hp := Nat.le_mul_of_pos_right (2 ^ 2) (pow_pos hQ.pos 2)
    have hp' := Nat.le_mul_of_pos_right (2 ^ 2 * Q ^ 2) hR.pos
    omega) ha hb (top_diff_in_crt hQ hR hQ2 hR2 hQR e hn.1 hn.2.1 hn.2.2))

private theorem ne_singleton_residue {R : ℕ} (hR : Nat.Prime R) (z : ZMod R) :
    z + 1 ≠ z := by
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (1 < R) := ⟨hR.one_lt⟩
  have : Nontrivial (ZMod R) := ZMod.nontrivial R
  intro h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero z).symm))


/-- In a low parity/low-Q cell supported at just one singleton residue,
the primitive zero forces every occupied high-two coordinate to carry its
full Q-line when order two is forbidden by the spectrum. -/
theorem even_square_singleton_cell_full_Q_line {Q R : ℕ} [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    {x : ZMod 4} {y : ZMod (Q * Q)} {z : ZMod R}
    (hin : e.symm ((x,y),z) ∈ B)
    (hcell : ∀ (x' : ZMod 4) (y' : ZMod (Q * Q)) (z' : ZMod R),
      evenParity x' = evenParity x → qLow Q y' = qLow Q y →
      e.symm ((x',y'),z') ∈ B → z' = z) :
    ∀ y' : ZMod (Q * Q), qLow Q y' = qLow Q y → e.symm ((x,y'),z) ∈ B := by
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  intro y' hy
  let s := e.symm ((2,0),0)
  let t := e.symm ((0,y'-y),0)
  let w := e.symm ((0,0),1)
  have hs : 2 • s = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero, show e s = ((2,0),0) from e.apply_symm_apply _]
    change ((2 • (2 : ZMod 4), 2 • (0 : ZMod (Q*Q))), 2 • (0 : ZMod R)) = ((0,0),0)
    rw [show 2 • (2 : ZMod 4) = 0 by decide, nsmul_zero, nsmul_zero]
  have ht : Q • t = 0 := by
    have h0 : qLow Q (y'-y) = 0 := by rw [map_sub, hy, sub_self]
    have hkill := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_right_factor_of_cast_eq_zero _ h0)
    apply e.injective
    rw [map_nsmul, map_zero, show e t = ((0,y'-y),0) from e.apply_symm_apply _]
    change ((Q • (0 : ZMod 4), Q • (y'-y)), Q • (0 : ZMod R)) = ((0,0),0)
    rw [hkill, nsmul_zero, nsmul_zero]
  have hw : R • w = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero, show e w = ((0,0),1) from e.apply_symm_apply _]
    change ((R • (0 : ZMod 4), R • (0 : ZMod (Q*Q))), R • (1 : ZMod R)) = ((0,0),0)
    rw [nsmul_zero, nsmul_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hrect := full_mode_mixed_difference_periodic Nat.prime_two hQ hR B hTopB
    s t w hs ht hw (e.symm ((x,y),z))
  let F (x' : ZMod 4) (y' : ZMod (Q * Q)) (z' : ZMod R) :=
    indicator B (e.symm ((x',y'),z'))
  simp only [s, t, w, ← map_add, Prod.mk_add_mk, add_zero,
    add_sub_cancel] at hrect
  change (F (x+2) y' (z+1) - F (x+2) y' z) -
           (F (x+2) y (z+1) - F (x+2) y z) =
          (F x y' (z+1) - F x y' z) - (F x y (z+1) - F x y z) at hrect
  have hzero (x' : ZMod 4) (y' : ZMod (Q * Q))
      (hx' : evenParity x' = evenParity x) (hy' : qLow Q y' = qLow Q y) :
      F x' y' (z+1) = 0 := by
    have hout : e.symm ((x',y'),z+1) ∉ B :=
      fun hmem => ne_singleton_residue hR z (hcell x' y' (z+1) hx' hy' hmem)
    simp [F, indicator_apply, hout]
  have hnot : e.symm ((x+2,y),z) ∉ B := by
    intro hh
    apply hA2
    apply spectral_mode_from_crt_pair e A B h 2 (by decide) hh hin
    simp only [order_of_crt_sub, two_diff_order, sub_self, addOrderOf_zero, Nat.lcm_one_right]
  rw [hzero _ _ (parity_add_two x) hy, hzero _ _ (parity_add_two x) rfl,
    hzero _ _ rfl hy, hzero _ _ rfl rfl] at hrect
  by_contra hfalse
  by_cases hf : e.symm ((x+2,y'),z) ∈ B <;>
    norm_num [F, indicator_apply, hin, hnot, hfalse, hf] at hrect

/-- In a genuine lone-top pair, with odd cardinality, a single low
parity/low-Q cell of the top-vanishing member cannot project to all
singleton residues unless that member is confined to one parity or to
one low-Q residue. In particular this obstructs an actual two-box
checkerboard in every odd-cardinality proper-coset-free lone-top pair. -/
theorem lone_top_even_square_no_full_singleton_cell_odd {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (e : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+ EvenSquareCRT Q R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hOdd : Odd A.card)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (u : ZMod 2) (v : ZMod Q)
    (hcover : ∀ z : ZMod R, ∃ (x : ZMod 4) (y : ZMod (Q * Q)),
      evenParity x = u ∧ qLow Q y = v ∧ e.symm ((x,y),z) ∈ B) :
    (∀ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      e.symm ((x,y),z) ∈ B → evenParity x = u) ∨
    (∀ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      e.symm ((x,y),z) ∈ B → qLow Q y = v) := by
  classical
  let M (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R) := e.symm ((x,y),z) ∈ B
  have hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A := by
    intro hc
    exact (Nat.not_even_iff_odd.mpr hOdd)
      (even_iff_two_dvd.mpr (prime_dvd_card_of_pure_cyclotomic_mode (j := 0)
        Nat.prime_two A (by simpa using hc)))
  have hA4 : ¬ cyclotomic 4 ℤ ∣ maskPolynomial A := by
    intro hc
    exact (Nat.not_even_iff_odd.mpr hOdd)
      (even_iff_two_dvd.mpr (prime_dvd_card_of_pure_cyclotomic_mode (j := 1)
        Nat.prime_two A (by simpa using hc)))
  have hcompare {x x' : ZMod 4} {y y' : ZMod (Q * Q)} {z z' : ZMod R}
      (ha : M x y z) (hb : M x' y' z') :
      evenParity x = evenParity x' ∨ qLow Q y = qLow Q y' ∨ z = z' :=
    three_coordinates_agree hQ hR hQ2 hR2 hQR e A B h hTopA ha hb
  have haxis {x : ZMod 4} {y : ZMod (Q * Q)} {z : ZMod R} (hm : M x y z) :
      evenParity x = u ∨ qLow Q y = v := by
    obtain ⟨x',y',hx',hy',hm'⟩ := hcover (z+1)
    rcases hcompare hm hm' with hx | hy | hz
    · exact Or.inl (hx.trans hx')
    · exact Or.inr (hy.trans hy')
    · exact (ne_singleton_residue hR z hz.symm).elim
  by_contra! hnone
  obtain ⟨x₁,y₁,z₁,hm₁,hx₁⟩ := hnone.1
  obtain ⟨x₂,y₂,z₂,hm₂,hy₂⟩ := hnone.2
  have hy₁ := (haxis hm₁).resolve_left hx₁
  have hx₂ := (haxis hm₂).resolve_right hy₂
  have hz₁₂ : z₁ = z₂ := (hcompare hm₁ hm₂).resolve_left
    (fun hx => hx₁ (hx.trans hx₂)) |>.resolve_left (fun hy => hy₂ (hy.symm.trans hy₁))
  have hcell (a : ZMod 4) (b : ZMod (Q * Q)) (c : ZMod R)
      (ha : evenParity a = evenParity x₁) (hb : qLow Q b = qLow Q y₁)
      (hm : M a b c) : c = z₁ := by
    have hc := (hcompare hm hm₂).resolve_left
      (fun hx => hx₁ (ha.symm.trans (hx.trans hx₂)))
    exact (hc.resolve_left (fun hy => hy₂ (hy.symm.trans (hb.trans hy₁)))).trans hz₁₂.symm
  obtain ⟨x,y,hx,hy,hm⟩ := hcover z₁
  have hline : M x₁ y z₁ := even_square_singleton_cell_full_Q_line hQ hR e A B h hTopB hA2
    hm₁ hcell y (hy.trans hy₁.symm)
  apply hA4
  apply spectral_mode_from_crt_pair e A B h 4 (by decide) hm hline
  simp only [order_of_crt_sub, parity_diff_order _ _ (fun hh => hx₁ (hh.symm.trans hx)),
    sub_self, addOrderOf_zero, Nat.lcm_one_right]


/-- A two-box checkerboard's occupied boxes suffice for the obstruction;
the proof does not need to prohibit additional points in its low cell. -/
theorem lone_top_even_square_checkerboard_odd {Q R : ℕ}
    [NeZero (2 ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2 ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hOdd : Odd A.card)
    (hTopA : ¬ cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hTopB : cyclotomic (2 ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (x₀ : ZMod 4) (v : ZMod Q)
    (Y : Set (ZMod (Q * Q))) (Z : Set (ZMod R))
    (hY : ∃ y ∈ Y, qLow Q y = v) (hYc : ∃ y ∉ Y, qLow Q y = v)
    (hbox : ∀ y ∈ Y, ∀ z ∈ Z, qLow Q y = v →
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x₀,y),z) ∈ B)
    (hboxc : ∀ y ∉ Y, ∀ z ∉ Z, qLow Q y = v →
      (evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x₀+2,y),z) ∈ B) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    (∀ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      e.symm ((x,y),z) ∈ B → evenParity x = evenParity x₀) ∨
    (∀ (x : ZMod 4) (y : ZMod (Q * Q)) (z : ZMod R),
      e.symm ((x,y),z) ∈ B → qLow Q y = v) := by
  classical
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  apply lone_top_even_square_no_full_singleton_cell_odd hQ hR hQ2 hR2 hQR e A B h
    hOdd hTopA hTopB (evenParity x₀) v
  intro z
  by_cases hz : z ∈ Z
  · obtain ⟨y,hy,hv⟩ := hY
    exact ⟨x₀,y,rfl,hv,hbox y hy z hz hv⟩
  · obtain ⟨y,hy,hv⟩ := hYc
    exact ⟨x₀+2,y,parity_add_two x₀,hv,hboxc y hy z hz hv⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_square_singleton_cell_full_Q_line
#print axioms FugledeP2Q2R.lone_top_even_square_no_full_singleton_cell_odd

#print axioms FugledeP2Q2R.lone_top_even_square_checkerboard_odd
