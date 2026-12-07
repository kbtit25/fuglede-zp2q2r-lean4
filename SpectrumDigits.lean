module

public import PrimaryAllocation
public import CosetSpectralDescent
public import PrimeProjection

/-! Canonical frequency sets in prime-square coordinates. -/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

private theorem order_dvd_modulus {n : ℕ} (x : ZMod n) : addOrderOf x ∣ n := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem primeSquare_order_ne_zero {p : ℕ} (hp : Nat.Prime p)
    {x : ZMod (p * p)} (hx : x ≠ 0) :
    addOrderOf x = p ∨ addOrderOf x = p ^ 2 := by
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp (m := 2) (i := addOrderOf x)).mp (by
    simpa only [pow_two] using order_dvd_modulus x)
  interval_cases i
  · exact (hx (AddMonoid.addOrderOf_eq_one_iff.mp (he.trans (pow_zero _)))).elim
  · exact Or.inl (he.trans (pow_one _))
  · exact Or.inr he

theorem primeSquare_cast_eq_zero_of_small_order {p : ℕ}
    [NeZero p] [NeZero (p * p)] {x : ZMod (p * p)}
    (h : addOrderOf x ∣ p) :
    ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) x = 0 := by
  have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at h0
  have hdvd : p ∣ x.val := (Nat.mul_dvd_mul_iff_left (NeZero.pos p)).mp h0
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd

private theorem cast_small_digit_left {p : ℕ} [NeZero p] [NeZero (p * p)] (x : ZMod p) :
    ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (x.val : ZMod (p * p)) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

private theorem cast_scaled_digit_zero {p : ℕ} [NeZero p] [NeZero (p * p)] (x : ZMod p) :
    ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (scaledPoint p p x) = 0 := by
  simp only [scaledPoint, map_mul, map_natCast, ZMod.natCast_self, mul_zero]

/-- Use the high digit for order p and the low digit for order p². -/
def squareDigitSet (p : ℕ) [NeZero p] [NeZero (p * p)] (low high : Bool) : Finset (ZMod (p * p)) :=
  match low, high with
  | false, false => {0}
  | true, false => Finset.univ.image (scaledPoint p p)
  | false, true => (Finset.univ : Finset (ZMod p)).image (fun x => (x.val : ZMod (p * p)))
  | true, true => Finset.univ

theorem squareDigitSet_card (p : ℕ) [NeZero p] [NeZero (p * p)] (low high : Bool) :
    (squareDigitSet p low high).card = p ^ (low.toNat + high.toNat) := by
  have hsmall : Function.Injective (fun x : ZMod p => (x.val : ZMod (p * p))) := by
    intro a b he
    simpa only [cast_small_digit_left] using
      congrArg (ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)) he
  cases low <;> cases high
  · simp [squareDigitSet]
  · change (Finset.univ.image (fun x : ZMod p => (x.val : ZMod (p * p)))).card = _
    rw [Finset.card_image_of_injective _ hsmall]
    simp [ZMod.card]
  · change (Finset.univ.image (scaledPoint p p)).card = _
    rw [Finset.card_image_of_injective _ scaledPoint_injective]
    simp [ZMod.card]
  · simp [squareDigitSet, ZMod.card, pow_two]

theorem squareDigitSet_diff {p : ℕ} [NeZero p] [NeZero (p * p)] (hp : Nat.Prime p)
    (low high : Bool) (x y : ZMod (p * p))
    (hx : x ∈ squareDigitSet p low high) (hy : y ∈ squareDigitSet p low high) :
    addOrderOf (x - y) = 1 ∨ (low = true ∧ addOrderOf (x - y) = p) ∨
      (high = true ∧ addOrderOf (x - y) = p ^ 2) := by
  by_cases he : x = y
  · exact Or.inl (by rw [he, sub_self, addOrderOf_zero])
  · have ho := primeSquare_order_ne_zero hp (sub_ne_zero.mpr he)
    have hcast : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (x - y) =
        ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) x -
        ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) y := map_sub _ _ _
    cases low <;> cases high
    · simp only [squareDigitSet, Finset.mem_singleton] at hx hy
      exact (he (hx.trans hy.symm)).elim
    · right; right
      refine ⟨rfl, ?_⟩
      rcases ho with h | h
      · rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        have hd : addOrderOf ((a.val : ZMod (p * p)) - (b.val : ZMod (p * p))) ∣ p := by rw [h]
        have hz := primeSquare_cast_eq_zero_of_small_order hd
        rw [hcast, cast_small_digit_left, cast_small_digit_left, sub_eq_zero] at hz
        exact (he (congrArg (fun z : ZMod p => (z.val : ZMod (p * p))) hz)).elim
      · exact h
    · right; left
      refine ⟨rfl, ?_⟩
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      have hz : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
          (scaledPoint p p a - scaledPoint p p b) = 0 := by
        rw [hcast, cast_scaled_digit_zero, cast_scaled_digit_zero, sub_zero]
      have hd := addOrderOf_dvd_right_factor_of_cast_eq_zero _ hz
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · exact (he (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))).elim
      · exact h
    · exact Or.inr (ho.imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩))

def SquareAllowed (low high : Bool) (i : ℕ) : Prop :=
  i = 0 ∨ (i = 1 ∧ low = true) ∨ (i = 2 ∧ high = true)

theorem squareDigitSet_diff_exists {p : ℕ} [NeZero p] [NeZero (p * p)]
    (hp : Nat.Prime p) (low high : Bool) (x y : ZMod (p * p))
    (hx : x ∈ squareDigitSet p low high) (hy : y ∈ squareDigitSet p low high) :
    ∃ i, SquareAllowed low high i ∧ addOrderOf (x - y) = p ^ i := by
  rcases squareDigitSet_diff hp low high x y hx hy with h | h | h
  · exact ⟨0, .inl rfl, by simpa only [pow_zero] using h⟩
  · exact ⟨1, .inr (.inl ⟨rfl, h.1⟩), by simpa only [pow_one] using h.2⟩
  · exact ⟨2, .inr (.inr ⟨rfl, h.1⟩), h.2⟩

def primeDigitSet (r : ℕ) [NeZero r] (use : Bool) : Finset (ZMod r) :=
  if use then Finset.univ else {0}

theorem primeDigitSet_card (r : ℕ) [NeZero r] (use : Bool) :
    (primeDigitSet r use).card = r ^ use.toNat := by
  cases use <;> simp [primeDigitSet, ZMod.card]

theorem primeDigitSet_diff_exists {r : ℕ} [NeZero r] (hr : Nat.Prime r)
    (use : Bool) (x y : ZMod r) (hx : x ∈ primeDigitSet r use) (hy : y ∈ primeDigitSet r use) :
    ∃ i, (i = 0 ∨ i = 1 ∧ use = true) ∧ addOrderOf (x - y) = r ^ i := by
  by_cases h : x = y
  · exact ⟨0, .inl rfl, by rw [h, sub_self, addOrderOf_zero, pow_zero]⟩
  · have hu : use = true := by
      cases use
      · simp only [primeDigitSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hx hy
        exact (h (hx.trans hy.symm)).elim
      · rfl
    have hd : addOrderOf (x - y) = r := by
      rcases (Nat.dvd_prime hr).mp (order_dvd_modulus (x - y)) with h1 | h1
      · exact (h (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h1))).elim
      · exact h1
    exact ⟨1, .inr ⟨rfl, hu⟩, by simpa only [pow_one] using hd⟩

private theorem square_coprime_of_distinct {p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (h : p ≠ q) : (p * p).Coprime (q * q) := by
  simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hp hq h

/-- The digit construction proves genuine spectrality when the correct five
primary flags give the cardinality and all their mixed orders vanish. -/
theorem spectral_of_square_square_prime_modes {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (A : Finset (ZMod (p ^ 2 * q ^ 2 * r)))
    (pLow pHigh qLow qHigh rUse : Bool)
    (hsize : A.card =
      p ^ (pLow.toNat + pHigh.toNat) * q ^ (qLow.toNat + qHigh.toNat) * r ^ rUse.toNat)
    (hmode : ∀ i j k : ℕ, SquareAllowed pLow pHigh i → SquareAllowed qLow qHigh j →
      (k = 0 ∨ k = 1 ∧ rUse = true) → 0 < i + j + k →
      Polynomial.cyclotomic (p ^ i * q ^ j * r ^ k) ℤ ∣ maskPolynomial A) :
    Spectral (p ^ 2 * q ^ 2 * r) A := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero (p * p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero (q * q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let : NeZero (p ^ 2 * q ^ 2 * r) :=
    ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)) hr.ne_zero⟩
  have hR : ((p * p) * (q * q)).Coprime r := by
    have hpr' : (p * p).Coprime r := by
      simpa only [pow_two, pow_one] using Nat.coprime_pow_primes 2 1 hp hr hpr
    have hqr' : (q * q).Coprime r := by
      simpa only [pow_two, pow_one] using Nat.coprime_pow_primes 2 1 hq hr hqr
    exact hpr'.mul_left hqr'
  let e := (ZMod.ringEquivCongr (show p ^ 2 * q ^ 2 * r = (p * p) * (q * q) * r by
    simp only [pow_two])).trans ((ZMod.chineseRemainder hR).trans
      ((ZMod.chineseRemainder (square_coprime_of_distinct hp hq hpq)).prodCongr
        (RingEquiv.refl (ZMod r))))
  let S' := (squareDigitSet p pLow pHigh ×ˢ squareDigitSet q qLow qHigh) ×ˢ
    primeDigitSet r rUse
  refine ⟨S'.map e.symm.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product, Finset.card_product, squareDigitSet_card,
      squareDigitSet_card, primeDigitSet_card, hsize]
  · intro b hb c hc hne
    rcases Finset.mem_map.mp hb with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hc with ⟨v, hv, rfl⟩
    rcases Finset.mem_product.mp hu with ⟨huPQ, huR⟩
    rcases Finset.mem_product.mp hv with ⟨hvPQ, hvR⟩
    rcases Finset.mem_product.mp huPQ with ⟨huP, huQ⟩
    rcases Finset.mem_product.mp hvPQ with ⟨hvP, hvQ⟩
    obtain ⟨i, hi, hoi⟩ := squareDigitSet_diff_exists hp pLow pHigh u.1.1 v.1.1 huP hvP
    obtain ⟨j, hj, hoj⟩ := squareDigitSet_diff_exists hq qLow qHigh u.1.2 v.1.2 huQ hvQ
    obtain ⟨k, hk, hok⟩ := primeDigitSet_diff_exists hr rUse u.2 v.2 huR hvR
    have hcopPQ := Nat.coprime_pow_primes i j hp hq hpq
    have hcopPR := Nat.coprime_pow_primes i k hp hr hpr
    have hcopQR := Nat.coprime_pow_primes j k hq hr hqr
    have hord : addOrderOf (e.symm u - e.symm v) = p ^ i * q ^ j * r ^ k := by
      rw [← map_sub]
      change addOrderOf (e.symm.toAddEquiv (u - v)) = _
      rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf, Prod.addOrderOf]
      change Nat.lcm (Nat.lcm (addOrderOf (u.1.1 - v.1.1)) (addOrderOf (u.1.2 - v.1.2)))
        (addOrderOf (u.2 - v.2)) = _
      rw [hoi, hoj, hok, hcopPQ.lcm_eq_mul, (hcopPR.mul_left hcopQR).lcm_eq_mul]
    have hpos : 0 < i + j + k := by
      by_contra! hz
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      simp only [hi0, hj0, hk0, pow_zero, mul_one] at hord
      exact hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hord))
    apply (spectral_sum_zero_iff_cyclotomic_order A _).mpr
    change Polynomial.cyclotomic (addOrderOf (e.symm u - e.symm v)) ℤ ∣ maskPolynomial A
    rw [hord]
    exact hmode i j k hi hj hk hpos

/-- (T2) stated for the ordinary mask, restricted to pure orders that
divide the period. No formal proof of its necessity is asserted here. -/
def MixedModesClosed {n : ℕ} (A : Finset (ZMod n)) : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), S.Nonempty →
    (∀ p ∈ S, Nat.Prime p ∧ 0 < e p ∧ p ^ e p ∣ n ∧
      cyclotomic (p ^ e p) ℤ ∣ maskPolynomial A) →
    cyclotomic (∏ p ∈ S, p ^ e p) ℤ ∣ maskPolynomial A

private theorem card_of_level_flags_square {n p : ℕ} (A : Finset (ZMod n))
    (he : n.factorization p = 2) :
    (primaryLevels p A).card =
      (decide (0 ∈ primaryLevels p A)).toNat + (decide (1 ∈ primaryLevels p A)).toNat := by
  classical
  have heq : primaryLevels p A = ({0, 1} : Finset ℕ).filter (fun i => i ∈ primaryLevels p A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => ⟨by have := ((mem_primaryLevels A).mp h).1; omega, h⟩, And.right⟩
  conv_lhs => rw [heq]
  by_cases h₀ : 0 ∈ primaryLevels p A <;> by_cases h₁ : 1 ∈ primaryLevels p A <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h₀, h₁]

private theorem card_of_level_flag_prime {n p : ℕ} (A : Finset (ZMod n))
    (he : n.factorization p = 1) :
    (primaryLevels p A).card = (decide (0 ∈ primaryLevels p A)).toNat := by
  classical
  have heq : primaryLevels p A = ({0} : Finset ℕ).filter (fun i => i ∈ primaryLevels p A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => ⟨by have := ((mem_primaryLevels A).mp h).1; omega, h⟩, And.right⟩
  conv_lhs => rw [heq]
  by_cases h : 0 ∈ primaryLevels p A <;> simp [Finset.filter_singleton, h]

private theorem product_cube_of_dvd {a p q r : ℕ}
    (ha : a ≠ 0) (hdiv : a ∣ p ^ 2 * q ^ 2 * r)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    a = p ^ a.factorization p * q ^ a.factorization q * r ^ a.factorization r := by
  classical
  have hsubset : a.factorization.support ⊆ ({p, q, r} : Finset ℕ) := by
    intro t ht
    rw [Nat.support_factorization] at ht
    have htprime := Nat.prime_of_mem_primeFactors ht
    have htdvd := (Nat.dvd_of_mem_primeFactors ht).trans hdiv
    have heq {s : ℕ} (hs : Nat.Prime s) (hts : t ∣ s) : t = s :=
      ((Nat.dvd_prime hs).mp hts).resolve_left htprime.ne_one
    rcases htprime.dvd_mul.mp htdvd with hab | hc
    · rcases htprime.dvd_mul.mp hab with h1 | h2
      · simp [heq hp (htprime.dvd_of_dvd_pow h1)]
      · simp [heq hq (htprime.dvd_of_dvd_pow h2)]
    · simp [heq hr hc]
  calc
    a = a.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self ha).symm
    _ = ∏ t ∈ ({p, q, r} : Finset ℕ), t ^ a.factorization t :=
      Finsupp.prod_of_support_subset _ hsubset _ (fun _ _ => pow_zero _)
    _ = _ := by simp [hpq, hpr, hqr, mul_assoc]

/-- The tiling-to-spectrum direction reduces precisely to necessity of
mixed-order vanishing. Primary cardinalities are proved, not assumed. -/
theorem spectral_of_tile_and_mixed_modes {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (A : Finset (ZMod (p ^ 2 * q ^ 2 * r)))
    (ht : Tiles (p ^ 2 * q ^ 2 * r) A)
    (hT2 : MixedModesClosed A) :
    Spectral (p ^ 2 * q ^ 2 * r) A := by
  classical
  let N := p ^ 2 * q ^ 2 * r
  let : NeZero N := ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)) hr.ne_zero⟩
  have hdiv : A.card ∣ N := tiles_card_dvd A ht
  have ha : A.card ≠ 0 := fun hz => (NeZero.ne N) (by
    simpa only [hz, zero_dvd_iff] using hdiv)
  have hexp : N.factorization = Finsupp.single p 2 + Finsupp.single q 2 + Finsupp.single r 1 := by
    dsimp [N]
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
      hr.ne_zero, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_pow, Nat.factorization_pow, hp.factorization, hq.factorization,
      hr.factorization]
    simp
  have heP : N.factorization p = 2 := by simp [hexp, hpq, hpr]
  have heQ : N.factorization q = 2 := by simp [hexp, hpq.symm, hqr]
  have heR : N.factorization r = 1 := by simp [hexp, hpr.symm, hqr.symm]
  obtain ⟨T, hT⟩ := ht
  have hcount (s : ℕ) (hs : Nat.Prime s) : (primaryLevels s A).card = A.card.factorization s :=
    (tiles_primaryLevels_exact hs A T hT).2.2.1
  have hcP := (hcount p hp).symm.trans (card_of_level_flags_square A heP)
  have hcQ := (hcount q hq).symm.trans (card_of_level_flags_square A heQ)
  have hcR := (hcount r hr).symm.trans (card_of_level_flag_prime A heR)
  refine spectral_of_square_square_prime_modes hp hq hr hpq hpr hqr A
    (decide (0 ∈ primaryLevels p A)) (decide (1 ∈ primaryLevels p A))
    (decide (0 ∈ primaryLevels q A)) (decide (1 ∈ primaryLevels q A))
    (decide (0 ∈ primaryLevels r A)) ?_ ?_
  · rw [← hcP, ← hcQ, ← hcR]
    exact product_cube_of_dvd ha hdiv hp hq hr hpq hpr hqr
  · intro i j k hi hj hk hpos
    -- Apply (T2) just to the nonzero exponents.
    let U : Finset ℕ := ({p, q, r} : Finset ℕ).filter
      (fun s => 0 < if s = p then i else if s = q then j else k)
    let e : ℕ → ℕ := fun s => if s = p then i else if s = q then j else k
    have he1 : e p = i := by simp [e]
    have he2 : e q = j := by simp [e, hpq.symm]
    have he3 : e r = k := by simp [e, hpr.symm, hqr.symm]
    have hne : U.Nonempty := by
      by_cases hi0 : 0 < i
      · exact ⟨p, by simp [U, hi0]⟩
      · by_cases hj0 : 0 < j
        · exact ⟨q, by simp [U, hpq.symm, hj0]⟩
        · have hk0 : 0 < k := by omega
          exact ⟨r, by simp [U, hpr.symm, hqr.symm, hk0]⟩
    have hpow (s l : ℕ) (hs : Nat.Prime s) (hl : l = 1 ∨ l = 2)
        (hm : l - 1 ∈ primaryLevels s A) :
        s ^ l ∣ N ∧ cyclotomic (s ^ l) ℤ ∣ maskPolynomial A := by
      have hh := (mem_primaryLevels A).mp hm
      change l - 1 < N.factorization s ∧ _ at hh
      have he' : (l - 1) + 1 = l := by omega
      rw [he'] at hh
      exact ⟨(hs.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr (by omega), hh.2⟩
    have hprims (s : ℕ) (hs : s ∈ U) :
        Nat.Prime s ∧ 0 < e s ∧ s ^ e s ∣ N ∧ cyclotomic (s ^ e s) ℤ ∣ maskPolynomial A := by
      have hse : 0 < e s := (Finset.mem_filter.mp hs).2
      have hs' := (Finset.mem_filter.mp hs).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with he | he | he <;> subst s
      · refine ⟨hp, hse, ?_⟩
        rw [he1] at hse ⊢
        rcases hi with rfl | ⟨rfl, hi⟩ | ⟨rfl, hi⟩
        · omega
        · exact hpow p 1 hp (.inl rfl) (of_decide_eq_true hi)
        · exact hpow p 2 hp (.inr rfl) (of_decide_eq_true hi)
      · refine ⟨hq, hse, ?_⟩
        rw [he2] at hse ⊢
        rcases hj with rfl | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
        · omega
        · exact hpow q 1 hq (.inl rfl) (of_decide_eq_true hj)
        · exact hpow q 2 hq (.inr rfl) (of_decide_eq_true hj)
      · refine ⟨hr, hse, ?_⟩
        rw [he3] at hse ⊢
        rcases hk with rfl | ⟨rfl, hk⟩
        · omega
        · exact hpow r 1 hr (.inl rfl) (of_decide_eq_true hk)
    have heProd : (∏ s ∈ U, s ^ e s) = p ^ i * q ^ j * r ^ k := by
      have hfilter : (∏ s ∈ U, s ^ e s) = ∏ s ∈ ({p, q, r} : Finset ℕ), s ^ e s := by
        change (∏ s ∈ ({p, q, r} : Finset ℕ).filter (fun s => 0 < e s), s ^ e s) = _
        apply Finset.prod_filter_of_ne
        intro s _ hs
        by_contra! hpos
        have hz : e s = 0 := by omega
        exact hs (by simp [hz])
      rw [hfilter]
      simp [hpq, hpr, hqr, he1, he2, he3, mul_assoc]
    rw [← heProd]
    exact hT2 U e hne hprims

end FugledeP2Q2R
