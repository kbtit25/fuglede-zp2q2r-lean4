module

public import SpectrumDigits
public import TilingSubgroup
public import FugledeAudit.CRTPairing
public import SpectralWeight

/-! An explicit digit complement, assuming mixed-mode closure for the
given tile only. Nothing here proves or assumes its necessity. -/

public section

open scoped BigOperators ZMod
open Polynomial

namespace FugledeP2Q2R

private theorem square_order_small_cast {p : ℕ} [NeZero p] [NeZero (p*p)]
    (hp : Nat.Prime p) (b : ZMod (p*p)) (hb : addOrderOf b = p) :
    ∃ z : ZMod p, b = scaledPoint p p z ∧ z ≠ 0 := by
  have hdiv : p ∣ b.val := by
    have h := primeSquare_cast_eq_zero_of_small_order (x := b) (by rw [hb])
    rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff] at h
    exact h
  obtain ⟨a,ha⟩ := hdiv
  have halt : a < p := by
    have h := ZMod.val_lt b
    rw [ha] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hz : b = scaledPoint p p (a : ZMod p) := by
    rw [scaledPoint, ZMod.val_natCast, Nat.mod_eq_of_lt halt, ← Nat.cast_mul,
      Nat.mul_comm a p, ← ha, ZMod.natCast_zmod_val]
  refine ⟨_, hz, ?_⟩
  intro h
  rw [h, scaledPoint, ZMod.val_zero, Nat.cast_zero, zero_mul] at hz
  rw [hz, addOrderOf_zero] at hb
  exact hp.ne_one hb.symm

private theorem square_digit_character_vanish {p : ℕ} [NeZero p] [NeZero (p*p)]
    (hp : Nat.Prime p) (l h : Bool) (b : ZMod (p*p)) :
    ((h = true ∧ addOrderOf b = p) ∨ (l = true ∧ addOrderOf b = p^2)) →
    (∑ x ∈ squareDigitSet p l h, character (p*p) x b) = 0 := by
  classical
  intro hb
  cases l <;> cases h
  · simp at hb
  · have hord : addOrderOf b = p := by simpa using hb
    obtain ⟨z,rfl,hz⟩ := square_order_small_cast hp b hord
    rw [squareDigitSet]
    have hi : Function.Injective (fun x : ZMod p => (x.val : ZMod (p*p))) := by
      intro a b he
      simpa only [map_natCast, ZMod.natCast_zmod_val] using
        congrArg (ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)) he
    rw [Finset.sum_image hi.injOn]
    have hterm (x : ZMod p) :
        character (p*p) (x.val : ZMod (p*p)) (scaledPoint p p z) = ZMod.stdAddChar (z*x) := by
      calc
        _ = character (p*p) (scaledPoint p p z) (x.val : ZMod (p*p)) := by
          simp only [character_eq_stdAddChar, mul_comm]
        _ = _ := by rw [character_scaledPoint, map_natCast, ZMod.natCast_zmod_val, character_eq_stdAddChar]
    simp only [hterm]
    simpa only [AddChar.mulShift_apply] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hz)
  · have hord : addOrderOf b = p^2 := by simpa using hb
    let f := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
    have hne : f b ≠ 0 := by
      intro he
      have hd := addOrderOf_dvd_right_factor_of_cast_eq_zero b he
      rw [hord] at hd
      have hle := Nat.le_of_dvd hp.pos hd
      have hf := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      rw [mul_one, ← pow_two] at hf
      omega
    rw [squareDigitSet, Finset.sum_image scaledPoint_injective.injOn]
    simp only [character_scaledPoint]
    change (∑ x : ZMod p, character p x (f b)) = 0
    simpa only [AddChar.mulShift_apply, character_eq_stdAddChar, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hne)
  · have hne : b ≠ 0 := by
      rintro rfl
      rw [addOrderOf_zero] at hb
      exact (hb.elim (fun h => hp.ne_one h.2.symm)
        (fun h => (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)).ne h.2))
    simp only [squareDigitSet, character_eq_stdAddChar]
    simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (p*p) hne)

private theorem unique_sum_of_character_cover {n : ℕ} [NeZero n]
    (A T : Finset (ZMod n)) (hc : A.card * T.card = n)
    (hz : ∀ b : ZMod n, b ≠ 0 →
      (∑ a ∈ A, character n a b) = 0 ∨ (∑ t ∈ T, character n t b) = 0) :
    ∀ x : ZMod n, ∃! p : ZMod n × ZMod n, p.1 ∈ A ∧ p.2 ∈ T ∧ p.1 + p.2 = x := by
  classical
  have h := convolution_eq_const_of_fourier_support (indicator A) (indicator T) 1 ?_ ?_
  · intro x
    let S := A.filter (fun a => x-a ∈ T)
    have hS : S.card = 1 := by
      have hx := h x
      have hs : convolution (indicator A) (indicator T) x = (S.card : ℂ) := by
        calc
          _ = ∑ a : ZMod n, if a ∈ S then (1 : ℂ) else 0 := by
            rw [convolution]
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : a ∈ A <;> by_cases ht : x-a ∈ T <;> simp [indicator_apply, S, ha, ht]
          _ = _ := by simp [Finset.sum_ite_mem]

      exact_mod_cast (hs.symm.trans hx)
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hS
    have ham : a ∈ S := by rw [ha]; simp
    obtain ⟨haA,haT⟩ := Finset.mem_filter.mp ham
    refine ⟨(a,x-a), ⟨haA,haT,by change a + (x-a) = x; rw [add_comm, sub_add_cancel]⟩, ?_⟩
    rintro ⟨u,v⟩ ⟨hu,hv,hs⟩
    change u+v=x at hs
    have hsv : x-u=v := by rw [← hs, add_comm u v, add_sub_cancel_right]
    have hum : u ∈ S := Finset.mem_filter.mpr ⟨hu,hsv.symm ▸ hv⟩
    have heu : u = a := Finset.mem_singleton.mp (ha ▸ hum)
    exact Prod.ext heu (by simpa only [heu] using hsv.symm)
  · simp only [dft_indicator, neg_zero, character_zero_right, Finset.sum_const, nsmul_one, mul_one]
    exact_mod_cast hc
  · intro b hb
    rw [dft_indicator, dft_indicator]
    exact mul_eq_zero.mpr (hz (-b) (neg_ne_zero.mpr hb))


private theorem cast_mul_modulus_congr {n n' m : ℕ} (hn : n = n') (h : m ∣ n)
    (h' : m ∣ n') (x : ZMod n) :
    ZMod.castHom h' (ZMod m) (ZMod.ringEquivCongr hn x) = ZMod.castHom h (ZMod m) x := by
  subst n'
  simp only [ZMod.ringEquivCongr_refl_apply]

private theorem character_modulus_congr {n n' : ℕ} (hn : n = n') (x b : ZMod n) :
    character n' (ZMod.ringEquivCongr hn x) (ZMod.ringEquivCongr hn b) = character n x b := by
  subst n'
  simp only [ZMod.ringEquivCongr_refl_apply]

private def combineDigits (m k : ℕ) [NeZero m] [NeZero k] [NeZero (m*k)]
    (x : ZMod m × ZMod k) : ZMod (m*k) :=
  scaledPoint m k x.1 + ZMod.ringEquivCongr (Nat.mul_comm k m) (scaledPoint k m x.2)

private theorem scaled_combine_injective {m k : ℕ} [NeZero m] [NeZero k]
    [NeZero (m*k)] [NeZero (k*m)] (hc : m.Coprime k) :
    Function.Injective (combineDigits m k) := by
  intro ⟨x,y⟩ ⟨u,v⟩ he
  have hs : scaledPoint m k (x-u) =
      - ZMod.ringEquivCongr (Nat.mul_comm k m) (scaledPoint k m (y-v)) := by
    simp only [combineDigits, scaledPoint_sub, map_sub] at *
    apply eq_neg_of_add_eq_zero_left
    rw [sub_add_sub_comm, he, sub_self]
  have hm : addOrderOf (scaledPoint m k (x-u)) ∣ m := by
    rw [scaledPoint_addOrder]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have hk : addOrderOf (scaledPoint m k (x-u)) ∣ k := by
    rw [hs, addOrderOf_neg]
    change addOrderOf ((ZMod.ringEquivCongr (Nat.mul_comm k m)).toAddEquiv _) ∣ k
    rw [AddEquiv.addOrderOf_eq, scaledPoint_addOrder]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have h1 : addOrderOf (scaledPoint m k (x-u)) = 1 :=
    Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hm hk)
  have h0 := AddMonoid.addOrderOf_eq_one_iff.mp h1
  have hxu : x = u := by
    apply sub_eq_zero.mp
    apply scaledPoint_injective (m := m) (k := k)
    simpa [scaledPoint] using h0
  have hyv : y = v := by
    apply scaledPoint_injective (m := k) (k := m)
    apply (ZMod.ringEquivCongr (Nat.mul_comm k m)).injective
    apply add_left_cancel (a := scaledPoint m k x)
    simpa only [combineDigits, Prod.fst, Prod.snd, hxu] using he
  exact Prod.ext hxu hyv

private theorem combined_digit_sum {m k : ℕ} [NeZero m] [NeZero k]
    [NeZero (m*k)] [NeZero (k*m)] (hc : m.Coprime k)
    (D : Finset (ZMod m)) (E : Finset (ZMod k)) (b : ZMod (m*k)) :
    (∑ a ∈ (D ×ˢ E).image (combineDigits m k), character (m*k) a b) =
      (∑ x ∈ D, character m x (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) b)) *
      (∑ y ∈ E, character k y (ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) b)) := by
  rw [Finset.sum_image (scaled_combine_injective hc).injOn, Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change character (m*k) (scaledPoint m k x +
      ZMod.ringEquivCongr (Nat.mul_comm k m) (scaledPoint k m y)) b = _
  have ha : character (m*k) (scaledPoint m k x +
      ZMod.ringEquivCongr (Nat.mul_comm k m) (scaledPoint k m y)) b =
      character (m*k) (scaledPoint m k x) b *
      character (m*k) (ZMod.ringEquivCongr (Nat.mul_comm k m) (scaledPoint k m y)) b := by
    simp only [character_eq_stdAddChar, add_mul, AddChar.map_add_eq_mul]
  rw [ha, character_scaledPoint]
  congr 1
  let b' := (ZMod.ringEquivCongr (Nat.mul_comm k m)).symm b
  have hbe : b = ZMod.ringEquivCongr (Nat.mul_comm k m) b' :=
    ((ZMod.ringEquivCongr (Nat.mul_comm k m)).apply_symm_apply b).symm
  calc
    _ = character (k*m) (scaledPoint k m y) b' := by
      conv_lhs => rw [hbe]
      exact character_modulus_congr _ _ _
    _ = _ := by
      rw [character_scaledPoint]
      exact congrArg (character k y)
        ((cast_mul_modulus_congr (Nat.mul_comm k m) (Nat.dvd_mul_right k m)
           (Nat.dvd_mul_left k m) b').symm.trans (congrArg _ hbe.symm))

private theorem cardinality_of_two_prime_divisor {a p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a ≠ 0) (hd : a ∣ (p*p)*(q*q)) :
    a = p^a.factorization p * q^a.factorization q := by
  classical
  have hsub : a.factorization.support ⊆ ({p,q} : Finset ℕ) := by
    intro t ht
    rw [Nat.support_factorization] at ht
    have htP := Nat.prime_of_mem_primeFactors ht
    have htD := (Nat.dvd_of_mem_primeFactors ht).trans hd
    rw [← pow_two, ← pow_two] at htD
    rcases htP.dvd_mul.mp htD with h | h
    · simp [((Nat.dvd_prime hp).mp (htP.dvd_of_dvd_pow h)).resolve_left htP.ne_one]
    · simp [((Nat.dvd_prime hq).mp (htP.dvd_of_dvd_pow h)).resolve_left htP.ne_one]
  calc
    a = a.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self ha).symm
    _ = ∏ t ∈ ({p,q} : Finset ℕ), t^a.factorization t :=
      Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)
    _ = _ := by simp [hpq]

private theorem primary_count_square_digits {n r : ℕ} [NeZero n] [NeZero r] [NeZero (r*r)]
    (hr : r.Prime) (he : n.factorization r = 2)
    (A U : Finset (ZMod n))
    (hU : ∀ x : ZMod n, ∃! a : ZMod n × ZMod n,
      a.1 ∈ A ∧ a.2 ∈ U ∧ a.1+a.2=x) :
    (squareDigitSet r (!(decide (1 ∈ primaryLevels r A)))
      (!(decide (0 ∈ primaryLevels r A)))).card = r^U.card.factorization r := by
  obtain ⟨hu,hd,_,hcard⟩ := tiles_primaryLevels_exact hr A U hU
  have hmem (j : ℕ) (hj : j < 2) : j ∈ primaryLevels r U ↔ j ∉ primaryLevels r A := by
    refine ⟨fun h h' => Finset.disjoint_left.mp hd h' h, fun h => ?_⟩
    have hj' : j ∈ primaryLevels r A ∪ primaryLevels r U := by
      rw [hu, he]
      exact Finset.mem_range.mpr hj
    exact (Finset.mem_union.mp hj').resolve_left h
  have heq : primaryLevels r U = ({0,1} : Finset ℕ).filter
      (fun j => j ∉ primaryLevels r A) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => ⟨by have hx := ((mem_primaryLevels U).mp h).1; omega,
      (hmem j (by simpa only [he] using ((mem_primaryLevels U).mp h).1)).mp h⟩,
      fun h => (hmem j (by rcases h.1 with rfl | rfl <;> decide)).mpr h.2⟩
  rw [squareDigitSet_card, ← hcard, heq]
  by_cases h0 : 0 ∈ primaryLevels r A <;> by_cases h1 : 1 ∈ primaryLevels r A <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

private theorem prime_square_factor_order {p : ℕ} (hp : p.Prime) (b : ZMod (p*p)) :
    ∃ i, i ≤ 2 ∧ addOrderOf b = p^i := by
  by_cases hb : b = 0
  · exact ⟨0, by decide, by simp [hb]⟩
  · rcases primeSquare_order_ne_zero hp hb with h | h
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨2, by decide, h⟩

private theorem two_square_factorizations {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ((p*p)*(q*q)).factorization p = 2 ∧ ((p*p)*(q*q)).factorization q = 2 := by
  rw [← pow_two p, ← pow_two q, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero), Nat.factorization_pow, Nat.factorization_pow,
    hp.factorization, hq.factorization]
  simp [hpq, hpq.symm]

/-- The explicit two-square digit complement. Levels are zero-based. -/
noncomputable def twoSquareCanonicalComplement (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (L M : Finset ℕ) : Finset (ZMod ((p*p)*(q*q))) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let : NeZero ((p*p)*(q*q)) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  exact ((squareDigitSet p (!decide (1 ∈ L)) (!decide (0 ∈ L))) ×ˢ
    (squareDigitSet q (!decide (1 ∈ M)) (!decide (0 ∈ M)))).image (combineDigits (p*p) (q*q))

/-- The canonical complement tiles with the given tile, provided that this
individual tile already has mixed-mode closure. -/
theorem two_square_canonical_complement_exact {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A : Finset (ZMod ((p*p)*(q*q)))) (hA : Tiles _ A) (hMix : MixedModesClosed A) :
    let C := twoSquareCanonicalComplement p q hp hq (primaryLevels p A) (primaryLevels q A)
    ∀ x : ZMod ((p*p)*(q*q)), ∃! z : ZMod ((p*p)*(q*q)) × ZMod ((p*p)*(q*q)),
      z.1 ∈ A ∧ z.2 ∈ C ∧ z.1 + z.2 = x := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let : NeZero ((p*p)*(q*q)) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let : NeZero ((q*q)*(p*p)) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hcop : (p*p).Coprime (q*q) := by simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hp hq hpq
  obtain ⟨hcP,hcQ⟩ := two_square_factorizations hp hq hpq
  obtain ⟨U,hU⟩ := hA
  have hCU : A.card * U.card = (p*p)*(q*q) := by
    simpa only [ZMod.card] using card_mul_of_unique_add A U hU
  have hUn : U.card ≠ 0 := by
    intro he
    rw [he,mul_zero] at hCU
    exact (NeZero.ne _) hCU.symm
  have hUD : U.card ∣ (p*p)*(q*q) := ⟨A.card, by simpa only [mul_comm] using hCU.symm⟩
  dsimp only [twoSquareCanonicalComplement]
  apply unique_sum_of_character_cover
  · rw [Finset.card_image_of_injective _ (scaled_combine_injective hcop), Finset.card_product,
      primary_count_square_digits hp hcP A U hU, primary_count_square_digits hq hcQ A U hU,
      ← cardinality_of_two_prime_divisor hp hq hpq hUn hUD]
    exact hCU
  · intro b hb
    let bP := ZMod.castHom (Nat.dvd_mul_right (p*p) (q*q)) (ZMod (p*p)) b
    let bQ := ZMod.castHom (Nat.dvd_mul_left (q*q) (p*p)) (ZMod (q*q)) b
    obtain ⟨i,hi,hi'⟩ := prime_square_factor_order hp bP
    obtain ⟨j,hj,hj'⟩ := prime_square_factor_order hq bQ
    have hord : addOrderOf b = p^i * q^j := by
      rw [← AddEquiv.addOrderOf_eq (ZMod.chineseRemainder hcop).toAddEquiv, Prod.addOrderOf]
      change Nat.lcm (addOrderOf ((ZMod.chineseRemainder hcop) b).1)
        (addOrderOf ((ZMod.chineseRemainder hcop) b).2) = _
      rw [← FugledeAudit.physical_crt_eq_chinese_remainder _ _ hcop]
      change Nat.lcm (addOrderOf bP) (addOrderOf bQ) = _
      rw [hi',hj',(Nat.coprime_pow_primes i j hp hq hpq).lcm_eq_mul]
    have hnon : i ≠ 0 ∨ j ≠ 0 := by
      by_contra! h
      rw [h.1,h.2,pow_zero,pow_zero,one_mul] at hord
      exact hb (AddMonoid.addOrderOf_eq_one_iff.mp hord)
    by_cases hPi : i = 0 ∨ i-1 ∈ primaryLevels p A
    · by_cases hQj : j = 0 ∨ j-1 ∈ primaryLevels q A
      · left
        apply (spectral_sum_zero_iff_cyclotomic_order A b).mpr
        rw [hord]
        have hprimary {r l : ℕ} (hr : r.Prime) (hl : l ≠ 0) (h : l-1 ∈ primaryLevels r A) :
            r^l ∣ (p*p)*(q*q) ∧ cyclotomic (r^l) ℤ ∣ maskPolynomial A := by
          have hh := (mem_primaryLevels A).mp h
          have he : l-1+1=l := by omega
          rw [he] at hh
          exact ⟨(hr.pow_dvd_iff_le_factorization (NeZero.ne _)).mpr (by omega),hh.2⟩
        by_cases hi0 : i = 0
        · have hne := hnon.resolve_left (not_not_intro hi0)
          simpa only [hi0,pow_zero,one_mul] using (hprimary hq hne (hQj.resolve_left hne)).2
        · by_cases hj0 : j = 0
          · simpa only [hj0,pow_zero,mul_one] using (hprimary hp hi0 (hPi.resolve_left hi0)).2
          · let f : ℕ → ℕ := fun k => if k=p then i else j
            have hfp : f p = i := by simp [f]
            have hfq : f q = j := by simp [f,hpq.symm]
            have hpro : (∏ k ∈ ({p,q} : Finset ℕ), k^f k) = p^i*q^j := by simp [hpq,hfp,hfq]
            rw [← hpro]
            exact hMix {p,q} f ⟨p, by simp⟩ (by
              intro k hk
              simp only [Finset.mem_insert,Finset.mem_singleton] at hk
              rcases hk with rfl|rfl
              · rw [hfp]
                exact ⟨hp,Nat.pos_of_ne_zero hi0,hprimary hp hi0 (hPi.resolve_left hi0)⟩
              · rw [hfq]
                exact ⟨hq,Nat.pos_of_ne_zero hj0,hprimary hq hj0 (hQj.resolve_left hj0)⟩)
      · right
        rw [combined_digit_sum hcop]
        apply mul_eq_zero.mpr
        right
        apply square_digit_character_vanish hq _ _ bQ
        have hj0 : j ≠ 0 := fun h => hQj (.inl h)
        have hjm : j-1 ∉ primaryLevels q A := fun h => hQj (.inr h)
        interval_cases j
        · exact (hj0 rfl).elim
        · exact Or.inl ⟨by simpa using hjm,by simpa using hj'⟩
        · exact Or.inr ⟨by simpa using hjm, hj'⟩
    · right
      rw [combined_digit_sum hcop]
      apply mul_eq_zero.mpr
      left
      apply square_digit_character_vanish hp _ _ bP
      have hi0 : i ≠ 0 := fun h => hPi (.inl h)
      have him : i-1 ∉ primaryLevels p A := fun h => hPi (.inr h)
      interval_cases i
      · exact (hi0 rfl).elim
      · exact Or.inl ⟨by simpa using him,by simpa using hi'⟩
      · exact Or.inr ⟨by simpa using him,hi'⟩

/-- Tiles with a common pure prime-square signature share one actual
complement. Mixed-mode closure is an explicit input on both of them. -/
private theorem two_square_tiles_share_canonical_complement_mul {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A B : Finset (ZMod ((p*p)*(q*q)))) (hA : Tiles _ A) (hB : Tiles _ B)
    (hMixA : MixedModesClosed A) (hMixB : MixedModesClosed B)
    (hP : primaryLevels p A = primaryLevels p B)
    (hQ : primaryLevels q A = primaryLevels q B) :
    ∃ C : Finset (ZMod ((p*p)*(q*q))),
      (∀ x, ∃! z : ZMod ((p*p)*(q*q)) × ZMod ((p*p)*(q*q)),
        z.1 ∈ A ∧ z.2 ∈ C ∧ z.1+z.2=x) ∧
      (∀ x, ∃! z : ZMod ((p*p)*(q*q)) × ZMod ((p*p)*(q*q)),
        z.1 ∈ B ∧ z.2 ∈ C ∧ z.1+z.2=x) := by
  refine ⟨twoSquareCanonicalComplement p q hp hq (primaryLevels p A) (primaryLevels q A),
    two_square_canonical_complement_exact hp hq hpq A hA hMixA, ?_⟩
  rw [hP,hQ]
  exact two_square_canonical_complement_exact hp hq hpq B hB hMixB

/-- Shared signature and supplied mixed-mode closure give a single exact complement. -/
theorem two_square_tiles_share_canonical_complement {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ (A B : Finset (ZMod (p^2*q^2))) (_hA : Tiles _ A) (_hB : Tiles _ B)
    (_hMixA : MixedModesClosed A) (_hMixB : MixedModesClosed B)
    (_hP : primaryLevels p A = primaryLevels p B)
    (_hQ : primaryLevels q A = primaryLevels q B),
    ∃ C : Finset (ZMod (p^2*q^2)),
      (∀ x, ∃! z : ZMod (p^2*q^2) × ZMod (p^2*q^2),
        z.1 ∈ A ∧ z.2 ∈ C ∧ z.1+z.2=x) ∧
      (∀ x, ∃! z : ZMod (p^2*q^2) × ZMod (p^2*q^2),
        z.1 ∈ B ∧ z.2 ∈ C ∧ z.1+z.2=x) := by
  let P : ℕ → Prop := fun n =>
    ∀ (A B : Finset (ZMod n)) (hA : Tiles _ A) (hB : Tiles _ B)
      (hMixA : MixedModesClosed A) (hMixB : MixedModesClosed B)
      (hP : primaryLevels p A = primaryLevels p B)
      (hQ : primaryLevels q A = primaryLevels q B),
      ∃ C : Finset (ZMod n),
        (∀ x, ∃! z : ZMod n × ZMod n, z.1 ∈ A ∧ z.2 ∈ C ∧ z.1+z.2=x) ∧
        (∀ x, ∃! z : ZMod n × ZMod n, z.1 ∈ B ∧ z.2 ∈ C ∧ z.1+z.2=x)
  change P (p^2*q^2)
  rw [pow_two p,pow_two q]
  exact two_square_tiles_share_canonical_complement_mul hp hq hpq

#print axioms two_square_canonical_complement_exact
#print axioms two_square_tiles_share_canonical_complement

end FugledeP2Q2R
