module

public import SpectrumDigits
public import ReverseCommonSpectrumBridge

/-! The canonical common spectrum of all exact tiling partners of a fixed
tile in the two-square period. Mixed-mode vanishing is supplied explicitly. -/

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

/-- Only the two-prime mixed modes at present primary levels are needed. -/
@[expose] def LowerTwoSquarePairwiseModes {n : ℕ} (p q : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ i ∈ primaryLevels p A, ∀ j ∈ primaryLevels q A,
    cyclotomic (p ^ (i+1) * q ^ (j+1)) ℤ ∣ maskPolynomial A

theorem lower_two_square_pairwise_of_mixed_modes {n p q : ℕ} [NeZero n]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A : Finset (ZMod n)) (hA : MixedModesClosed A) :
    LowerTwoSquarePairwiseModes p q A := by
  classical
  intro i hi j hj
  let e : ℕ → ℕ := fun s => if s = p then i+1 else j+1
  have hP : e p = i+1 := by simp [e]
  have hQ : e q = j+1 := by simp [e,hpq.symm]
  have hProd : (∏ s ∈ ({p,q} : Finset ℕ), s^e s) = p^(i+1)*q^(j+1) := by
    simp [hpq,hP,hQ]
  rw [← hProd]
  apply hA {p,q} e ⟨p, by simp⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · rw [hP]
    have h := (mem_primaryLevels A).mp hi
    exact ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization (NeZero.ne _)).mpr (by omega), h.2⟩
  · rw [hQ]
    have h := (mem_primaryLevels A).mp hj
    exact ⟨hq, by omega, (hq.pow_dvd_iff_le_factorization (NeZero.ne _)).mpr (by omega), h.2⟩

private theorem two_square_divisor_card {a p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : a ≠ 0) (hd : a ∣ p^2*q^2) :
    a = p^a.factorization p * q^a.factorization q := by
  classical
  have hsub : a.factorization.support ⊆ ({p,q} : Finset ℕ) := by
    intro t ht
    rw [Nat.support_factorization] at ht
    have htP := Nat.prime_of_mem_primeFactors ht
    have htD := (Nat.dvd_of_mem_primeFactors ht).trans hd
    rcases htP.dvd_mul.mp htD with h | h
    · simp [((Nat.dvd_prime hp).mp (htP.dvd_of_dvd_pow h)).resolve_left htP.ne_one]
    · simp [((Nat.dvd_prime hq).mp (htP.dvd_of_dvd_pow h)).resolve_left htP.ne_one]
  calc
    a = a.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self ha).symm
    _ = ∏ t ∈ ({p,q} : Finset ℕ), t^a.factorization t :=
      Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)
    _ = _ := by simp [hpq]

private theorem level_card_from_flags {n r : ℕ} (A : Finset (ZMod n))
    (h : n.factorization r = 2) :
    (primaryLevels r A).card =
      (decide (0 ∈ primaryLevels r A)).toNat + (decide (1 ∈ primaryLevels r A)).toNat := by
  classical
  have heq : primaryLevels r A = ({0,1} : Finset ℕ).filter (fun i => i ∈ primaryLevels r A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hi => ⟨by have := ((mem_primaryLevels A).mp hi).1; omega, hi⟩, And.right⟩
  conv_lhs => rw [heq]
  by_cases h0 : 0 ∈ primaryLevels r A <;> by_cases h1 : 1 ∈ primaryLevels r A <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

private theorem level_for_complement {n r : ℕ} [NeZero n] (hr : r.Prime)
    (T U : Finset (ZMod n))
    (hU : ∀ x : ZMod n, ∃! t : ZMod n × ZMod n, t.1 ∈ U ∧ t.2 ∈ T ∧ t.1+t.2=x)
    (i : ℕ) :
    i ∈ primaryLevels r U ↔ i < n.factorization r ∧ i ∉ primaryLevels r T := by
  obtain ⟨hCov,hDis,_,_⟩ := tiles_primaryLevels_exact hr U T hU
  refine ⟨fun h => ⟨((mem_primaryLevels U).mp h).1, fun ht => Finset.disjoint_left.mp hDis h ht⟩, ?_⟩
  rintro ⟨hi,ht⟩
  have hmem : i ∈ primaryLevels r U ∪ primaryLevels r T := by
    rw [hCov]
    exact Finset.mem_range.mpr hi
  exact (Finset.mem_union.mp hmem).resolve_right ht

/-- The CRT product of enabled spectral digits, with enablement given
by the pure signature of the exact tiling partners of the fixed tile. -/
noncomputable def twoSquarePartnerSpectrum (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (T : Finset (ZMod (p^2*q^2))) : Finset (ZMod (p^2*q^2)) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let e := (ZMod.ringEquivCongr (show p^2*q^2 = (p*p)*(q*q) by simp only [pow_two])).trans
    (ZMod.chineseRemainder (by simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hp hq hpq))
  exact (squareDigitSet p (!decide (0 ∈ primaryLevels p T)) (!decide (1 ∈ primaryLevels p T)) ×ˢ
    squareDigitSet q (!decide (0 ∈ primaryLevels q T)) (!decide (1 ∈ primaryLevels q T))).map
      e.symm.toEmbedding

/-- One exact tiling partner has the fixed digit spectrum if the corresponding
two-prime mixed modes vanish. No extra assumptions on the fixed tile. -/
theorem two_square_partner_spectrum_of_pairwise {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (T U : Finset (ZMod (p^2*q^2)))
    (hU : ∀ x : ZMod (p^2*q^2), ∃! t : ZMod (p^2*q^2) × ZMod (p^2*q^2),
      t.1 ∈ U ∧ t.2 ∈ T ∧ t.1+t.2=x)
    (hMixed : LowerTwoSquarePairwiseModes p q U) :
    IsSpectrum (p^2*q^2) U (twoSquarePartnerSpectrum p q hp hq hpq T) := by
  classical
  let n := p^2*q^2
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : NeZero (q*q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let : NeZero n := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have hfacP : n.factorization p = 2 := by
    dsimp [n]
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_pow, Nat.factorization_pow,hp.factorization,hq.factorization]
    simp [hpq.symm]
  have hfacQ : n.factorization q = 2 := by
    dsimp [n]
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_pow, Nat.factorization_pow,hp.factorization,hq.factorization]
    simp [hpq]
  have hflag (r : ℕ) (hr : r.Prime) (hrf : n.factorization r = 2)
      (i : ℕ) (hi : i < 2) :
      (!decide (i ∈ primaryLevels r T)) = decide (i ∈ primaryLevels r U) := by
    have h := level_for_complement hr T U hU i
    change (i ∈ primaryLevels r U ↔ i < n.factorization r ∧ i ∉ primaryLevels r T) at h
    simp only [hrf,hi,true_and] at h
    simp [h]
  let e := (ZMod.ringEquivCongr (show n = (p*p)*(q*q) by simp only [n,pow_two])).trans
    (ZMod.chineseRemainder (by simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hp hq hpq))
  let D := squareDigitSet p (decide (0 ∈ primaryLevels p U)) (decide (1 ∈ primaryLevels p U)) ×ˢ
    squareDigitSet q (decide (0 ∈ primaryLevels q U)) (decide (1 ∈ primaryLevels q U))
  have hC : twoSquarePartnerSpectrum p q hp hq hpq T = D.map e.symm.toEmbedding := by
    unfold twoSquarePartnerSpectrum
    simp only [hflag p hp hfacP 0 (by decide), hflag p hp hfacP 1 (by decide),
      hflag q hq hfacQ 0 (by decide), hflag q hq hfacQ 1 (by decide)]
    rfl
  rw [hC]
  constructor
  · have hdiv : U.card ∣ n := tiles_card_dvd U ⟨T,hU⟩
    have he : U.card ≠ 0 := fun h => (NeZero.ne n) (by simpa only [h,zero_dvd_iff] using hdiv)
    have hcp := (tiles_primaryLevels_exact hp U T hU).2.2.1
    have hcq := (tiles_primaryLevels_exact hq U T hU).2.2.1
    rw [Finset.card_map]
    dsimp only [D]
    rw [Finset.card_product,squareDigitSet_card,squareDigitSet_card,
      ← level_card_from_flags U hfacP, ← level_card_from_flags U hfacQ,hcp,hcq]
    exact (two_square_divisor_card hp hq hpq he hdiv).symm
  · intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
    have hu' := Finset.mem_product.mp hu
    have hv' := Finset.mem_product.mp hv
    obtain ⟨i,hi,hoi⟩ := squareDigitSet_diff_exists hp _ _ u.1 v.1 hu'.1 hv'.1
    obtain ⟨j,hj,hoj⟩ := squareDigitSet_diff_exists hq _ _ u.2 v.2 hu'.2 hv'.2
    have hord : addOrderOf (e.symm u - e.symm v) = p^i*q^j := by
      rw [← map_sub]
      change addOrderOf (e.symm.toAddEquiv (u-v)) = _
      rw [AddEquiv.addOrderOf_eq,Prod.addOrderOf]
      change Nat.lcm (addOrderOf (u.1-v.1)) (addOrderOf (u.2-v.2)) = _
      rw [hoi,hoj,(Nat.coprime_pow_primes i j hp hq hpq).lcm_eq_mul]
    change e.symm u ≠ e.symm v at hab
    apply (spectral_sum_zero_iff_cyclotomic_order U _).mpr
    change cyclotomic (addOrderOf (e.symm u - e.symm v)) ℤ ∣ maskPolynomial U
    rw [hord]
    have hzero : i ≠ 0 ∨ j ≠ 0 := by
      by_contra! hh
      rw [hh.1,hh.2,pow_zero,pow_zero,mul_one] at hord
      exact hab (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hord))
    have hmem (r k : ℕ)
        (hk : SquareAllowed (decide (0 ∈ primaryLevels r U)) (decide (1 ∈ primaryLevels r U)) k)
        (hk0 : k ≠ 0) : k-1 ∈ primaryLevels r U := by
      rcases hk with rfl | ⟨rfl,hh⟩ | ⟨rfl,hh⟩
      · contradiction
      · exact of_decide_eq_true hh
      · exact of_decide_eq_true hh
    have hpure (r k : ℕ) (hk : k ≠ 0)
        (hm : k-1 ∈ primaryLevels r U) : cyclotomic (r^k) ℤ ∣ maskPolynomial U := by
      have he : k-1+1=k := by omega
      simpa only [he] using ((mem_primaryLevels U).mp hm).2
    by_cases hi0 : i = 0
    · have hj0 := hzero.resolve_left (not_not_intro hi0)
      simpa only [hi0,pow_zero,one_mul] using hpure q j hj0 (hmem q j hj hj0)
    · by_cases hj0 : j = 0
      · simpa only [hj0,pow_zero,mul_one] using hpure p i hi0 (hmem p i hi hi0)
      · have h := hMixed (i-1) (hmem p i hi hi0) (j-1) (hmem q j hj hj0)
        rwa [show i-1+1=i by omega, show j-1+1=j by omega] at h

/-- A pairwise mixed-mode input for each lower tile already suffices. -/
theorem common_spectrum_for_two_square_tile_partners_of_pairwise {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hLower : ∀ A : Finset (ZMod (p^2*q^2)), Tiles _ A → LowerTwoSquarePairwiseModes p q A) :
    CommonSpectrumForTilePartners (p^2*q^2) := by
  intro T _
  refine ⟨twoSquarePartnerSpectrum p q hp hq hpq T, ?_⟩
  intro U hU
  exact two_square_partner_spectrum_of_pairwise hp hq hpq T U hU (hLower U ⟨T,hU⟩)

/-- The alternate reverse lift needs no lower input beyond the explicitly
supplied mixed-mode closure for lower tiles. -/
theorem common_spectrum_for_two_square_tile_partners_of_mixed_modes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hLower : ∀ A : Finset (ZMod (p^2*q^2)), Tiles _ A → MixedModesClosed A) :
    CommonSpectrumForTilePartners (p^2*q^2) := by
  let : NeZero (p^2*q^2) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  exact common_spectrum_for_two_square_tile_partners_of_pairwise hp hq hpq
    (fun A hA => lower_two_square_pairwise_of_mixed_modes hp hq hpq A (hLower A hA))

end FugledeP2Q2R

#print axioms FugledeP2Q2R.lower_two_square_pairwise_of_mixed_modes
#print axioms FugledeP2Q2R.two_square_partner_spectrum_of_pairwise
#print axioms FugledeP2Q2R.common_spectrum_for_two_square_tile_partners_of_pairwise
#print axioms FugledeP2Q2R.common_spectrum_for_two_square_tile_partners_of_mixed_modes
