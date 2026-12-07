module

public import SingletonTwoSplitRank
public import BalancedMarginalPeriod

public section
open Polynomial
namespace FugledeP2Q2R

/-- The Q-slice rank and its actual Fourier marginal force Q to divide
the size of the first component. Together with P-periodicity this gives
the full product, even if no hypothesis on ambient cardinality is made. -/
theorem prime_product_dvd_of_complementary_prime_parts {n p q : ℕ} [NeZero n]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (A B D : Finset (ZMod n)) (h : IsSpectrum n A B) (ha : A.Nonempty)
    (hD : D ⊆ B) (he : (B \ D).Nonempty)
    (hDp : ∀ b ∈ D, ∀ t : ZMod n, p • t = 0 → b + t ∈ D)
    (hEq : ∀ b ∈ B \ D, ∀ t : ZMod n, q • t = 0 → b + t ∈ B \ D) :
    p*q ∣ D.card := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  let f := ZMod.castHom hqn (ZMod q)
  let C := A.filter (fun a => f a = 0)
  have hq0 := opposite_pure_mode_of_nonempty_prime_part hq hqn A B (B \ D) h
    Finset.sdiff_subset he hEq
  have hcard : A.card = q*C.card := card_eq_prime_mul_residueCount hq A hqn hq0 0
  have hcpos : 0 < C.card := by
    by_contra! hc
    have hz : C.card = 0 := Nat.eq_zero_of_le_zero hc
    have hpos := Finset.card_pos.mpr ha
    exact (Nat.ne_of_gt hpos) (hcard.trans (by rw [hz, mul_zero]))
  have heq : n = (n / q) * q := (Nat.div_mul_cancel hqn).symm
  have htq : q • ((n / q : ℕ) : ZMod n) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm q, Nat.div_mul_cancel hqn, ZMod.natCast_self]
  have hrank := spectral_part_card_mul_slice_card_dvd A B C D h ha
    (Finset.filter_subset _ _) hD (by
      intro u hu v hv hv'
      have hu0 := (Finset.mem_filter.mp hu).2
      have hv0 : f v ≠ 0 := fun h' => hv' (Finset.mem_filter.mpr ⟨hv,h'⟩)
      have hn : f (v - u) ≠ 0 := by rw [map_sub,hu0,sub_zero]; exact hv0
      exact ⟨_,nontrivial_cofactor_phase heq hqn _ hn,Or.inr (fun b hb => hEq b hb _ htq)⟩)
  rw [hcard] at hrank
  have hqD := Nat.dvd_of_mul_dvd_mul_right hcpos hrank
  exact ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd
    (dvd_card_of_torsion_closed_cyclic (Nat.div_mul_cancel hpn).symm hp.pos D hDp) hqD

/-- Both nonempty genuine periodic pieces have cardinalities divisible
by the same product. The second use of the argument reverses the two
periods rather than assuming a new decomposition. -/
theorem both_prime_parts_dvd_of_periodic_split {n p q : ℕ} [NeZero n]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (A B D E : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hd : D.Nonempty) (he : E.Nonempty)
    (hDE : Disjoint D E) (hu : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod n, p • t = 0 → b + t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod n, q • t = 0 → b + t ∈ E) :
    p*q ∣ D.card ∧ p*q ∣ E.card := by
  classical
  have hD : D ⊆ B := hu ▸ Finset.subset_union_left
  have hE : E ⊆ B := hu ▸ Finset.subset_union_right
  have hcompD : B \ D = E := by rw [← hu, Finset.union_sdiff_cancel_left hDE]
  have hcompE : B \ E = D := by rw [← hu, Finset.union_comm, Finset.union_sdiff_cancel_left hDE.symm]
  have ha : A.Nonempty := Finset.card_pos.mp (h.1 ▸
    (Finset.card_le_card hD).trans_lt' (Finset.card_pos.mpr hd))
  have h1 := prime_product_dvd_of_complementary_prime_parts hp hq hpq hpn hqn A B D h ha
    hD (hcompD.symm ▸ he) hDp (by simpa only [hcompD] using hEq)
  have h2 := prime_product_dvd_of_complementary_prime_parts hq hp hpq.symm hqn hpn A B E h ha
    hE (hcompE.symm ▸ hd) hEq (by simpa only [hcompE] using hDp)
  exact ⟨h1, by simpa only [mul_comm q p] using h2⟩

end FugledeP2Q2R
#print axioms FugledeP2Q2R.prime_product_dvd_of_complementary_prime_parts
#print axioms FugledeP2Q2R.both_prime_parts_dvd_of_periodic_split
