module

public import PrimeSquareFiberBound
public import CofactorPrimeTiling
public import OddPrimeSizeComplement
public import BothFullSingletonClosure

/-! Lower-order tiling packets obtained by composing the existing cyclic
fiber bounds, prime coindex complements and verified projection bridge. -/

public section
open Polynomial
namespace FugledeP2Q2R

private theorem common_complement_of_card_one_or_full {n : ℕ} [NeZero n]
    (B : Finset (ZMod n)) (hB : B.card = 1 ∨ B.card = n) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A B →
      ∀ x : ZMod n, ∃! u : ZMod n × ZMod n, u.1 ∈ A ∧ u.2 ∈ T ∧ u.1+u.2=x := by
  classical
  rcases hB with hB | hB
  · refine ⟨Finset.univ,fun A h => ?_⟩
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (h.1.symm.trans hB)
    apply unique_add_of_difference_exclusion _ _ (by simp)
    intro x hx y hy _ _ _ _ _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  · refine ⟨{0},fun A h => ?_⟩
    apply unique_add_of_difference_exclusion _ _ (by simp [← h.1,hB,ZMod.card])
    intro x _ y _ c hc d hd he
    rw [Finset.mem_singleton.mp hc,Finset.mem_singleton.mp hd,sub_self] at he
    exact sub_eq_zero.mp he

private theorem descent_inputs_of_common {n : ℕ} [NeZero n]
    (hcommon : ∀ C : Finset (ZMod n), C.Nonempty → Spectral n C →
      ∃ T : Finset (ZMod n), ∀ S : Finset (ZMod n), IsSpectrum n S C →
        ∀ x : ZMod n, ∃! p : ZMod n × ZMod n, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2=x) :
    PeriodicDescentInputs n := by
  refine ⟨?_,hcommon⟩
  intro A hA hs
  obtain ⟨B,h⟩ := (spectral_iff_exists_isSpectrum n A).mp hs
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  obtain ⟨T,hT⟩ := hcommon B hB
    ((spectral_iff_exists_isSpectrum n B).mpr ⟨A,isSpectrum_swap h⟩)
  exact ⟨T,hT A h⟩

/-- In the pure square group the existing square-fiber bound and the
possible orders of one nonzero difference give the three divisor sizes. -/
theorem lower_prime_square_spectral_card_cases {s : ℕ} [NeZero s] [NeZero (s*s)]
    (hs : Nat.Prime s) (B : Finset (ZMod (s*s))) (hB : B.Nonempty) (h : Spectral _ B) :
    B.card = 1 ∨ B.card = s ∨ B.card = s*s := by
  obtain ⟨A,hA⟩ := (spectral_iff_exists_isSpectrum _ B).mp h
  by_cases hsq : s*s ∣ B.card
  · right; right
    refine le_antisymm ((Finset.card_le_univ B).trans (ZMod.card _).le)
      (Nat.le_of_dvd (Finset.card_pos.mpr hB) hsq)
  · by_cases hsp : s ∣ B.card
    · right; left
      have hle := card_le_prime_in_spectral_square_coset hs B A hA
        (by simpa only [pow_two] using hsq) (AddMonoidHom.id _) (fun _ _ he => he)
        0 A (fun x hx => by simpa using hx)
      have hsl : s ≤ B.card := Nat.le_of_dvd (Finset.card_pos.mpr hB) hsp
      exact le_antisymm (hA.1 ▸ hle) hsl
    · left
      by_contra hone
      have hc : 1 < A.card := by
        rw [hA.1]
        have hh := Finset.card_pos.mpr hB
        omega
      obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hc
      have hmode := isSpectrum_difference_forces_cyclotomic B A hA u hu v hv huv
      rcases primeSquare_order_ne_zero hs (sub_ne_zero.mpr huv) with he | he
      · rw [he] at hmode
        exact hsp (prime_dvd_card_of_pure_cyclotomic_mode (j := 0) hs B (by simpa using hmode))
      · rw [he] at hmode
        exact hsp (prime_dvd_card_of_pure_cyclotomic_mode (j := 1) hs B (by simpa using hmode))

/-- Exact lower tiling and common-complement inputs for an arbitrary
prime square, including square of two. -/
theorem lower_prime_square_periodic_descent_inputs {s : ℕ} (hs : Nat.Prime s) :
    PeriodicDescentInputs (s*s) := by
  let : NeZero s := ⟨hs.ne_zero⟩
  let : NeZero (s*s) := ⟨mul_ne_zero hs.ne_zero hs.ne_zero⟩
  apply descent_inputs_of_common
  intro B hB hSB
  rcases lower_prime_square_spectral_card_cases hs B hB hSB with hsz | hsz | hsz
  · exact common_complement_of_card_one_or_full B (Or.inl hsz)
  · have hlt : s < s^2 := by
      simpa only [pow_two,mul_one] using Nat.mul_lt_mul_of_pos_left hs.one_lt hs.pos
    have hval : ¬ s^2 ∣ B.card := hsz.symm ▸ Nat.not_dvd_of_pos_of_lt hs.pos hlt
    exact common_complement_prime_cofactor_squared hs B (by rw [hsz]) hval
      (AddMonoidHom.id _) (fun _ _ he => he)
  · exact common_complement_of_card_one_or_full B (Or.inr hsz)

private theorem spectral_to_common_on_saturated_projection {n m p e : ℕ} [NeZero n] [NeZero m]
    (hn : n = m*p^e) (hp : Nat.Prime p)
    (B : Finset (ZMod n)) (hcard : B.card = m) (hval : ¬p ∣ B.card) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A B →
      ∀ x : ZMod n, ∃! u : ZMod n × ZMod n, u.1 ∈ A ∧ u.2 ∈ T ∧ u.1+u.2=x := by
  subst n
  exact common_complement_saturated_primePower_projection (e := e) hp B hcard hval

private theorem common_of_odd_singleton_forget {q m n : ℕ} [NeZero n] [NeZero m]
    (hn : n = q*m) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hc : q.Coprime m)
    (B : Finset (ZMod n)) (hB : B.Nonempty) (hSB : Spectral n B)
    (hval : ¬q ∣ B.card)
    (lower : PeriodicDescentInputs m) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A B →
      ∀ x : ZMod n, ∃! u : ZMod n × ZMod n, u.1 ∈ A ∧ u.2 ∈ T ∧ u.1+u.2=x := by
  classical
  subst n
  let : NeZero q := ⟨hq.ne_zero⟩
  let f := ZMod.castHom (Nat.dvd_mul_left m q) (ZMod m)
  obtain ⟨L,hL⟩ := (spectral_iff_exists_isSpectrum _ B).mp hSB
  have hS := (odd_singleton_spectral_projection hq hq3 hc B L hB hL hval).2.2
  obtain ⟨T,hT⟩ := lower.commonComplement (B.image f) (hB.image f)
    ((spectral_iff_exists_isSpectrum _ _).mpr ⟨L.image f,hS⟩)
  refine ⟨Finset.univ.filter (fun v => f v ∈ T),?_⟩
  intro A h
  have hA : A.Nonempty := Finset.card_pos.mp (h.1 ▸ Finset.card_pos.mpr hB)
  have hqA : ¬q ∣ A.card := by rwa [← h.1]
  obtain ⟨hAi,_,hAB⟩ := odd_singleton_spectral_projection hq hq3 hc A B hA h hqA
  exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A T hAi (hT _ hAB)

private theorem card_le_of_missing_primePower_size {n m p e : ℕ}
    [NeZero n] [NeZero m] (hn : n = m*p^e) (hp : Nat.Prime p)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B) (hval : ¬p ∣ A.card) :
    A.card ≤ m := by
  classical
  subst n
  let f := ZMod.castHom (Nat.dvd_mul_right m (p^e)) (ZMod m)
  have hi := (spectralPair_cast_primePower_injective (e := e) hp A B h hval).1
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans (ZMod.card m).le

private theorem common_complement_odd_prime_double_of_eq {n s : ℕ} [NeZero n]
    (hn : n = s^2*2) (hs : Nat.Prime s) (hso : ¬2 ∣ s)
    (B : Finset (ZMod n)) (hB : B.card = s) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum n A B →
      ∀ x : ZMod n, ∃! p : ZMod n × ZMod n, p.1 ∈ A ∧ p.2 ∈ T ∧ p.1+p.2=x := by
  subst n
  exact common_complement_prime_size_double_square hs hso B hB

private theorem prime_square_packets_composite {s t : ℕ}
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t) :
    PeriodicDescentInputs ((s*s)*t) := by
  classical
  let : NeZero s := ⟨hs.ne_zero⟩
  let : NeZero t := ⟨ht.ne_zero⟩
  let : NeZero (s*s) := ⟨mul_ne_zero hs.ne_zero hs.ne_zero⟩
  let n := (s*s)*t
  let : NeZero n := ⟨mul_ne_zero (mul_ne_zero hs.ne_zero hs.ne_zero) ht.ne_zero⟩
  have hc := (Nat.coprime_primes hs ht).mpr hst
  have htcs : t.Coprime (s*s) := by rw [← pow_two]; exact hc.symm.pow_right 2
  have hnS : n = t*s^2 := by dsimp [n]; ring
  have hnT : n = t*(s*s) := mul_comm _ _
  apply descent_inputs_of_common
  intro B hB hSB
  obtain ⟨A,h⟩ := (spectral_iff_exists_isSpectrum n B).mp hSB
  have hBpos := Finset.card_pos.mpr hB
  have hBcap : B.card ≤ n := (Finset.card_le_univ _).trans (ZMod.card n).le
  by_cases htd : t ∣ B.card
  · by_cases hsd : s ∣ B.card
    · by_cases hs2d : s^2 ∣ B.card
      · have hnd : n ∣ B.card := by
          simpa only [n,pow_two] using (hc.pow_left 2).mul_dvd_of_dvd_of_dvd hs2d htd
        exact common_complement_of_card_one_or_full B
          (Or.inr (le_antisymm hBcap (Nat.le_of_dvd hBpos hnd)))
      · have hcap := spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hs B A h hs2d
        have hdiv := hc.mul_dvd_of_dvd_of_dvd hsd htd
        have hsz : B.card = s*t := le_antisymm (by simpa only [mul_comm t s] using hcap)
          (Nat.le_of_dvd hBpos hdiv)
        have hcube : ¬s^3 ∣ n := by
          intro hd
          apply hs.coprime_iff_not_dvd.mp hc
          rw [show s^3 = (s*s)*s by ring] at hd
          exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hs.pos hs.pos) hd
        exact common_complement_prime_coindex hs B (by rw [hsz]; ring) hcube
    · have hcap := card_le_of_missing_primePower_size (e := 2) hnS hs B A h hsd
      exact spectral_to_common_on_saturated_projection (e := 2) hnS hs B
        (le_antisymm hcap (Nat.le_of_dvd hBpos htd)) hsd
  · by_cases ht3 : 3 ≤ t
    · exact common_of_odd_singleton_forget hnT ht ht3 htcs B hB hSB htd
        (lower_prime_square_periodic_descent_inputs hs)
    · have ht2 : t = 2 := by have hh := ht.two_le; omega
      subst t
      by_cases hsd : s ∣ B.card
      · by_cases hs2d : s^2 ∣ B.card
        · have hn : n = (s*s)*2^1 := by dsimp [n]
          have hcap := card_le_of_missing_primePower_size (e := 1) hn Nat.prime_two B A h htd
          exact spectral_to_common_on_saturated_projection (e := 1) hn Nat.prime_two B
            (le_antisymm hcap (Nat.le_of_dvd hBpos (by simpa only [pow_two] using hs2d))) htd
        · have hcap := spectral_card_le_cofactor_mul_of_primeSquare_not_dvd hs B A h hs2d
          obtain ⟨k,hk⟩ := hsd
          have hk2 : k ≤ 2 := Nat.le_of_mul_le_mul_left (by
            simpa only [← hk,mul_comm s 2] using hcap) hs.pos
          have hk0 : k ≠ 0 := by intro he; exact hBpos.ne' (by rw [hk,he,mul_zero])
          have hkne : k ≠ 2 := by
            intro he
            exact htd (by rw [hk,he]; exact Nat.dvd_mul_left _ _)
          have hsz : B.card = s := by rw [hk,show k=1 by omega,mul_one]
          exact common_complement_odd_prime_double_of_eq (show n = s^2*2 by dsimp [n]; ring) hs
            (Nat.prime_two.coprime_iff_not_dvd.mp hc.symm) B hsz
      · have hcap := card_le_of_missing_primePower_size (e := 2) hnS hs B A h hsd
        have hne : B.card ≠ 2 := by
          intro hh
          exact htd (hh.symm ▸ dvd_refl 2)
        exact common_complement_of_card_one_or_full B (Or.inl (by omega))

/-- Unconditional lower spectral-to-tiling and common complements on
s²t. This combines existing prime-square bounds and complement lemmas
with the verified odd-singleton projection, including the even cases. -/
theorem lower_prime_square_singleton_periodic_descent_inputs {s t : ℕ}
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t) :
    PeriodicDescentInputs (s^2*t) := by
  simpa only [pow_two] using prime_square_packets_composite hs ht hst

theorem tiles_of_spectral_prime_square_singleton {s t : ℕ}
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hst : s ≠ t)
    (A : Finset (ZMod (s^2*t))) (hA : A.Nonempty) (h : Spectral _ A) : Tiles _ A :=
  (lower_prime_square_singleton_periodic_descent_inputs hs ht hst).spectralTile A hA h

end FugledeP2Q2R

#print axioms FugledeP2Q2R.lower_prime_square_spectral_card_cases
#print axioms FugledeP2Q2R.lower_prime_square_periodic_descent_inputs
#print axioms FugledeP2Q2R.lower_prime_square_singleton_periodic_descent_inputs
#print axioms FugledeP2Q2R.tiles_of_spectral_prime_square_singleton
