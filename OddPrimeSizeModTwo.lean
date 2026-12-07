module

public import CyclotomicMask
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

public section
open scoped BigOperators
open Polynomial
namespace FugledeP2Q2R

theorem cyclotomic_double_eq_charTwo {n : ℕ} (hn : ¬ 2 ∣ n) :
    cyclotomic (n*2) (ZMod 2) = cyclotomic n (ZMod 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod 2) hn)

noncomputable def residueParityMask {N : ℕ} (n : ℕ) (A : Finset (ZMod N)) :
    Polynomial (ZMod 2) := ∑ a ∈ A, X^(a.val % n)

private theorem cyclotomic_dvd_sub_residue_power (n k : ℕ) :
    cyclotomic n (ZMod 2) ∣ ((X : Polynomial (ZMod 2))^k - X^(k%n)) := by
  let X₂ : Polynomial (ZMod 2) := X
  have hd : X₂^n - 1 ∣ X₂^(n*(k/n)) - 1 := by
    simpa only [one_pow,pow_mul] using sub_dvd_pow_sub_pow (X₂^n) 1 (k/n)
  apply (cyclotomic.dvd_X_pow_sub_one n (ZMod 2)).trans
  have he : X₂^k - X₂^(k%n) = X₂^(k%n)*(X₂^(n*(k/n))-1) := by
    rw [mul_sub,mul_one,← pow_add,Nat.mod_add_div]
  rw [he]
  exact dvd_mul_of_dvd_right hd _

/-- Stripping the order-two part of an actual cyclotomic zero after reducing
the finite-set mask to characteristic two and its exponents mod n. -/
theorem cyclotomic_dvd_residueParityMask {N n : ℕ} (hn : ¬2 ∣ n) (A : Finset (ZMod N))
    (h : cyclotomic n ℤ ∣ maskPolynomial A ∨ cyclotomic (n*2) ℤ ∣ maskPolynomial A) :
    cyclotomic n (ZMod 2) ∣ residueParityMask n A := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  have hmap : cyclotomic n (ZMod 2) ∣ (maskPolynomial A).map f := by
    rcases h with h | h
    · have hh := (Polynomial.mapRingHom f).map_dvd h
      change (cyclotomic n ℤ).map f ∣ (maskPolynomial A).map f at hh
      simpa only [map_cyclotomic] using hh
    · have hh := (Polynomial.mapRingHom f).map_dvd h
      change (cyclotomic (n*2) ℤ).map f ∣ (maskPolynomial A).map f at hh
      simpa only [map_cyclotomic,cyclotomic_double_eq_charTwo hn] using hh
  have hsub : cyclotomic n (ZMod 2) ∣ (maskPolynomial A).map f - residueParityMask n A := by
    simpa only [maskPolynomial,residueParityMask,Polynomial.map_sum,Polynomial.map_pow,
      Polynomial.map_X,← Finset.sum_sub_distrib] using
      (Finset.dvd_sum (s := A) (fun a _ => cyclotomic_dvd_sub_residue_power n a.val))
  exact (dvd_sub hmap hsub).trans (by simp)

/-- A finite parity mask for a prime-power mode repeats in digit blocks.
The proof compares coefficients of the geometric-sum identity. -/
theorem residueParityMask_pow_coeff_period {N p j : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod N))
    (hd : cyclotomic (p^(j+1)) (ZMod 2) ∣ residueParityMask (p^(j+1)) A)
    (k : ℕ) (hk : k+p^j < p^(j+1)) :
    (residueParityMask (p^(j+1)) A).coeff (k+p^j) =
      (residueParityMask (p^(j+1)) A).coeff k := by
  let n := p^(j+1)
  let d := p^j
  let F := residueParityMask n A
  let X₂ : Polynomial (ZMod 2) := X
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hn : 0 < n := pow_pos hp.pos _
  have hm : F.natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro a _
    rw [natDegree_X_pow]
    exact Nat.le_pred_of_lt (Nat.mod_lt a.val hn)
  obtain ⟨G,hG⟩ := hd
  change F = cyclotomic n (ZMod 2) * G at hG
  have hc : G.natDegree < d := by
    by_cases hg : G = 0
    · simpa [hg] using (pow_pos hp.pos j : 0 < p^j)
    · have hdeg : F.natDegree = d*(p-1)+G.natDegree := by
        rw [hG,natDegree_mul (cyclotomic_ne_zero _ _) hg,natDegree_cyclotomic]
        exact congrArg (· + G.natDegree) (Nat.totient_prime_pow_succ hp j)
      have hn' : n = d*p := by simp [n,d,pow_succ]
      have he : d*p = d*(p-1)+d := calc
        d*p = d*(p-1+1) := by rw [Nat.sub_add_cancel hp.one_le]
        _ = _ := by ring
      omega
  have heq : (X₂^d-1)*F = (X₂^n-1)*G := by
    rw [hG,← mul_assoc,mul_comm (X₂^d-1) (cyclotomic n (ZMod 2))]
    rw [cyclotomic_prime_pow_mul_X_pow_sub_one (ZMod 2) p j]
  have hcoef := congrArg (fun P : Polynomial (ZMod 2) => P.coeff (k+d)) heq
  have hbig : (X₂^n*G).coeff (k+d) = 0 := by
    rw [show X₂^n*G = G*X₂^n by ac_rfl]
    rw [coeff_mul_X_pow',ite_eq_right (not_le.mpr hk)]
  have hG0 : G.coeff (k+d) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  change (((X : Polynomial (ZMod 2))^d-1)*F).coeff (k+d) =
    (((X : Polynomial (ZMod 2))^n-1)*G).coeff (k+d) at hcoef
  simp only [sub_mul,one_mul,coeff_sub,coeff_X_pow_mul,hG0,sub_zero] at hcoef
  rw [show ((X : Polynomial (ZMod 2))^n*G).coeff (k+d) = 0 from hbig] at hcoef
  exact (sub_eq_zero.mp hcoef).symm

theorem residueParityMask_coeff {N : ℕ} (n k : ℕ) (A : Finset (ZMod N)) :
    (residueParityMask n A).coeff k =
      ((A.filter (fun a => a.val % n = k)).card : ZMod 2) := by
  simpa only [residueParityMask,finsetSum_coeff,coeff_X_pow,eq_comm] using
    (Finset.sum_boole (R := ZMod 2) (fun a : ZMod N => k = a.val % n) A)

theorem residueParityMask_nonzero_of_odd {N : ℕ} (n : ℕ) (A : Finset (ZMod N))
    (ha : ¬2 ∣ A.card) : residueParityMask n A ≠ 0 := by
  intro hz
  have hz' := congrArg (Polynomial.eval 1) hz
  have hadd : ((A.card : ℕ) : ZMod 2) = 0 := by
    simpa [residueParityMask,eval_finsetSum] using hz'
  exact ha ((ZMod.natCast_eq_zero_iff _ _).mp hadd)

/-- Lower the index repeatedly to its low digit, without any assumption
that the parity counts themselves are actual integer counts. -/
theorem residueParityMask_coeff_eq_low_digit {N p j : ℕ} (hp : Nat.Prime p)
    (A : Finset (ZMod N))
    (hd : cyclotomic (p^(j+1)) (ZMod 2) ∣ residueParityMask (p^(j+1)) A)
    (k : ℕ) (hk : k < p^(j+1)) :
    (residueParityMask (p^(j+1)) A).coeff k =
      (residueParityMask (p^(j+1)) A).coeff (k % p^j) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hat : k < p^j
    · rw [Nat.mod_eq_of_lt hat]
    · have hle : p^j ≤ k := Nat.le_of_not_gt hat
      have hk' : k-p^j + p^j = k := Nat.sub_add_cancel hle
      have hlt : k-p^j < k := Nat.sub_lt (pow_pos hp.pos j |>.trans_le hle)
        (pow_pos hp.pos j)
      have hmod : (k-p^j) % p^j = k % p^j := by
        conv_rhs => rw [← hk']
        exact (Nat.add_mod_right _ _).symm
      have hk'' : k-p^j + p^j < p^(j+1) := by rw [hk']; exact hk
      have hstep := residueParityMask_pow_coeff_period hp A hd (k-p^j) hk''
      rw [hk'] at hstep
      simpa only [hmod] using hstep.trans (ih _ hlt (hlt.trans hk))

theorem residueParityMask_coeff_eq_zero_of_le {N : ℕ} {n k : ℕ} (hn : 0 < n)
    (A : Finset (ZMod N)) (hk : n ≤ k) :
    (residueParityMask n A).coeff k = 0 := by
  have ha (a : ZMod N) : ¬ k = a.val % n :=
    fun h => (Nat.mod_lt a.val hn).not_ge (h ▸ hk)
  simp [residueParityMask,finsetSum_coeff,coeff_X_pow,ha]

theorem residueParityMask_coeff_nonzero_some {N n : ℕ} (hn : 0 < n)
    (A : Finset (ZMod N)) (ha : ¬2 ∣ A.card) :
    ∃ k < n, (residueParityMask n A).coeff k ≠ 0 := by
  by_contra! hz
  apply residueParityMask_nonzero_of_odd n A ha
  apply Polynomial.ext
  intro k
  rw [coeff_zero]
  by_cases hk : k < n
  · exact hz k hk
  · exact residueParityMask_coeff_eq_zero_of_le hn A (Nat.le_of_not_gt hk)

/-- A genuine p or 2p zero at the exact odd size p forces a transversal
of all low residues, even before assuming spectrality of the set. -/
theorem low_residue_transversal_of_odd_prime_size_mode {N p : ℕ} (hp : Nat.Prime p)
    (hodd : ¬2 ∣ p) (A : Finset (ZMod N)) (hs : A.card = p)
    (hz : cyclotomic p ℤ ∣ maskPolynomial A ∨ cyclotomic (p*2) ℤ ∣ maskPolynomial A) :
    Set.InjOn (fun a : ZMod N => a.val % p) (↑A : Set _) := by
  let F := residueParityMask p A
  have hdiv := cyclotomic_dvd_residueParityMask hodd A hz
  have hdiv' : cyclotomic (p^(0+1)) (ZMod 2) ∣ residueParityMask (p^(0+1)) A := by simpa using hdiv
  have ha := residueParityMask_coeff_nonzero_some hp.pos A (hs.symm ▸ hodd)
  obtain ⟨i,hi,hni⟩ := ha
  have hcoef (j : ℕ) (hj : j < p) : F.coeff j = F.coeff 0 := by
    have hh := residueParityMask_coeff_eq_low_digit hp A hdiv' j (by simpa using hj)
    simpa [F,Nat.mod_one] using hh
  have hnon : F.coeff 0 ≠ 0 := fun hh => hni ((hcoef i hi).trans hh)
  have hrange : Finset.range p ⊆ A.image (fun a : ZMod N => a.val % p) := by
    intro j hj
    let T := A.filter (fun a => a.val % p = j)
    have hTn : T.Nonempty := by
      by_contra hempty
      apply hnon
      have he := (hcoef j (Finset.mem_range.mp hj)).symm
      rw [he]
      change (residueParityMask p A).coeff j = 0
      rw [residueParityMask_coeff]
      change (T.card : ZMod 2) = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
      simp
    obtain ⟨x,hx⟩ := hTn
    obtain ⟨hxA,hxr⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨x,hxA,hxr⟩
  apply Finset.injOn_of_card_image_eq
  apply le_antisymm Finset.card_image_le
  rw [hs]
  simpa only [Finset.card_range] using Finset.card_le_card hrange

/-- At odd size p, a p² or 2p² zero forces the full projected high-digit
coset, not just a parity relation. -/
theorem high_residue_coset_of_odd_prime_size_mode {N p : ℕ} (hp : Nat.Prime p)
    (hodd : ¬2 ∣ p) (A : Finset (ZMod N)) (hs : A.card = p)
    (hz : cyclotomic (p^2) ℤ ∣ maskPolynomial A ∨ cyclotomic (p^2*2) ℤ ∣ maskPolynomial A) :
    ∃ b < p, A.image (fun a : ZMod N => a.val % p^2) =
      (Finset.range p).image (fun j => b+p*j) := by
  have hp2 : 0 < p^2 := pow_pos hp.pos _
  have ho2 : ¬2 ∣ p^2 := fun hh => hodd (Nat.prime_two.dvd_of_dvd_pow hh)
  have hd := cyclotomic_dvd_residueParityMask ho2 A hz
  obtain ⟨i,hi,hni⟩ := residueParityMask_coeff_nonzero_some hp2 A (hs.symm ▸ hodd)
  let F := residueParityMask (p^2) A
  let b := i % p
  have hb : b < p := Nat.mod_lt _ hp.pos
  have hc (k : ℕ) (hk : k < p^2) : F.coeff k = F.coeff (k%p) := by
    have hh := residueParityMask_coeff_eq_low_digit (j := 1) hp A hd k hk
    simpa [F] using hh
  have hnb : F.coeff b ≠ 0 := fun hh => hni ((hc i hi).trans hh)
  refine ⟨b,hb,?_⟩
  let g := fun j : ℕ => b+p*j
  have hsub : (Finset.range p).image g ⊆ A.image (fun a : ZMod N => a.val % p^2) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_range.mp hj
    have hg : g j < p^2 := calc
      b+p*j < p+p*j := Nat.add_lt_add_right hb _
      _ = p*(j+1) := by ring
      _ ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left p hj'
    have hmod : g j % p = b := by dsimp [g]; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    have hnz : F.coeff (g j) ≠ 0 := by rw [hc _ hg,hmod]; exact hnb
    let T := A.filter (fun a => a.val % p^2 = g j)
    have hT : T.Nonempty := by
      by_contra hn
      apply hnz
      change (residueParityMask (p^2) A).coeff (g j) = 0
      rw [residueParityMask_coeff]
      change (T.card : ZMod 2) = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
    obtain ⟨a,ha⟩ := hT
    exact Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have hg : Function.Injective g := by
    intro x y hh
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hh)
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ hg,Finset.card_range,← hs]
  exact Finset.card_image_le

end FugledeP2Q2R

#print axioms FugledeP2Q2R.cyclotomic_double_eq_charTwo
#print axioms FugledeP2Q2R.cyclotomic_dvd_residueParityMask
#print axioms FugledeP2Q2R.residueParityMask_pow_coeff_period
#print axioms FugledeP2Q2R.residueParityMask_coeff_eq_low_digit
#print axioms FugledeP2Q2R.low_residue_transversal_of_odd_prime_size_mode
#print axioms FugledeP2Q2R.high_residue_coset_of_odd_prime_size_mode
