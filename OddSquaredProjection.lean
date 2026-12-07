module

public import LiangBridge
public import SpectrumDigits
public import FugledeAudit.CoprimeCyclotomic

/-! Components specific to odd-prime-square descent. -/

public section

open Polynomial

namespace FugledeP2Q2R

/-- Rigidity of the high-digit coefficients over a coprime cyclotomic field.
Labels are allowed to repeat: applications use the actual columns as the index. -/
theorem coprime_primeSquare_labelled_coefficient_rigidity
    {ι : Type*} [Fintype ι] {p H : ℕ} [NeZero H] (hp : p.Prime)
    (hc : (p * p).Coprime H) (ω η : ℂ)
    (hω : IsPrimitiveRoot ω (p * p)) (hη : IsPrimitiveRoot η H)
    (j : ι → Fin (p * p)) (c : ι → IntermediateField.adjoin ℚ {η})
    (hz : ∑ i, (c i : ℂ) * ω ^ (j i).val = 0) :
    ∀ (g k l : Fin p),
      (∑ i, if (j i).val = g.val + p * k.val then c i else 0) =
      ∑ i, if (j i).val = g.val + p * l.val then c i else 0 := by
  classical
  let K := IntermediateField.adjoin ℚ ({η} : Set ℂ)
  let : NeZero (p * p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let P : K[X] := ∑ i, monomial (j i).val (c i)
  have hcoeff (t : ℕ) : P.coeff t = ∑ i, if (j i).val = t then c i else 0 := by
    simp [P, finsetSum_coeff, coeff_monomial]
  have hdeg : P.natDegree ≤ p * p - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by have := (j i).isLt; omega)
  have heval : aeval ω P = 0 := by simpa [P, aeval_monomial] using hz
  have hdiv : cyclotomic (p * p) K ∣ P := by
    rw [← FugledeAudit.coprime_cyclotomic_minpoly (p * p) H hc ω η hω hη]
    exact minpoly.dvd K ω heval
  obtain ⟨D, hD⟩ := hdiv
  by_cases hd0 : D = 0
  · have hp0 : P = 0 := by simp [hD, hd0]
    intro g k l
    rw [← hcoeff, ← hcoeff, hp0]
    simp
  have hcyc : (cyclotomic (p * p) K).natDegree = p * (p - 1) := by
    rw [natDegree_cyclotomic, ← pow_two, Nat.totient_prime_pow hp (by decide)]
    simp
  have hddeg : D.natDegree < p := by
    rw [hD, natDegree_mul (cyclotomic.monic _ _).ne_zero hd0, hcyc] at hdeg
    have he : p * p = p * (p - 1) + p := by
      calc
        p * p = p * (p - 1 + 1) := congrArg (p * ·) (Nat.sub_add_cancel hp.one_le).symm
        _ = _ := by rw [Nat.mul_add, mul_one]
    have hh : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    omega
  have hmono (g k : Fin p) : P.coeff (g.val + p * k.val) = D.coeff g.val := by
    rw [hD, mul_comm, ← pow_two,
      cyclotomic_prime_pow_eq_geom_sum (n := 1) hp, pow_one, Finset.mul_sum, finsetSum_coeff]
    rw [Finset.sum_eq_single k.val]
    · rw [← pow_mul, coeff_mul_X_pow']
      simp
    · intro u _ huk
      rw [← pow_mul, coeff_mul_X_pow']
      split_ifs with hu
      · apply coeff_eq_zero_of_natDegree_lt
        have huk' : u < k.val := by
          by_contra! hn
          have hlt : k.val + 1 ≤ u := by omega
          have hh := Nat.mul_le_mul_left p hlt
          rw [Nat.mul_add, mul_one] at hh
          have := g.isLt
          omega
        have hlt : u + 1 ≤ k.val := by omega
        have hh := Nat.mul_le_mul_left p hlt
        rw [Nat.mul_add, mul_one] at hh
        omega
      · rfl
    · exact fun hk => (hk (Finset.mem_range.mpr k.isLt)).elim
  intro g k l
  rw [← hcoeff, ← hcoeff, hmono, hmono]

open FugledeAudit

private theorem square_standard_character_primitive {p : ℕ} [NeZero p] [NeZero (p * p)]
    (hp : p.Prime) (d : ZMod (p * p))
    (hd : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) d ≠ 0) :
    IsPrimitiveRoot (ZMod.stdAddChar d) (p * p) := by
  have hd' : d ≠ 0 := fun h => hd (by simp [h])
  have ho : addOrderOf d = p ^ 2 := by
    refine (primeSquare_order_ne_zero hp hd').resolve_left ?_
    intro h
    exact hd (primeSquare_cast_eq_zero_of_small_order (by rw [h]))
  refine ⟨by simp [← AddChar.map_nsmul_eq_pow], ?_⟩
  intro n hn
  have hz : ZMod.stdAddChar (n • d) = ZMod.stdAddChar (0 : ZMod (p * p)) := by
    simpa only [AddChar.map_nsmul_eq_pow, AddChar.map_zero_eq_one] using hn
  have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ZMod.injective_stdAddChar hz)
  simpa only [ho, pow_two] using hdiv

/-- Application of the relative polynomial calculation to the actual square-CRT
pair. Removing the square-prime phase, the cofactor row correlations have
equal entries in all high column digits in each fixed low column digit, whenever
the two physical low row digits differ. No arithmetic on the cardinality is
needed at this stage. -/
theorem primeSquare_classwise_cofactor_gram_constant
    {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H] [NeZero ((p * p) * H)]
    (hp : p.Prime) (hc : (p * p).Coprime H)
    (A L : Finset (ZMod ((p * p) * H))) (h : IsCyclicSpectralPair A L)
    (a b : A)
    (hab : (ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
      ((physicalCRT (p * p) H a.val).1 - (physicalCRT (p * p) H b.val).1)) ≠ 0)
    (g k l : Fin p) :
    let j := fun ξ : L => (dualCRT (p * p) H ξ.val).1.val
    let w := fun ξ : L => ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
      ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2))
    (∑ ξ, if j ξ = g.val + p * k.val then w ξ else 0) =
    ∑ ξ, if j ξ = g.val + p * l.val then w ξ else 0 := by
  classical
  let d := (physicalCRT (p * p) H a.val).1 - (physicalCRT (p * p) H b.val).1
  let e := (physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2
  let j : L → Fin (p * p) := fun ξ =>
    ⟨(dualCRT (p * p) H ξ.val).1.val, ZMod.val_lt _⟩
  let c : L → IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod H)} := fun ξ =>
    ⟨ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 * e),
       standard_character_in_cyclotomic_field H _⟩
  have hn : a.val ≠ b.val := by
    intro he
    exact hab (by simp [he])
  have hz := (spectral_pair_swap A L h).2.2 a.val a.property b.val b.property hn
  rw [← Finset.sum_coe_sort] at hz
  have ht (ξ : L) :
      cyclicFourierEntry ξ.val (a.val - b.val) =
        (c ξ : ℂ) * ZMod.stdAddChar d ^ (j ξ).val := by
    have hphys : physicalCRT (p * p) H (a.val - b.val) =
        physicalCRT (p * p) H a.val - physicalCRT (p * p) H b.val := by
      ext <;> simp [physicalCRT, map_sub]
    rw [show cyclicFourierEntry ξ.val (a.val - b.val) =
        cyclicFourierEntry (a.val - b.val) ξ.val by simp [cyclicFourierEntry, mul_comm],
      cyclic_fourier_crt_pairing (p * p) H hc, hphys]
    change ZMod.stdAddChar (d * _) * ZMod.stdAddChar (e * _) = _
    dsimp only [c, j]
    rw [standard_character_mul_power]
    ac_rfl
  simp_rw [ht] at hz
  have hh := coprime_primeSquare_labelled_coefficient_rigidity hp hc
    (ZMod.stdAddChar d) (ZMod.stdAddChar (1 : ZMod H))
    (square_standard_character_primitive hp d hab)
    standard_character_primitive_root j c hz g k l
  simpa only [IntermediateField.coe_sum, apply_ite, IntermediateField.coe_zero]
    using congrArg (fun x : IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod H)} =>
      (x : ℂ)) hh

/-- Off-block part of the sum-of-squares identity in the manuscript.
The hypotheses `hSB` and `hBS` are exactly the support conditions that the
row-block projection must satisfy. The same identity works over the
integral cofactor ring before embedding in the complex numbers. -/
theorem offBlock_square_relation
    {ι J R : Type*} [Fintype ι] [DecidableEq J] [CommRing R]
    (p : ℕ) (m : R) (row : ι → J) (D : Fin p → Matrix ι ι R) (B : Matrix ι ι R)
    (hD : ∀ k a b, row a ≠ row b → D k a b = 0)
    (hQ : ∀ k, (D k + B) * (D k + B) = m • (D k + B))
    (hSB : (∑ k, D k) * B = m • B)
    (hBS : B * (∑ k, D k) = m • B)
    (a b : ι) (hab : row a ≠ row b) :
    (p : R) * (B * B) a b = (m * ((p : R) - 2)) * B a b := by
  classical
  have hDD (k : Fin p) : (D k * D k) a b = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hav : row a = row v
    · simp [hD k v b (by simpa only [hav] using hab)]
    · simp [hD k a v hav]
  have hentry (k : Fin p) :
      (D k * B) a b + (B * D k) a b + (B * B) a b = m * B a b := by
    have hz := congrArg (fun M : Matrix ι ι R => M a b) (hQ k)
    simpa only [add_mul, mul_add, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hD k a b hab, hDD, zero_add, add_zero, mul_zero, add_assoc, add_comm, add_left_comm] using hz
  have hs := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hentry k)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have hs₁ := congrArg (fun M : Matrix ι ι R => M a b) hSB
  have hs₂ := congrArg (fun M : Matrix ι ι R => M a b) hBS
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at hs₁ hs₂
  rw [hs₁, hs₂] at hs
  linear_combination hs

/-- The p-adic step in any ring with an integral basis. In particular,
`(AdjoinRoot.powerBasis' (cyclotomic.monic H ℤ)).basis` supplies such a
basis for the integral cofactor cyclotomic ring. -/
theorem offBlock_adic_vanishing
    {ι J R κ : Type*} [Fintype ι] [CommRing R]
    (basis : Module.Basis κ ℤ R) {p : ℕ} (hp : 1 < p) (e : ℤ)
    (hcop : IsCoprime (p : ℤ) e) (row : ι → J) (B : Matrix ι ι R)
    (hdiag : ∀ a b, row a = row b → B a b = 0)
    (heq : ∀ a b, row a ≠ row b →
      (p : R) * (B * B) a b = (e : R) * B a b) :
    B = 0 := by
  classical
  have hcp : IsCoprime (p : R) (e : R) := by
    simpa using hcop.map (Int.castRingHom R)
  have hpower (t : ℕ) : ∀ a b, (p : R)^t ∣ B a b := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro a b
      by_cases h : row a = row b
      · simp [hdiag a b h]
      have hterm (v : ι) : (p : R)^t ∣ B a v * B v b :=
        dvd_mul_of_dvd_left (ih a v) _
      have hh : (p : R)^t ∣ (B * B) a b := by
        rw [Matrix.mul_apply]
        exact Finset.dvd_sum fun v _ => hterm v
      have hh' : (p : R)^(t+1) ∣ (p : R) * (B * B) a b := by
        rw [pow_succ']
        exact mul_dvd_mul_left _ hh
      rw [heq a b h] at hh'
      exact hcp.pow_left.dvd_of_dvd_mul_left hh'
  ext a b
  change B a b = 0
  apply basis.repr.injective
  ext u
  rw [map_zero, Finsupp.zero_apply]
  let x := basis.repr (B a b) u
  change x = 0
  have hdiv (t : ℕ) : (p : ℤ)^t ∣ x := by
    obtain ⟨z, hz⟩ := hpower t a b
    use basis.repr z u
    dsimp only [x]
    rw [hz]
    have he : (p : R)^t * z = ((p : ℤ)^t) • z := by simp [zsmul_eq_mul]
    rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdiv (x.natAbs + 1))
  simpa only [← Int.natCast_pow, Int.natAbs_natCast] using
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self (n := x.natAbs + 1) hp)

end FugledeP2Q2R
