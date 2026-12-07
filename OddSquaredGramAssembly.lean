module

public import OddSquaredProjection

/-! Assembly of the row-block projection from the dephased spectral columns
in the manuscript's odd-prime-square coordinate removal. -/

public section

open Polynomial

namespace FugledeP2Q2R

open Matrix

noncomputable def squareColumnMask {J κ : Type*} [DecidableEq J] [DecidableEq κ]
    (col : κ → J) (k : J) : Matrix κ κ ℂ :=
  Matrix.diagonal fun x => if col x = k then 1 else 0

noncomputable def squareClassGram {ι J κ : Type*} [Fintype κ] [DecidableEq J]
    (col : κ → J) (W : Matrix ι κ ℂ) (k : J) : Matrix ι ι ℂ :=
  fun a b => ∑ x, if col x = k then W a x * star (W b x) else 0

noncomputable def squareRowBlock {ι J : Type*} [DecidableEq J]
    (row : ι → J) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun a b => if row a = row b then M a b else 0

noncomputable def squareRowOffBlock {ι J : Type*} [DecidableEq J]
    (row : ι → J) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun a b => if row a = row b then 0 else M a b

private theorem squareColumnMask_idem {J κ : Type*} [Fintype κ] [DecidableEq J]
    [DecidableEq κ] (col : κ → J) (k : J) :
    squareColumnMask col k * squareColumnMask col k = squareColumnMask col k := by
  rw [squareColumnMask, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp

private theorem squareColumnMask_star {J κ : Type*} [DecidableEq J] [DecidableEq κ]
    (col : κ → J) (k : J) :
    (squareColumnMask col k)ᴴ = squareColumnMask col k := by
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases h : col x = k <;> simp [squareColumnMask, h]
  · simp [squareColumnMask, hxy, Ne.symm hxy]

private theorem squareClassGram_eq {ι J κ : Type*} [Fintype κ] [DecidableEq J]
    [DecidableEq κ] (col : κ → J) (W : Matrix ι κ ℂ) (k : J) :
    squareClassGram col W k =
      (W * squareColumnMask col k) * (W * squareColumnMask col k)ᴴ := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [squareClassGram, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro x _
  simp only [squareColumnMask, Matrix.mul_diagonal]
  split <;> simp

private theorem squareClassGram_star {ι J κ : Type*} [Fintype κ] [DecidableEq J]
    (col : κ → J) (W : Matrix ι κ ℂ) (k : J) :
    (squareClassGram col W k)ᴴ = squareClassGram col W k := by
  classical
  rw [squareClassGram_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The Gram of a rephased coarse column class is exactly the sum of
the block-diagonal parts of the fine Grams. Row phases cancel within each
block; between blocks their orthogonality cancels the common entry. -/
theorem square_dephased_gram_is_row_block_sum
    {ι J K κ : Type*} [Fintype K] [Fintype κ] [DecidableEq J] [DecidableEq K]
    (row : ι → J) (col : κ → K) (phase : J → K → ℂ) (W U : Matrix ι κ ℂ)
    (hU : ∀ a x, U a x = phase (row a) (col x) * W a x)
    (hunit : ∀ i k, phase i k * star (phase i k) = 1)
    (horth : ∀ i j, i ≠ j → ∑ k, phase i k * star (phase j k) = 0)
    (hconst : ∀ a b, row a ≠ row b → ∀ k l,
      squareClassGram col W k a b = squareClassGram col W l a b) :
    U * Uᴴ = ∑ k, squareRowBlock row (squareClassGram col W k) := by
  classical
  ext a b
  have hem : (U * Uᴴ) a b = ∑ k,
      (phase (row a) k * star (phase (row b) k)) * squareClassGram col W k a b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, squareClassGram, Finset.mul_sum]
    rw [← Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (col x)]
    · simp only [hU, star_mul, ite_true]
      ring
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  rw [hem, Matrix.sum_apply]
  by_cases hab : row a = row b
  · simp only [squareRowBlock, hab, ite_true, hunit, one_mul]
  · have hr : (∑ k, squareRowBlock row (squareClassGram col W k) a b) = 0 := by
      simp [squareRowBlock, hab]
    rw [hr]
    cases isEmpty_or_nonempty K with
    | inl he => simp
    | inr hn =>
      let k₀ := Classical.choice hn
      simp_rw [hconst a b hab _ k₀]
      rw [← Finset.sum_mul, horth _ _ hab, zero_mul]

private theorem block_diagonal_phase_commute
    {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι → J) (S : Matrix ι ι ℂ) (z : J → ℂ)
    (hS : ∀ a b, row a ≠ row b → S a b = 0) :
    S * Matrix.diagonal (z ∘ row) = Matrix.diagonal (z ∘ row) * S := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
  by_cases hab : row a = row b
  · rw [hab, mul_comm]
  · simp [hS a b hab]

/-- No positivity API is needed for the support identity: the columns of each
fine class are already in the image of the dephased coarse projection, and
their rephasing commutes with that block-diagonal projection. -/
theorem square_gram_supported_by_row_block_sum
    {ι J K κ : Type*} [Fintype ι] [Fintype K] [Fintype κ]
    [DecidableEq J] [DecidableEq K] [DecidableEq κ]
    (row : ι → J) (col : κ → K) (phase : J → K → ℂ) (W U : Matrix ι κ ℂ)
    (m : ℂ) (hm : star m = m)
    (hU : ∀ a x, U a x = phase (row a) (col x) * W a x)
    (hunit : ∀ i k, phase i k * star (phase i k) = 1)
    (hcol : Uᴴ * U = m • (1 : Matrix κ κ ℂ))
    (hS : ∀ a b, row a ≠ row b → (U * Uᴴ) a b = 0)
    (k : K) :
    let S := U * Uᴴ
    let Q := squareClassGram col W k
    S * S = m • S ∧ Q * Q = m • Q ∧
    S * squareRowOffBlock row Q = m • squareRowOffBlock row Q ∧
      squareRowOffBlock row Q * S = m • squareRowOffBlock row Q := by
  classical
  let S := U * Uᴴ
  let P := squareColumnMask col k
  let V := W * P
  let E := Matrix.diagonal fun a => phase (row a) k
  let E' := Matrix.diagonal fun a => star (phase (row a) k)
  let Q := squareClassGram col W k
  change S * S = m • S ∧ Q * Q = m • Q ∧
    S * squareRowOffBlock row Q = m • squareRowOffBlock row Q ∧
      squareRowOffBlock row Q * S = m • squareRowOffBlock row Q
  have hSU : S * U = m • U := by
    change (U * Uᴴ) * U = m • U
    rw [Matrix.mul_assoc, hcol, Matrix.mul_smul, Matrix.mul_one]
  have hES : S * E' = E' * S :=
    block_diagonal_phase_commute row S (fun i => star (phase i k)) hS
  have hEE' : E' * E = 1 := by
    change Matrix.diagonal (fun a => star (phase (row a) k)) *
      Matrix.diagonal (fun a => phase (row a) k) = _
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    rw [mul_comm, hunit]
  have hEU : U * P = E * V := by
    ext a x
    simp only [P, V, E, squareColumnMask, Matrix.mul_diagonal, Matrix.diagonal_mul, hU]
    by_cases hx : col x = k <;> simp [hx]
  have hEV : V = E' * (U * P) := by
    rw [hEU, ← Matrix.mul_assoc, hEE']
    simp
  have hSV : S * V = m • V := by
    calc
      S * V = S * (E' * (U * P)) := congrArg (S * ·) hEV
      _ = E' * (S * (U * P)) := by rw [← Matrix.mul_assoc, hES, Matrix.mul_assoc]
      _ = E' * ((m • U) * P) := by rw [← Matrix.mul_assoc S U P, hSU]
      _ = m • V := by rw [Matrix.smul_mul, Matrix.mul_smul, ← hEV]
  have hE' : (E')ᴴ = E := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [E', E]
    · simp [E', E, h, Ne.symm h]
  have hEE : E * E' = 1 := by
    change Matrix.diagonal (fun a => phase (row a) k) *
      Matrix.diagonal (fun a => star (phase (row a) k)) = _
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact hunit _ _
  have hVP : Vᴴ * V = m • P := by
    rw [hEV, Matrix.conjTranspose_mul, hE', Matrix.mul_assoc,
      ← Matrix.mul_assoc E, hEE, Matrix.one_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hcol, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    change m • (Pᴴ * P) = m • P
    dsimp only [P]
    rw [squareColumnMask_star, squareColumnMask_idem]
  have hVPP : V * P = V := by
    change (W * P) * P = W * P
    rw [Matrix.mul_assoc]
    dsimp only [P]
    rw [squareColumnMask_idem]
  have hQ : Q = V * Vᴴ := squareClassGram_eq _ _ _
  have hSQ : S * Q = m • Q := by rw [hQ, ← Matrix.mul_assoc, hSV, Matrix.smul_mul]
  have hSoff : S * squareRowOffBlock row Q = m • squareRowOffBlock row Q := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply]
    by_cases hab : row a = row b
    · rw [squareRowOffBlock, ite_eq_left hab, smul_zero]
      apply Finset.sum_eq_zero
      intro z _
      by_cases haz : row a = row z
      · have hzb := haz.symm.trans hab
        simp [squareRowOffBlock, hzb]
      · have hz : S a z = 0 := hS a z haz
        rw [hz]
        simp
    · have hh := congrArg (fun M : Matrix ι ι ℂ => M a b) hSQ
      rw [Matrix.mul_apply, Matrix.smul_apply] at hh
      rw [squareRowOffBlock, ite_eq_right hab, ← hh]
      apply Finset.sum_congr rfl
      intro z _
      by_cases haz : row a = row z
      · have hzb : row z ≠ row b := by rwa [← haz]
        simp [squareRowOffBlock, hzb]
      · have hz : S a z = 0 := hS a z haz
        rw [hz]
        simp
  have hSstar : Sᴴ = S := by
    simp [S, Matrix.conjTranspose_mul]
  have hOffstar : (squareRowOffBlock row Q)ᴴ = squareRowOffBlock row Q := by
    have hQs : Qᴴ = Q := squareClassGram_star _ _ _
    ext a b
    by_cases h : row a = row b
    · change star (if row b = row a then 0 else Q b a) = (if row a = row b then 0 else Q a b)
      rw [ite_eq_left h, ite_eq_left h.symm, star_zero]
    · change star (if row b = row a then 0 else Q b a) = (if row a = row b then 0 else Q a b)
      rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      exact congrArg (fun M : Matrix ι ι ℂ => M a b) hQs
  refine ⟨?_, ?_, hSoff, ?_⟩
  · change S * (U * Uᴴ) = m • (U * Uᴴ)
    rw [← Matrix.mul_assoc, hSU, Matrix.smul_mul]
  · rw [hQ, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVP, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc V P, hVPP]
  · simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hOffstar, hSstar, hm]
      using congrArg Matrix.conjTranspose hSoff


open FugledeAudit

private theorem std_character_unit {n : ℕ} [NeZero n] (a : ZMod n) :
    ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
  rw [std_character_star, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem square_std_character_nat {p : ℕ} [NeZero p] [NeZero (p * p)] (j : ℕ) :
    ZMod.stdAddChar ((p * j : ℕ) : ZMod (p * p)) =
      ZMod.stdAddChar (j : ZMod p) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ZMod.toCircle_natCast, Nat.cast_mul, Nat.cast_mul]
  congr 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

private theorem square_phase_reduction {p : ℕ} [NeZero p] [NeZero (p * p)]
    (i : ZMod (p * p)) (k : ℕ) :
    ZMod.stdAddChar (i * ((p : ZMod (p * p)) * (k : ZMod (p * p)))) =
      ZMod.stdAddChar ((ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) i) * (k : ZMod p)) := by
  have hi : (i.val : ZMod (p * p)) = i := ZMod.natCast_zmod_val i
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  conv_lhs => rw [← hi]
  simpa only [Nat.cast_mul, mul_left_comm] using square_std_character_nat (p := p) (i.val * k)

private theorem square_phase_orthogonal {p : ℕ} [NeZero p] (hp : p.Prime)
    (i j : ZMod p) (h : i ≠ j) :
    ∑ k : Fin p, ZMod.stdAddChar (i * (k.val : ZMod p)) *
      star (ZMod.stdAddChar (j * (k.val : ZMod p))) = 0 := by
  have hd : i - j ≠ 0 := sub_ne_zero.mpr h
  have hf (k : Fin p) :
      ZMod.stdAddChar (i * (k.val : ZMod p)) *
        star (ZMod.stdAddChar (j * (k.val : ZMod p))) =
      ZMod.stdAddChar (i - j) ^ k.val := by
    rw [std_character_star, ← AddChar.map_add_eq_mul]
    have he : ZMod.stdAddChar (i - j) ^ k.val =
        ZMod.stdAddChar ((k.val : ZMod p) * (i - j)) := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    rw [he]
    congr 1
    ring
  simp_rw [hf]
  simpa only [Fin.sum_univ_eq_sum_range] using
    (standard_character_nonzero_primitive p hp (i - j) hd).geom_sum_eq_zero hp.one_lt

private def squareHighDigit {p : ℕ} (hp : p.Prime) (j : Fin (p * p)) : Fin p :=
  ⟨j.val / p, (Nat.div_lt_iff_lt_mul hp.pos).2 j.isLt⟩

private theorem square_label_iff {p : ℕ} (hp : p.Prime) (j : Fin (p * p))
    (g k : Fin p) :
    j.val = g.val + p * k.val ↔ j.val % p = g.val ∧ squareHighDigit hp j = k := by
  constructor
  · intro hj
    constructor
    · rw [hj, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt g.isLt]
    · apply Fin.ext
      change j.val / p = k.val
      rw [hj, add_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt g.isLt, add_zero]
  · rintro ⟨hg, hk⟩
    have hk' : j.val / p = k.val := congrArg Fin.val hk
    simpa only [hg, hk'] using (Nat.mod_add_div j.val p).symm


private theorem square_const_on_subtype
    {κ V : Type*} [Fintype κ] [AddCommMonoid V] (low : κ → Prop) [DecidablePred low]
    (high : κ → Prop) [DecidablePred high] (w : κ → V) :
    (∑ x : Subtype low, if high x.val then w x.val else 0) =
      ∑ x, if low x ∧ high x then w x else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter low) (by simp)
    (fun x => if high x then w x else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hl : low x <;> simp [hl]

/-- The off-block square relation for the cofactor Gram of an actual fine
spectral column class, in the original physical row basis. -/
theorem primeSquare_cofactor_gram_relations
    {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H] [NeZero ((p * p) * H)]
    (hp : p.Prime) (hc : (p * p).Coprime H)
    (A L : Finset (ZMod ((p * p) * H))) (h : IsCyclicSpectralPair A L)
    (g : Fin p) :
    let row := fun a : A =>
      ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (physicalCRT (p * p) H a.val).1
    let Q : Fin p → Matrix A A ℂ := fun k a b =>
      ∑ ξ : L, if (dualCRT (p * p) H ξ.val).1.val = g.val + p * k.val then
        ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
          ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2)) else 0
    ∀ a b, row a ≠ row b →
      (p : ℂ) * (squareRowOffBlock row (Q g) * squareRowOffBlock row (Q g)) a b =
        ((A.card : ℂ) * ((p : ℂ) - 2)) * squareRowOffBlock row (Q g) a b := by
  classical
  let I (a : A) := (physicalCRT (p * p) H a.val).1
  let row (a : A) := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (I a)
  let j (ξ : L) : Fin (p * p) := ⟨(dualCRT (p * p) H ξ.val).1.val, ZMod.val_lt _⟩
  let C := {ξ : L // (j ξ).val % p = g.val}
  let col (ξ : C) := squareHighDigit hp (j ξ.val)
  let phase (i : ZMod p) (k : Fin p) := ZMod.stdAddChar (i * (k.val : ZMod p))
  let W : Matrix A C ℂ := fun a ξ =>
    ZMod.stdAddChar ((dualCRT (p * p) H ξ.val.val).2 * (physicalCRT (p * p) H a.val).2)
  let U : Matrix A C ℂ := fun a ξ => phase (row a) (col ξ) * W a ξ
  let Q := squareClassGram col W
  have hQr (k : Fin p) (a b : A) : Q k a b =
      ∑ ξ : L, if (j ξ).val = g.val + p * k.val then
        ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
          ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2)) else 0 := by
    simp only [Q, squareClassGram, W, std_character_star]
    simp_rw [← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add, ← sub_eq_add_neg]
    let w (ξ : L) := ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
      ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2))
    refine (square_const_on_subtype (fun ξ : L => (j ξ).val % p = g.val)
      (fun ξ : L => squareHighDigit hp (j ξ) = k) w).trans ?_
    apply Finset.sum_congr rfl
    intro ξ _
    simp only [square_label_iff hp (j ξ) g k, w]
  have hconst a b (hab : row a ≠ row b) (k l : Fin p) : Q k a b = Q l a b := by
    rw [hQr, hQr]
    apply primeSquare_classwise_cofactor_gram_constant hp hc A L h a b _ g k l
    simpa only [map_sub, sub_ne_zero] using hab
  have hunit i k : phase i k * star (phase i k) = 1 := std_character_unit _
  have hUg : U * Uᴴ = ∑ k, squareRowBlock row (Q k) :=
    square_dephased_gram_is_row_block_sum row col phase W U (fun _ _ => rfl) hunit
      (square_phase_orthogonal hp) hconst
  have hUentry (a : A) (ξ : C) : (restrictedFourierMatrix L A) a ξ.val =
      ZMod.stdAddChar (I a * (g.val : ZMod (p * p))) * U a ξ := by
    have hj : (j ξ.val).val = g.val + p * (col ξ).val :=
      (square_label_iff hp _ _ _).mpr ⟨ξ.property, rfl⟩
    have hlabel : (dualCRT (p * p) H ξ.val.val).1 =
        (g.val : ZMod (p * p)) + (p : ZMod (p * p)) * ((col ξ).val : ZMod (p * p)) := by
      rw [← ZMod.natCast_zmod_val (dualCRT (p * p) H ξ.val.val).1]
      change (((j ξ.val).val : ℕ) : ZMod (p * p)) = _
      rw [hj, Nat.cast_add, Nat.cast_mul]
    change cyclicFourierEntry ξ.val.val a.val = _
    rw [show cyclicFourierEntry ξ.val.val a.val = cyclicFourierEntry a.val ξ.val.val
      by simp only [cyclicFourierEntry, mul_comm]]
    rw [cyclic_fourier_crt_pairing (p * p) H hc]
    change ZMod.stdAddChar (I a * (dualCRT (p * p) H ξ.val.val).1) * _ = _
    rw [hlabel, mul_add, AddChar.map_add_eq_mul, square_phase_reduction]
    simp only [U, W, phase, row]
    rw [mul_assoc, mul_comm (physicalCRT (p * p) H a.val).2]
  have hUcol : Uᴴ * U = (A.card : ℂ) • (1 : Matrix C C ℂ) := by
    ext ξ μ
    have he := congrArg (fun M : Matrix L L ℂ => M ξ.val μ.val)
      (spectral_pair_column_gram L A (spectral_pair_swap A L h))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply] at he ⊢
    simp_rw [hUentry, star_mul] at he
    have hterm (a : A) : star (ZMod.stdAddChar (I a * (g.val : ZMod (p * p))) * U a ξ) *
        (ZMod.stdAddChar (I a * (g.val : ZMod (p * p))) * U a μ) =
          star (U a ξ) * U a μ := by
      rw [star_mul]
      calc
        _ = (ZMod.stdAddChar (I a * (g.val : ZMod (p * p))) *
              star (ZMod.stdAddChar (I a * (g.val : ZMod (p * p))))) *
              (star (U a ξ) * U a μ) := by ring
        _ = _ := by rw [std_character_unit, one_mul]
    simp_rw [← star_mul] at he
    simp_rw [hterm] at he
    rw [← h.2.1] at he
    simpa only [Subtype.coe_inj] using he
  have hS a b (hab : row a ≠ row b) : (U * Uᴴ) a b = 0 := by
    rw [hUg, Matrix.sum_apply]
    simp [squareRowBlock, hab]
  have hs k := square_gram_supported_by_row_block_sum row col phase W U (A.card : ℂ)
    (star_natCast _) (fun _ _ => rfl) hunit hUcol hS k
  let D (k : Fin p) := squareRowBlock row (Q k)
  let B := squareRowOffBlock row (Q g)
  have hd k a b (hab : row a ≠ row b) : D k a b = 0 := by simp [D, squareRowBlock, hab]
  have hsplit k : D k + B = Q k := by
    ext a b
    by_cases hab : row a = row b
    · simp [D, B, squareRowBlock, squareRowOffBlock, hab]
    · simpa [D, B, squareRowBlock, squareRowOffBlock, hab] using (hconst a b hab k g).symm
  have hsquare k : (D k + B) * (D k + B) = (A.card : ℂ) • (D k + B) := by
    rw [hsplit]
    exact (hs k).2.1
  have hleft : (∑ k, D k) * B = (A.card : ℂ) • B := by
    rw [← hUg]
    exact (hs g).2.2.1
  have hright : B * (∑ k, D k) = (A.card : ℂ) • B := by
    rw [← hUg]
    exact (hs g).2.2.2
  have hB : B = squareRowOffBlock row (fun a b => ∑ ξ : L,
      if (j ξ).val = g.val + p * g.val then ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
          ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2)) else 0) := by
    have hQmat := Matrix.ext (hQr g)
    exact congrArg (squareRowOffBlock row) hQmat
  dsimp only
  intro a b hab
  simpa only [hB] using offBlock_square_relation p (A.card : ℂ) row D B hd hsquare hleft hright a b hab

private theorem square_cofactor_eval_zero (H : ℕ) [NeZero H] :
    (cyclotomic H ℤ).eval₂ (Int.castRingHom ℂ) (ZMod.stdAddChar (1 : ZMod H)) = 0 := by
  rw [← eval_map, map_cyclotomic]
  exact (standard_character_primitive_root (q := H)).isRoot_cyclotomic (NeZero.pos H)

private theorem square_cofactor_eval_injective (H : ℕ) [NeZero H] :
    Function.Injective (AdjoinRoot.lift (Int.castRingHom ℂ) _
      (square_cofactor_eval_zero H)) := by
  let η := ZMod.stdAddChar (1 : ZMod H)
  let f := cyclotomic H ℤ
  apply (injective_iff_map_eq_zero _).2
  intro x
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.lift_mk, AdjoinRoot.mk_eq_zero]
  intro hz
  rw [cyclotomic_eq_minpoly (standard_character_primitive_root (q := H)) (NeZero.pos H)]
  exact minpoly.isIntegrallyClosed_dvd (standard_character_primitive_root.isIntegral (NeZero.pos H)) hz

/-- The actual off-block cofactor correlations vanish before the high
physical and low spectral digit fold, provided the odd prime is absent
from the cardinality. The iteration is in the integral cofactor ring. -/
theorem primeSquare_cofactor_gram_offBlock_zero
    {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H] [NeZero ((p * p) * H)]
    (hp : p.Prime) (hodd : 3 ≤ p) (hc : (p * p).Coprime H)
    (A L : Finset (ZMod ((p * p) * H))) (h : IsCyclicSpectralPair A L)
    (hm : ¬p ∣ A.card) (g k : Fin p) (a b : A)
    (hab : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
      ((physicalCRT (p * p) H a.val).1 - (physicalCRT (p * p) H b.val).1) ≠ 0) :
    (∑ ξ : L, if (dualCRT (p * p) H ξ.val).1.val = g.val + p * k.val then
      ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
        ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2)) else 0) = 0 := by
  classical
  rw [primeSquare_classwise_cofactor_gram_constant hp hc A L h a b hab g k g]
  let R := AdjoinRoot (cyclotomic H ℤ)
  let r : R := AdjoinRoot.root (cyclotomic H ℤ)
  let φ : R →+* ℂ := AdjoinRoot.lift (Int.castRingHom ℂ) _ (square_cofactor_eval_zero H)
  have hφ : Function.Injective φ := square_cofactor_eval_injective H
  let row (a : A) := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (physicalCRT (p * p) H a.val).1
  let B : Matrix A A R := fun a b =>
    if row a = row b then 0 else
      ∑ ξ : L, if (dualCRT (p * p) H ξ.val).1.val = g.val + p * g.val then
        r ^ (((dualCRT (p * p) H ξ.val).2 *
          ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2)).val) else 0
  let Q : Matrix A A ℂ := fun a b =>
    ∑ ξ : L, if (dualCRT (p * p) H ξ.val).1.val = g.val + p * g.val then
      ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
        ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2)) else 0
  have hmap : B.map φ = squareRowOffBlock row Q := by
    ext a b
    change φ (B a b) = squareRowOffBlock row Q a b
    by_cases hrow : row a = row b
    · simp only [B, squareRowOffBlock, hrow, ite_true, map_zero]
    · simp only [B, squareRowOffBlock, hrow, ite_false, map_sum, Q]
      apply Finset.sum_congr rfl
      intro ξ _
      split_ifs
      · rw [map_pow]
        rw [show φ r = ZMod.stdAddChar (1 : ZMod H) from AdjoinRoot.lift_root _,
          ← AddChar.map_nsmul_eq_pow]
        simp
      · exact map_zero φ
  have hcop : IsCoprime (p : ℤ) ((A.card : ℤ) * ((p : ℤ) - 2)) := by
    have h₁ : p.Coprime A.card := hp.coprime_iff_not_dvd.mpr hm
    have h₂ : p.Coprime (p - 2) := hp.coprime_iff_not_dvd.mpr (fun hd =>
      (not_le_of_gt (by omega : p - 2 < p)) (Nat.le_of_dvd (by omega) hd))
    exact (Nat.Coprime.isCoprime h₁).mul_right
      (by simpa [Nat.cast_sub (by omega : 2 ≤ p)] using Nat.Coprime.isCoprime h₂)
  have hzero : B = 0 := by
    apply offBlock_adic_vanishing (AdjoinRoot.powerBasis' (cyclotomic.monic H ℤ)).basis
      hp.one_lt _ hcop row B
    · intro a b hrow
      simp [B, hrow]
    · intro a b hrow
      apply hφ
      have he := primeSquare_cofactor_gram_relations hp hc A L h g a b hrow
      have hcst (n : ℕ) : φ (n : R) = (n : ℂ) := map_natCast φ n
      have htwo : φ (2 : R) = (2 : ℂ) := hcst 2
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat,
        map_mul, map_sub, hcst, htwo]
      change (p : ℂ) * ((B * B).map φ) a b =
        ((A.card : ℂ) * ((p : ℂ) - 2)) * (B.map φ) a b
      rw [Matrix.map_mul, hmap]
      exact he
  have he := congrArg (fun M : Matrix A A R => φ (M a b)) hzero
  change (B.map φ) a b = φ 0 at he
  rw [hmap, map_zero, squareRowOffBlock, ite_eq_right (by simpa only [row, map_sub, sub_ne_zero] using hab)] at he
  exact he


/-- Fold the physical square coordinate by discarding its low digit. -/
def squareFoldPhysical {p H : ℕ} [NeZero p] (a : ZMod ((p * p) * H)) :
    ZMod p × ZMod H :=
  (((physicalCRT (p * p) H a).1.val / p : ℕ), (physicalCRT (p * p) H a).2)

/-- Fold the dual square coordinate by retaining its low digit. -/
def squareFoldDual {p H : ℕ} (ξ : ZMod ((p * p) * H)) :
    ZMod p × ZMod H :=
  (ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (dualCRT (p * p) H ξ).1,
    (dualCRT (p * p) H ξ).2)

@[simp] theorem squareFoldPhysical_snd {p H : ℕ} [NeZero p]
    (a : ZMod ((p * p) * H)) :
    (squareFoldPhysical a).2 = (physicalCRT (p * p) H a).2 := by unfold squareFoldPhysical; rfl

@[simp] theorem squareFoldDual_snd {p H : ℕ} (ξ : ZMod ((p * p) * H)) :
    (squareFoldDual ξ).2 = (dualCRT (p * p) H ξ).2 := by unfold squareFoldDual; rfl

private theorem square_cast_low {p : ℕ} [NeZero p] [NeZero (p * p)] (x : ZMod (p * p)) :
    (ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) x).val = x.val % p := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private theorem square_decompose_low_high {p : ℕ} [NeZero (p * p)] (x : ZMod (p * p)) :
    x = (x.val % p : ℕ) + (p : ZMod (p * p)) * (x.val / p : ℕ) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- The folded Fourier rows are orthogonal. Both points are taken from the
original spectral pair, so this does not assume that the folded maps
are injective. -/
theorem primeSquare_fold_row_orthogonal
    {p H : ℕ} [NeZero p] [NeZero (p * p)] [NeZero H] [NeZero ((p * p) * H)]
    (hp : p.Prime) (hodd : 3 ≤ p) (hc : (p * p).Coprime H)
    (A L : Finset (ZMod ((p * p) * H))) (h : IsCyclicSpectralPair A L)
    (hm : ¬p ∣ A.card) (a b : A) (hne : a ≠ b) :
    ∑ ξ : L, ZMod.stdAddChar
        ((squareFoldDual ξ.val).1 * ((squareFoldPhysical a.val).1 - (squareFoldPhysical b.val).1)) *
      ZMod.stdAddChar
        ((squareFoldDual ξ.val).2 * ((squareFoldPhysical a.val).2 - (squareFoldPhysical b.val).2)) = 0 := by
  classical
  let i (a : A) := (physicalCRT (p * p) H a.val).1
  let low (a : A) := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (i a)
  let j (ξ : L) : Fin (p * p) := ⟨(dualCRT (p * p) H ξ.val).1.val, ZMod.val_lt _⟩
  let g (ξ : L) : Fin p := ⟨(j ξ).val % p, Nat.mod_lt _ hp.pos⟩
  let k (ξ : L) : Fin p := squareHighDigit hp (j ξ)
  let v (t : Fin p) := ZMod.stdAddChar ((t.val : ZMod p) *
    ((squareFoldPhysical a.val).1 - (squareFoldPhysical b.val).1))
  let w (ξ : L) := ZMod.stdAddChar ((dualCRT (p * p) H ξ.val).2 *
    ((physicalCRT (p * p) H a.val).2 - (physicalCRT (p * p) H b.val).2))
  have hv (ξ : L) : ZMod.stdAddChar
      ((squareFoldDual ξ.val).1 * ((squareFoldPhysical a.val).1 - (squareFoldPhysical b.val).1)) =
      v (g ξ) := by
    have he := square_cast_low ((dualCRT (p * p) H ξ.val).1)
    change (squareFoldDual ξ.val).1.val = (g ξ).val at he
    dsimp only [v]
    rw [← he, ZMod.natCast_zmod_val]
  change (∑ ξ : L, _ * w ξ) = 0
  by_cases hrow : low a = low b
  · have hlow : (i a).val % p = (i b).val % p := by
      simpa only [low, square_cast_low] using congrArg ZMod.val hrow
    have hi : i a - i b = (p : ZMod (p * p)) *
        ((Nat.cast ((i a).val / p) : ZMod (p * p)) - Nat.cast ((i b).val / p)) := by
      conv_lhs =>
        rw [square_decompose_low_high (i a), square_decompose_low_high (i b), hlow]
      ring
    have hold := (spectral_pair_swap A L h).2.2 a.val a.property b.val b.property
      (fun e => hne (Subtype.ext e))
    rw [← Finset.sum_coe_sort] at hold
    have hterm (ξ : L) : cyclicFourierEntry ξ.val (a.val - b.val) =
        ZMod.stdAddChar ((squareFoldDual ξ.val).1 *
          ((squareFoldPhysical a.val).1 - (squareFoldPhysical b.val).1)) * w ξ := by
      have hphys : physicalCRT (p * p) H (a.val - b.val) =
          physicalCRT (p * p) H a.val - physicalCRT (p * p) H b.val := by
        ext <;> simp [physicalCRT, map_sub]
      rw [show cyclicFourierEntry ξ.val (a.val - b.val) =
          cyclicFourierEntry (a.val - b.val) ξ.val by simp [cyclicFourierEntry, mul_comm],
        cyclic_fourier_crt_pairing (p * p) H hc, hphys]
      let J := (dualCRT (p * p) H ξ.val).1
      change ZMod.stdAddChar ((i a - i b) * J) * _ = _
      have hj : (i a - i b) * J =
          J * ((p : ZMod (p * p)) * Nat.cast ((i a).val / p)) -
          J * ((p : ZMod (p * p)) * Nat.cast ((i b).val / p)) := by rw [hi]; ring
      rw [hj, sub_eq_add_neg, AddChar.map_add_eq_mul, ← std_character_star,
        square_phase_reduction, square_phase_reduction, std_character_star, ← AddChar.map_add_eq_mul]
      change _ = ZMod.stdAddChar (_ * _) * w ξ
      rw [← sub_eq_add_neg, ← mul_sub]
      congr 1
      simp only [w, mul_comm]
      rfl
    simpa only [hterm] using hold
  · have hrow' : ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) (i a - i b) ≠ 0 := by
      simpa only [map_sub, sub_ne_zero] using hrow
    simp_rw [hv]
    let f (t u : Fin p) (ξ : L) :=
      if (j ξ).val = t.val + p * u.val then w ξ else 0
    have hf (ξ : L) : v (g ξ) * w ξ = ∑ t : Fin p, ∑ u : Fin p, v t * f t u ξ := by
      symm
      rw [Finset.sum_eq_single (g ξ)]
      · rw [Finset.sum_eq_single (k ξ)]
        · have hlabel : (j ξ).val = (g ξ).val + p * (k ξ).val :=
            (square_label_iff hp _ _ _).mpr ⟨rfl, rfl⟩
          simp only [f, hlabel, ite_true]
        · intro u _ hu
          have hh : (j ξ).val ≠ (g ξ).val + p * u.val := fun he =>
            hu ((square_label_iff hp _ _ _).mp he).2.symm
          simp [f, hh]
        · simp
      · intro t _ ht
        apply Finset.sum_eq_zero
        intro u _
        have hh : (j ξ).val ≠ t.val + p * u.val := fun he =>
          ht (Fin.ext ((square_label_iff hp _ _ _).mp he).1.symm)
        simp [f, hh]
      · simp
    simp_rw [hf, Finset.sum_comm (s := (Finset.univ : Finset L))]
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro u _
    rw [← Finset.mul_sum]
    have hz : ∑ ξ : L, f t u ξ = 0 :=
      primeSquare_cofactor_gram_offBlock_zero hp hodd hc A L h hm t u a b hrow'
    rw [hz, mul_zero]

end FugledeP2Q2R
