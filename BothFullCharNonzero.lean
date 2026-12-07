module

public import BothFullLowZero
public import BothFullCharProjection
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Characteristic-Q projection without a singleton zero. The projected
multiplicities are constant modulo Q inside each singleton layer. -/

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

/-- Modulo q, a shift of a quotient fiber does not change its count when
every quotient order not dividing the shift is hit by a lifted zero. -/
theorem quotient_fiber_counts_invariant_of_cyclotomic_rows {n M q s : ℕ}
    [NeZero n] [NeZero M] (hq : Nat.Prime q) (hc : ¬q ∣ M) (hM : M ∣ n)
    (A : Finset (ZMod n))
    (hmode : ∀ d : ℕ, d ∣ M → (¬d ∣ s) →
      ∃ j : ℕ, cyclotomic (q ^ j * d) ℤ ∣ maskPolynomial A)
    (x : ZMod M) :
    (residueCount hM A (x + (s : ZMod M)) : ZMod q) =
      (residueCount hM A x : ZMod q) := by
  classical
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  let f := ZMod.castHom hM (ZMod M)
  let F (k : ℕ) : K[X] := ∑ a ∈ A, X ^ ((f a + (k : ZMod M)).val)
  have hMne : (M : K) ≠ 0 := fun hn => hc ((CharP.cast_eq_zero_iff K q M).mp hn)
  let : NeZero (M : K) := ⟨hMne⟩
  have hdeg (k : ℕ) : (F k).natDegree < M := by
    have hle : (F k).natDegree ≤ M - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro a _
      rw [natDegree_X_pow]
      have h := (f a + (k : ZMod M)).val_lt
      omega
    have hm := NeZero.pos M
    omega
  have hval (k : ℕ) (a : ZMod n) : (f a + (k : ZMod M)).val = (a.val + k) % M := by
    have hf : f a = (a.val : ZMod M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
    rw [hf, ← Nat.cast_add, ZMod.val_natCast]
  have heval (k : ℕ) (b : K) (hb : b ^ M = 1) :
      (F k).eval b = b ^ k * ((maskPolynomial A).map (Int.castRingHom K)).eval b := by
    have hpw (a : ZMod n) :
        b ^ ((a.val + k) % M) = b ^ a.val * b ^ k := by
      calc
        _ = b ^ ((a.val + k) % M + M * ((a.val + k) / M)) := by
          rw [pow_add, pow_mul, hb, one_pow, mul_one]
        _ = _ := by rw [Nat.mod_add_div, pow_add]
    simp only [F, hval, maskPolynomial, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
      eval_finsetSum, eval_pow, eval_X, hpw, mul_comm]
    rw [Finset.mul_sum]
  have hcoal (b : K) (hb : b ^ M = 1) : (F s).eval b = (F 0).eval b := by
    rw [heval s b hb, heval 0 b hb, pow_zero, one_mul]
    let d := orderOf b
    have hd : d ∣ M := orderOf_dvd_of_pow_eq_one hb
    by_cases hds : d ∣ s
    · rw [((IsPrimitiveRoot.orderOf b).pow_eq_one_iff_dvd s).mpr hds, one_mul]
    · have hdq : ¬q ∣ d := fun hh => hc (hh.trans hd)
      let : NeZero (d : K) := ⟨fun hn => hdq ((CharP.cast_eq_zero_iff K q d).mp hn)⟩
      obtain ⟨j,G,hG⟩ := hmode d hd hds
      have hr : (cyclotomic (q ^ j * d) K).IsRoot b :=
        isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr (IsPrimitiveRoot.orderOf b)
      have hh : ((maskPolynomial A).map (Int.castRingHom K)).eval b = 0 := by
        rw [hG, Polynomial.map_mul, Polynomial.map_cyclotomic_int, eval_mul, hr, zero_mul]
      rw [hh, mul_zero]
  have he : F s = F 0 := by
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K M
    apply eq_of_natDegree_lt_card_of_eval_eq (F s) (F 0)
      (f := fun i : Fin M => z ^ i.val)
    · intro i j h
      exact Fin.ext (hz.pow_inj i.isLt j.isLt h)
    · intro i
      apply hcoal
      rw [← pow_mul, mul_comm i.val M, pow_mul, hz.pow_eq_one, one_pow]
    · simpa only [Fintype.card_fin, max_lt_iff] using And.intro (hdeg s) (hdeg 0)
  have hcoeff (k : ℕ) (y : ZMod M) :
      (F k).coeff y.val = (residueCount hM A (y - (k : ZMod M)) : K) := by
    have hcond (a : ZMod n) :
        y.val = (f a + (k : ZMod M)).val ↔ f a = y - (k : ZMod M) := by
      constructor
      · intro hh
        exact eq_sub_of_add_eq (ZMod.val_injective M hh).symm
      · intro hh
        rw [hh, sub_add_cancel]
    simp only [F, finsetSum_coeff, coeff_X_pow, hcond]
    rw [← Finset.sum_filter]
    simp [residueCount, f]
  have hh := congrArg (fun G : K[X] => G.coeff (x + (s : ZMod M)).val) he
  rw [hcoeff, hcoeff, add_sub_cancel_right, Nat.cast_zero, sub_zero] at hh
  apply FaithfulSMul.algebraMap_injective (ZMod q) K
  simpa only [map_natCast] using hh.symm

/-- Invariance under one residue shift implies invariance throughout
each fiber of reduction to that divisor. -/
theorem quotient_fiber_counts_constant_on_layer_of_invariance
    {n M q r : ℕ} [NeZero M] (hM : M ∣ n) (hr : r ∣ M)
    (A : Finset (ZMod n))
    (hper : ∀ x : ZMod M,
      (residueCount hM A (x + (r : ZMod M)) : ZMod q) = (residueCount hM A x : ZMod q))
    (x y : ZMod M)
    (hxy : ZMod.castHom hr (ZMod r) x = ZMod.castHom hr (ZMod r) y) :
    (residueCount hM A x : ZMod q) = (residueCount hM A y : ZMod q) := by
  have hd0 : ZMod.castHom hr (ZMod r) (y - x) = 0 := by rw [map_sub, hxy, sub_self]
  have hdv : r ∣ (y - x).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rwa [← map_natCast (ZMod.castHom hr (ZMod r)), ZMod.natCast_zmod_val]
  obtain ⟨j,hj⟩ := hdv
  have he : y = x + j • (r : ZMod M) := by
    have hcast : y - x = (↑(r * j) : ZMod M) := by rw [← hj, ZMod.natCast_zmod_val]
    rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul] at hcast
    calc
      y = x + (y - x) := by rw [add_sub_cancel]
      _ = _ := by rw [hcast]
  have hi (i : ℕ) :
      (residueCount hM A (x + i • (r : ZMod M)) : ZMod q) =
        (residueCount hM A x : ZMod q) := by
    induction i with
    | zero => simp
    | succ i hI => rw [succ_nsmul, ← add_assoc, hper, hI]
  exact (hi j).symm.trans (by rw [← he])

/-- The four lifted non-singleton orders suffice to make projected
multiplicities modulo Q independent of the full P coordinate in each
fixed R layer. No zero at order R is assumed. -/
theorem PsquareR_projection_Q_counts_constant_on_R_layer {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (_hPR : P ≠ R) (hQR : Q ≠ R)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hPmode : cyclotomic P ℤ ∣ maskPolynomial B)
    (hPQmode : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hrow : (cyclotomic (P * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q ^ 2 * R) ℤ ∣ maskPolynomial B))
    (hd : P ^ 2 * R ∣ P ^ 2 * Q ^ 2 * R)
    (x y : ZMod (P ^ 2 * R))
    (hxy : ZMod.castHom (Nat.dvd_mul_left R (P ^ 2)) (ZMod R) x =
      ZMod.castHom (Nat.dvd_mul_left R (P ^ 2)) (ZMod R) y) :
    (residueCount hd B x : ZMod Q) = (residueCount hd B y : ZMod Q) := by
  let : NeZero (P ^ 2 * R) := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) hR.ne_zero⟩
  refine quotient_fiber_counts_constant_on_layer_of_invariance hd
    (Nat.dvd_mul_left R (P ^ 2)) B (fun z => ?_) x y hxy
  refine quotient_fiber_counts_invariant_of_cyclotomic_rows hQ ?_ hd B ?_ z
  · intro hh
    rcases hQ.dvd_mul.mp hh with hh | hh
    · exact hPQ (((Nat.dvd_prime hP).mp (hQ.dvd_of_dvd_pow hh)).resolve_left hQ.ne_one).symm
    · exact hQR (((Nat.dvd_prime hR).mp hh).resolve_left hQ.ne_one)
  · intro d hd' h1
    obtain ⟨u,v,hu,hv,rfl⟩ := dvd_mul.mp hd'
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hP).mp hu
    rcases (Nat.dvd_prime hR).mp hv with ho | ho
    · subst v
      interval_cases i
      · exact (h1 (by simp)).elim
      · exact ⟨0, by simpa only [pow_zero, pow_one, one_mul, mul_one] using hPmode⟩
      · exact ⟨2, by simpa only [mul_one, mul_comm (Q ^ 2)] using hPQmode⟩
    · subst v
      interval_cases i
      · exact (h1 (by simp)).elim
      · rcases hrow with he | he | he
        · exact ⟨0, by simpa only [pow_zero, pow_one, one_mul] using he⟩
        · refine ⟨1,?_⟩
          rwa [show Q ^ 1 * (P ^ 1 * R) = P * Q * R by ring]
        · refine ⟨2,?_⟩
          rwa [show Q ^ 2 * (P ^ 1 * R) = P * Q ^ 2 * R by ring]
      · refine ⟨2,?_⟩
        rwa [show Q ^ 2 * (P ^ 2 * R) = P ^ 2 * Q ^ 2 * R by ring]

/-- In the large-cardinality signature, even if neither singleton
order is zero, either A already has a Q-period or the Q-reduced
projected B-counts are constant in each R layer. -/
theorem Q_period_or_projection_invariance_of_large_card {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card)
    (hAtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hAlowP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hBlowP : cyclotomic P ℤ ∣ maskPolynomial B)
    (hBlowQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hd : P ^ 2 * R ∣ P ^ 2 * Q ^ 2 * R) :
    (∀ a ∈ A, a + (((P ^ 2 * Q ^ 2 * R) / Q : ℕ) : ZMod (P ^ 2 * Q ^ 2 * R)) ∈ A) ∨
    (∀ x y : ZMod (P ^ 2 * R),
      ZMod.castHom (Nat.dvd_mul_left R (P ^ 2)) (ZMod R) x =
        ZMod.castHom (Nat.dvd_mul_left R (P ^ 2)) (ZMod R) y →
      (residueCount hd B x : ZMod Q) = (residueCount hd B y : ZMod Q)) := by
  rcases mixed_row_zero_or_Q_period_of_both_top_zero_large hP hQ hR hPQ hPR hQR
    A B h hPval hQval hlarge hAtop hAlowP hBlowQ with hper | hrow
  · exact Or.inl hper
  · right
    have hBmixed := (both_double_square_modes_of_large_card hP hQ hR hPQ hPR hQR
      A B h hPval hQval hlarge).2
    exact PsquareR_projection_Q_counts_constant_on_R_layer hP hQ hR hPQ hPR hQR
      B hBlowP hBmixed hBtop hrow hd

/-- The general prime-square coset bound, formulated for the actual
quotient fibers of projection that deletes the square coordinate. -/
theorem residueCount_le_prime_of_square_quotient {n M q : ℕ} [NeZero n]
    (hq : Nat.Prime q) (hn : n = (q * q) * M)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hval : ¬q ^ 2 ∣ A.card) (hd : M ∣ n) (x : ZMod M) :
    residueCount hd B x ≤ q := by
  classical
  subst n
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (q * q) := ⟨mul_ne_zero hq.ne_zero hq.ne_zero⟩
  let : NeZero M := ⟨right_ne_zero_of_mul (NeZero.ne ((q * q) * M))⟩
  let j : Fin M := ⟨x.val, x.val_lt⟩
  let f := ZMod.castHom hd (ZMod M)
  have hf (b : ZMod ((q * q) * M)) : (scaledDigits (q * q) M b).2 = j ↔ f b = x := by
    have hv : (f b).val = b.val % M := by
      conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.val_natCast]
    constructor
    · intro he
      apply ZMod.val_injective M
      rw [hv]
      exact congrArg Fin.val he
    · intro he
      apply Fin.ext
      change b.val % M = x.val
      rw [← hv, he]
  have hc : (actualSlice B j).card = residueCount hd B x := by
    unfold actualSlice residueCount
    rw [Finset.card_image_of_injOn]
    · simp only [hf, f]
    · intro a ha b hb he
      apply (scaledDigits (q * q) M).injective
      exact Prod.ext he (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
  let embed : ZMod (q * q) →+ ZMod ((q * q) * M) :=
    { toFun := scaledPoint (q * q) M
      map_zero' := by simp [scaledPoint]
      map_add' := scaledPoint_add }
  rw [← hc]
  apply card_le_prime_in_spectral_square_coset hq A B h hval embed
    scaledPoint_injective (j.val : ZMod ((q * q) * M)) (actualSlice B j)
  intro y hy
  exact (mem_actualSlice_iff B y j).mp hy

/-- A nonzero reduced count in a layer is an actual count strictly
between zero and q, and every fiber in that layer has exactly that count. -/
theorem exact_positive_counts_of_nonzero_Q_residue_in_layer {n M q r : ℕ}
    [NeZero n] (hq : Nat.Prime q) (hn : n = (q * q) * M)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hval : ¬q ^ 2 ∣ A.card) (hd : M ∣ n) (hr : r ∣ M)
    (x : ZMod M) (hx : (residueCount hd B x : ZMod q) ≠ 0)
    (hconst : ∀ y : ZMod M,
      ZMod.castHom hr (ZMod r) x = ZMod.castHom hr (ZMod r) y →
      (residueCount hd B x : ZMod q) = (residueCount hd B y : ZMod q)) :
    0 < residueCount hd B x ∧ residueCount hd B x < q ∧
      ∀ y : ZMod M, ZMod.castHom hr (ZMod r) x = ZMod.castHom hr (ZMod r) y →
        residueCount hd B y = residueCount hd B x := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have hxpos : 0 < residueCount hd B x := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hx
    exact hx rfl
  have hlt (z : ZMod M) (hz : (residueCount hd B z : ZMod q) ≠ 0) :
      residueCount hd B z < q := by
    have hle := residueCount_le_prime_of_square_quotient hq hn A B h hval hd z
    apply lt_of_le_of_ne hle
    intro he
    rw [he, ZMod.natCast_self] at hz
    exact hz rfl
  refine ⟨hxpos,hlt x hx,?_⟩
  intro y hy
  have he := hconst y hy
  have hyne := fun hn => hx (he.trans hn)
  have hv := congrArg ZMod.val he.symm
  rw [ZMod.val_natCast_of_lt (hlt y hyne), ZMod.val_natCast_of_lt (hlt x hx)] at hv
  exact hv

/-- A projected layer with a nonzero reduced count, or else a genuine
period of the full set. -/
theorem active_fiber_count_or_prime_period {n M q r : ℕ} [NeZero n]
    (hq : Nat.Prime q) (hn : n = (q * q) * M)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hval : ¬q ^ 2 ∣ A.card)
    (hhigh : ¬cyclotomic (q ^ 2) ℤ ∣ maskPolynomial A) (hd : M ∣ n) (hr : r ∣ M)
    (hconst : ∀ x y : ZMod M,
      ZMod.castHom hr (ZMod r) x = ZMod.castHom hr (ZMod r) y →
      (residueCount hd B x : ZMod q) = (residueCount hd B y : ZMod q)) :
    (∀ b ∈ B, b + ((M * q : ℕ) : ZMod n) ∈ B) ∨
      ∃ x : ZMod M, 0 < residueCount hd B x ∧ residueCount hd B x < q ∧
        ∀ y : ZMod M, ZMod.castHom hr (ZMod r) x = ZMod.castHom hr (ZMod r) y →
          residueCount hd B y = residueCount hd B x := by
  classical
  by_cases hall : ∀ x : ZMod M, (residueCount hd B x : ZMod q) = 0
  · left
    have hn' : n = (M * q) * q := hn.trans (by ring)
    exact prime_period_of_divisible_fibers hq hn' A B h hhigh hd
      (fun x => (ZMod.natCast_eq_zero_iff _ _).mp (hall x))
  · right
    push Not at hall
    obtain ⟨x,hx⟩ := hall
    exact ⟨x,exact_positive_counts_of_nonzero_Q_residue_in_layer hq hn
      A B h hval hd hr x hx (fun y => hconst x y)⟩

private theorem full_cast_fiber_card {M r k : ℕ} [NeZero M] [NeZero r] [NeZero k]
    (he : M = r * k) (hr : r ∣ M) (z : ZMod r) :
    (Finset.univ.filter (fun x : ZMod M => ZMod.castHom hr (ZMod r) x = z)).card = k := by
  classical
  subst M
  have hc : (fiberPreimage (k := k) ({z} : Finset (ZMod r))).card = k := by
    simp [card_fiberPreimage]
  rw [fiberPreimage_eq_filter] at hc
  simpa only [Finset.mem_singleton] using hc

/-- Counting a physical singleton layer by the tower of cyclic
projections gives (number of quotient locations) × (their common mass). -/
theorem singleton_mass_of_constant_quotient_fibers {n M r k : ℕ}
    [NeZero M] [NeZero r] [NeZero k] (he : M = r * k)
    (hd : M ∣ n) (hr : r ∣ M) (A : Finset (ZMod n))
    (z : ZMod r) (c : ℕ)
    (hconst : ∀ y : ZMod M, ZMod.castHom hr (ZMod r) y = z →
      residueCount hd A y = c) :
    residueCount (hr.trans hd) A z = k * c := by
  classical
  let f := ZMod.castHom hd (ZMod M)
  let g := ZMod.castHom hr (ZMod r)
  let h := ZMod.castHom (hr.trans hd) (ZMod r)
  let S := A.filter (fun a => h a = z)
  let T := Finset.univ.filter (fun y : ZMod M => g y = z)
  have hcomp (a : ZMod n) : g (f a) = h a :=
    DFunLike.congr_fun (ZMod.castHom_comp hr hd) a
  have hin (a : ZMod n) (ha : a ∈ S) : f a ∈ T := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (hcomp a).trans (Finset.mem_filter.mp ha).2⟩
  have heq (y : ZMod M) (hy : y ∈ T) :
      (S.filter (fun a => f a = y)).card = residueCount hd A y := by
    have hyz := (Finset.mem_filter.mp hy).2
    congr 1
    ext a
    constructor
    · intro ha
      obtain ⟨ha,haf⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,haf⟩
    · intro ha
      obtain ⟨ha,haf⟩ := Finset.mem_filter.mp ha
      have haz : h a = z := by rw [← hcomp, haf, hyz]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,haz⟩,haf⟩
  change S.card = k * c
  calc
    _ = ∑ y ∈ T, (S.filter (fun a => f a = y)).card :=
      Finset.card_eq_sum_card_fiberwise hin
    _ = ∑ _ ∈ T, c := Finset.sum_congr rfl
      (fun y hy => (heq y hy).trans (hconst y (Finset.mem_filter.mp hy).2))
    _ = k * c := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change T.card * c = k * c
      rw [show T.card = k from full_cast_fiber_card he hr z]

/-- One singleton layer whose mass is not divisible by q forbids all
orders q^j*r, provided the whole size is divisible by q. This uses
characteristic q, not a characteristic-zero trace comparison. -/
theorem all_R_mixed_modes_missing_of_nondivisible_layer {n q r : ℕ} [NeZero n]
    (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q ≠ r)
    (hd : r ∣ n) (B : Finset (ZMod n)) (hcard : q ∣ B.card)
    (z : ZMod r) (hn : ¬q ∣ residueCount hd B z) (j : ℕ) :
    ¬cyclotomic (q ^ j * r) ℤ ∣ maskPolynomial B := by
  let : NeZero r := ⟨hr.ne_zero⟩
  intro hz
  apply hn
  exact quotient_fiber_counts_dvd_of_cyclotomic_rows hq
    (fun hh => hqr (((Nat.dvd_prime hr).mp hh).resolve_left hq.ne_one))
    hd B hcard
    (fun d hdiv h1 => ⟨j, by rw [((Nat.dvd_prime hr).mp hdiv).resolve_left h1]; exact hz⟩) z

private theorem addOrder_dvd_of_cofactor_cast_zero {n m k : ℕ} [NeZero n]
    (hn : n = m * k) (x : ZMod n)
    (hx : ZMod.castHom (hn ▸ Nat.dvd_mul_right m k) (ZMod m) x = 0) :
    addOrderOf x ∣ k := by
  subst n
  exact addOrderOf_dvd_right_factor_of_cast_eq_zero x hx

/-- If the dual mask forbids every order q^j*r, two points with
the same full p-coordinate must share the singleton coordinate. -/
theorem same_full_P_forces_same_R_of_missing_R_row {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hmiss : ∀ j : ℕ, ¬cyclotomic (Q ^ j * R) ℤ ∣ maskPolynomial B)
    (hp : P ^ 2 ∣ P ^ 2 * Q ^ 2 * R) (hr : R ∣ P ^ 2 * Q ^ 2 * R)
    (a b : ZMod (P ^ 2 * Q ^ 2 * R)) (ha : a ∈ A) (hb : b ∈ A)
    (hab : ZMod.castHom hp (ZMod (P ^ 2)) a = ZMod.castHom hp (ZMod (P ^ 2)) b) :
    ZMod.castHom hr (ZMod R) a = ZMod.castHom hr (ZMod R) b := by
  classical
  by_contra hne
  let x := a - b
  have hx : ZMod.castHom hp (ZMod (P ^ 2)) x = 0 := by rw [map_sub, hab, sub_self]
  have hxd : addOrderOf x ∣ Q ^ 2 * R := addOrder_dvd_of_cofactor_cast_zero
    (by ring : P ^ 2 * Q ^ 2 * R = P ^ 2 * (Q ^ 2 * R)) x hx
  have hxR : ZMod.castHom hr (ZMod R) x ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    exact hne
  have hRd : R ∣ addOrderOf x := by
    have ho : addOrderOf (ZMod.castHom hr (ZMod R) x) = R := by
      have hd : addOrderOf (ZMod.castHom hr (ZMod R) x) ∣ R :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      exact ((Nat.dvd_prime hR).mp hd).resolve_left
        (fun he => hxR (AddMonoid.addOrderOf_eq_one_iff.mp he))
    conv_lhs => rw [← ho]
    exact addOrderOf_map_dvd (ZMod.castHom hr (ZMod R)).toAddMonoidHom x
  obtain ⟨u,v,hu,hv,ho⟩ := dvd_mul.mp hxd
  have heq : v = R := by
    refine ((Nat.dvd_prime hR).mp hv).resolve_left ?_
    intro hh
    rw [ho, hh, mul_one] at hRd
    exact hQR (((Nat.dvd_prime hQ).mp (hR.dvd_of_dvd_pow (hRd.trans hu))).resolve_left hR.ne_one).symm
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hQ).mp hu
  have horder : addOrderOf (a - b) = Q ^ j * R := by rw [show a - b = x from rfl,ho,hj,heq]
  have habne : a ≠ b := fun he => hne (congrArg (ZMod.castHom hr (ZMod R)) he)
  exact hmiss j (by simpa only [horder] using isSpectrum_difference_forces_cyclotomic B A h a ha b hb habne)

private theorem square_mode_not_dvd_of_low_mode_and_card {n q : ℕ}
    (hq : Nat.Prime q) (A : Finset (ZMod n)) (hval : ¬q ^ 2 ∣ A.card)
    (hlow : cyclotomic q ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (q ^ 2) ℤ ∣ maskPolynomial A := by
  intro hhigh
  apply hval
  have hdiv := card_dvd_of_prime_power_modes hq A {0, 1} (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hlow
    · simpa using hhigh)
  simpa using hdiv

/-- Positive fibers everywhere in one quotient R-layer give an actual point
above every full squared-prime coordinate in that layer. -/
theorem full_P_coverage_of_positive_PsquareR_layer {P Q R : ℕ}
    (hP : Nat.Prime P) (hR : Nat.Prime R) (hPR : P ≠ R)
    (A : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (hd : P ^ 2 * R ∣ P ^ 2 * Q ^ 2 * R)
    (hp : P ^ 2 ∣ P ^ 2 * Q ^ 2 * R) (hr : R ∣ P ^ 2 * Q ^ 2 * R)
    (z : ZMod R)
    (hpositive : ∀ y : ZMod (P ^ 2 * R),
      ZMod.castHom (Nat.dvd_mul_left R (P ^ 2)) (ZMod R) y = z →
      0 < residueCount hd A y)
    (u : ZMod (P ^ 2)) :
    ∃ a ∈ A, ZMod.castHom hp (ZMod (P ^ 2)) a = u ∧
      ZMod.castHom hr (ZMod R) a = z := by
  classical
  have hcop : (P ^ 2).Coprime R := by
    simpa only [pow_one] using Nat.coprime_pow_primes 2 1 hP hR hPR
  let e := ZMod.chineseRemainder hcop
  let gP := ZMod.castHom (Nat.dvd_mul_right (P ^ 2) R) (ZMod (P ^ 2))
  let gR := ZMod.castHom (Nat.dvd_mul_left R (P ^ 2)) (ZMod R)
  let f := ZMod.castHom hd (ZMod (P ^ 2 * R))
  let y := e.symm (u, z)
  have hy : e y = (u, z) := e.apply_symm_apply _
  have hyP : gP y = u := by
    have he : gP = (RingHom.fst (ZMod (P ^ 2)) (ZMod R)).comp e.toRingHom :=
      RingHom.ext_zmod _ _
    exact (DFunLike.congr_fun he y).trans (congrArg Prod.fst hy)
  have hyR : gR y = z := by
    have he : gR = (RingHom.snd (ZMod (P ^ 2)) (ZMod R)).comp e.toRingHom :=
      RingHom.ext_zmod _ _
    exact (DFunLike.congr_fun he y).trans (congrArg Prod.snd hy)
  have hpos := hpositive y hyR
  change 0 < (A.filter (fun a => f a = y)).card at hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨ha, haf⟩ := Finset.mem_filter.mp ha
  refine ⟨a,ha,?_,?_⟩
  · have he : ZMod.castHom hp (ZMod (P ^ 2)) = gP.comp f := RingHom.ext_zmod _ _
    exact (DFunLike.congr_fun he a).trans ((congrArg gP haf).trans hyP)
  · have he : ZMod.castHom hr (ZMod R) = gR.comp f := RingHom.ext_zmod _ _
    exact (DFunLike.congr_fun he a).trans ((congrArg gR haf).trans hyR)

/-- In the large both-top-zero signature, with both pure low orders on
both sides, one side has a genuine Q-period. Without either period,
A would sit in its own active R-layer, contradicting Q divisibility
of its total cardinality. No assumption at order R is needed. -/
theorem Q_periodic_side_of_both_top_zero_large_with_all_low_modes
    {P Q R : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card)
    (hAtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hAlowP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hAlowQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hBlowP : cyclotomic P ℤ ∣ maskPolynomial B)
    (hBlowQ : cyclotomic Q ℤ ∣ maskPolynomial B) :
    let n := P ^ 2 * Q ^ 2 * R
    let t : ZMod n := (n / Q : ℕ)
    (∀ a ∈ A, a + t ∈ A) ∨ (∀ b ∈ B, b + t ∈ B) := by
  let n := P ^ 2 * Q ^ 2 * R
  let m := P ^ 2 * R
  let : NeZero (P ^ 2) := ⟨pow_ne_zero _ hP.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) hR.ne_zero⟩
  let hrm : R ∣ m := Nat.dvd_mul_left R (P ^ 2)
  let hrn : R ∣ n := Nat.dvd_mul_left R (P ^ 2 * Q ^ 2)
  have hd : m ∣ n := ⟨Q ^ 2, by dsimp [m,n]; ring⟩
  have hp : P ^ 2 ∣ n := ⟨Q ^ 2 * R, by dsimp [n]; ring⟩
  have hn : n = (Q * Q) * m := by dsimp [m,n]; ring
  have ht : n / Q = m * Q := by
    have hen : n = (m * Q) * Q := hn.trans (by ring)
    exact (congrArg (fun v => v / Q) hen).trans (Nat.mul_div_cancel _ hQ.pos)
  change (∀ a ∈ A, a + ((n / Q : ℕ) : ZMod n) ∈ A) ∨
    (∀ b ∈ B, b + ((n / Q : ℕ) : ZMod n) ∈ B)
  have hPvalB : ¬P ^ 2 ∣ B.card := h.1.symm ▸ hPval
  have hQvalB : ¬Q ^ 2 ∣ B.card := h.1.symm ▸ hQval
  have hlargeB : P * Q * R < B.card := h.1.symm ▸ hlarge
  rcases Q_period_or_projection_invariance_of_large_card hP hQ hR hPQ hPR hQR
    A B h hPval hQval hlarge hAtop hBtop hAlowP hBlowP hBlowQ hd with hperA | hconstB
  · exact Or.inl hperA
  rcases Q_period_or_projection_invariance_of_large_card hP hQ hR hPQ hPR hQR
    B A (isSpectrum_swap h) hPvalB hQvalB hlargeB hBtop hAtop hBlowP hAlowP hAlowQ hd
    with hperB | hconstA
  · exact Or.inr hperB
  rcases active_fiber_count_or_prime_period hQ hn A B h hQval
    (square_mode_not_dvd_of_low_mode_and_card hQ A hQval hAlowQ) hd hrm hconstB
    with hperB | ⟨b, hbpos, hblt, hbconst⟩
  · exact Or.inr (ht.symm ▸ hperB)
  rcases active_fiber_count_or_prime_period hQ hn B A (isSpectrum_swap h) hQvalB
    (square_mode_not_dvd_of_low_mode_and_card hQ B hQvalB hBlowQ) hd hrm hconstA
    with hperA | ⟨a, hapos, halt, haconst⟩
  · exact Or.inl (ht.symm ▸ hperA)
  let zB := ZMod.castHom hrm (ZMod R) b
  let zA := ZMod.castHom hrm (ZMod R) a
  have hmass := singleton_mass_of_constant_quotient_fibers (k := P ^ 2)
    (by dsimp [m]; ring : m = R * P ^ 2) hd hrm B zB _ (fun y hy => hbconst y hy.symm)
  have hBcard : Q ∣ B.card :=
    prime_dvd_card_of_pure_cyclotomic_mode (j := 0) hQ B (by simpa using hBlowQ)
  have hnd : ¬Q ∣ residueCount hrn B zB := by
    rw [hmass]
    intro hc
    rcases hQ.dvd_mul.mp hc with hQP | hQc
    · exact hPQ (((Nat.dvd_prime hP).mp (hQ.dvd_of_dvd_pow hQP)).resolve_left hQ.ne_one).symm
    · exact (Nat.not_dvd_of_pos_of_lt hbpos hblt) hQc
  have hmiss := all_R_mixed_modes_missing_of_nondivisible_layer hQ hR hQR hrn B hBcard zB hnd
  have hsingle : ∀ a' ∈ A, ZMod.castHom hrn (ZMod R) a' = zA := by
    intro a' ha'
    obtain ⟨c,hc,hcP,hcR⟩ := full_P_coverage_of_positive_PsquareR_layer hP hR hPR
      A hd hp hrn zA (fun y hy => (haconst y hy.symm).symm ▸ hapos)
      (ZMod.castHom hp (ZMod (P ^ 2)) a')
    exact (same_full_P_forces_same_R_of_missing_R_row hQ hR hQR A B (isSpectrum_swap h)
      hmiss hp hrn a' c ha' hc hcP.symm).trans hcR
  have hmassA := singleton_mass_of_constant_quotient_fibers (k := P ^ 2)
    (by dsimp [m]; ring : m = R * P ^ 2) hd hrm A zA _ (fun y hy => haconst y hy.symm)
  have hsame : residueCount hrn A zA = A.card := by
    unfold residueCount
    rw [Finset.filter_true_of_mem hsingle]
  have hAcard : Q ∣ A.card := h.1 ▸ hBcard
  rw [← hsame, hmassA] at hAcard
  rcases hQ.dvd_mul.mp hAcard with hQP | hQa
  · exact (hPQ (((Nat.dvd_prime hP).mp (hQ.dvd_of_dvd_pow hQP)).resolve_left hQ.ne_one).symm).elim
  · exact ((Nat.not_dvd_of_pos_of_lt hapos halt) hQa).elim

/-- Above the balanced size and below both square-prime valuations, two
primitive mask zeros force an actual order-P or order-Q period on one
side of the spectral pair. -/
theorem periodic_side_of_both_top_zero_large {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hPval : ¬P ^ 2 ∣ A.card) (hQval : ¬Q ^ 2 ∣ A.card)
    (hlarge : P * Q * R < A.card)
    (hAtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hBtop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B) :
    let n := P ^ 2 * Q ^ 2 * R
    let s : ZMod n := (n / P : ℕ)
    let t : ZMod n := (n / Q : ℕ)
    (∀ a ∈ A, a + s ∈ A) ∨ (∀ a ∈ A, a + t ∈ A) ∨
      (∀ b ∈ B, b + s ∈ B) ∨ (∀ b ∈ B, b + t ∈ B) := by
  dsimp only
  rcases both_top_zero_large_card_periodic_or_low_modes hP hQ hR hPQ hPR hQR A B h
    hPval hQval hlarge hAtop hBtop with ha | ha | hb | hb | ⟨haP,haQ,hbP,hbQ⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr hb))
  · rcases Q_periodic_side_of_both_top_zero_large_with_all_low_modes hP hQ hR hPQ hPR hQR
      A B h hPval hQval hlarge hAtop hBtop haP haQ hbP hbQ with ha | hb
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inr hb))

end FugledeP2Q2R

#print axioms FugledeP2Q2R.Q_periodic_side_of_both_top_zero_large_with_all_low_modes

#print axioms FugledeP2Q2R.periodic_side_of_both_top_zero_large
