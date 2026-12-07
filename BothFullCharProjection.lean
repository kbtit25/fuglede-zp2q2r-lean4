module

public import BothFullLowZero
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Projecting the actual mask modulo a coprime cyclic quotient in
positive characteristic. The projected coefficients are physical integer
fiber counts, reduced only after counting. -/

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

/-- If every nontrivial order in a quotient coprime to q is hit by a zero
of the original mask after adding some q-power, and q divides the total
mass, then q divides every physical quotient fiber count. -/
theorem quotient_fiber_counts_dvd_of_cyclotomic_rows {n M q : ℕ}
    [NeZero n] [NeZero M]
    (hq : Nat.Prime q) (hc : ¬q ∣ M) (hM : M ∣ n)
    (A : Finset (ZMod n)) (hcard : q ∣ A.card)
    (hmode : ∀ d : ℕ, d ∣ M → d ≠ 1 →
      ∃ j : ℕ, cyclotomic (q ^ j * d) ℤ ∣ maskPolynomial A)
    (x : ZMod M) :
    q ∣ (A.filter (fun a => ZMod.castHom hM (ZMod M) a = x)).card := by
  classical
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  let F : K[X] := ∑ a ∈ A, X ^ (a.val % M)
  have hMne : (M : K) ≠ 0 := by
    intro hn
    exact hc ((CharP.cast_eq_zero_iff K q M).mp hn)
  let : NeZero (M : K) := ⟨hMne⟩
  have hdeg : F.natDegree ≤ M - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro a _
    rw [natDegree_X_pow]
    have h := Nat.mod_lt a.val (NeZero.pos M)
    omega
  have heval (b : K) (hb : b ^ M = 1) : F.eval b = 0 := by
    have hpw (a : ZMod n) : b ^ (a.val % M) = b ^ a.val := by
      calc
        _ = b ^ (a.val % M + M * (a.val / M)) := by
          rw [pow_add, pow_mul, hb, one_pow, mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    dsimp only [F]
    simp only [eval_finsetSum, eval_pow, eval_X, hpw]
    let d := orderOf b
    have hd : d ∣ M := orderOf_dvd_of_pow_eq_one hb
    by_cases h1 : d = 1
    · have he : b = 1 := orderOf_eq_one_iff.mp h1
      rw [he]
      simp only [one_pow, Finset.sum_const, nsmul_one, CharP.cast_eq_zero_iff K q, hcard]
    · have hdq : ¬q ∣ d := fun hh => hc (hh.trans hd)
      let : NeZero (d : K) := ⟨fun hn => hdq ((CharP.cast_eq_zero_iff K q d).mp hn)⟩
      obtain ⟨j,G,hG⟩ := hmode d hd h1
      have hr : (cyclotomic (q ^ j * d) K).IsRoot b :=
        isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr (IsPrimitiveRoot.orderOf b)
      have hf : ((maskPolynomial A).map (Int.castRingHom K)).eval b = 0 := by
        rw [hG, Polynomial.map_mul, Polynomial.map_cyclotomic_int, eval_mul, hr, zero_mul]
      simpa only [maskPolynomial, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
        eval_finsetSum, eval_pow, eval_X] using hf
  have hF : F = 0 := by
    by_contra hFne
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K M
    let S := (Finset.range M).image (fun j => z ^ j)
    have hinj : Set.InjOn (fun j => z ^ j) (↑(Finset.range M) : Set ℕ) := by
      intro i hi j hj hh
      exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hh
    have hS : S.card = M := (Finset.card_image_of_injOn hinj).trans (Finset.card_range M)
    have hroot : S.val ⊆ F.roots := by
      intro b hb
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hb)
      apply (Polynomial.mem_roots hFne).mpr
      exact heval (z ^ i) (by rw [← pow_mul, mul_comm i M, pow_mul, hz.pow_eq_one, one_pow])
    have h := Polynomial.card_le_degree_of_subset_roots hroot
    rw [hS] at h
    have hm := NeZero.pos M
    omega
  have hval (a : ZMod n) :
      (ZMod.castHom hM (ZMod M) a).val = a.val % M := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.val_natCast]
  have hcst (a : ZMod n) :
      x.val = a.val % M ↔ ZMod.castHom hM (ZMod M) a = x := by
    rw [← hval]
    exact ⟨fun h => ZMod.val_injective M h.symm, fun h => congrArg ZMod.val h.symm⟩
  have heq : F.coeff x.val =
      ((A.filter (fun a => ZMod.castHom hM (ZMod M) a = x)).card : K) := by
    simp only [F, finsetSum_coeff, coeff_X_pow, hcst]
    rw [← Finset.sum_filter]
    simp
  rw [hF, coeff_zero] at heq
  exact (CharP.cast_eq_zero_iff K q _).mp heq.symm

/-- Characteristic Q projection for the five explicit lifted modes of
the both-top-zero proof. The mixed row may be hit at any of its entries. -/
theorem Q_dvd_every_PsquareR_fiber_of_mixed_row {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hQR : Q ≠ R)
    (B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (hcard : Q ∣ B.card)
    (hRmode : cyclotomic R ℤ ∣ maskPolynomial B)
    (hPmode : cyclotomic P ℤ ∣ maskPolynomial B)
    (hPQmode : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial B)
    (hTop : cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial B)
    (hrow : (cyclotomic (P * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial B) ∨
      (cyclotomic (P * Q ^ 2 * R) ℤ ∣ maskPolynomial B))
    (hd : P ^ 2 * R ∣ P ^ 2 * Q ^ 2 * R)
    (x : ZMod (P ^ 2 * R)) :
    Q ∣ (B.filter (fun b => ZMod.castHom hd (ZMod (P ^ 2 * R)) b = x)).card := by
  let : NeZero (P ^ 2 * R) := ⟨mul_ne_zero (pow_ne_zero _ hP.ne_zero) hR.ne_zero⟩
  refine quotient_fiber_counts_dvd_of_cyclotomic_rows hQ ?_ hd B hcard ?_ x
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
      · exact ⟨0, by simpa only [pow_zero, one_mul] using hRmode⟩
      · rcases hrow with he | he | he
        · exact ⟨0, by simpa only [pow_zero, pow_one, one_mul] using he⟩
        · refine ⟨1,?_⟩
          rwa [show Q ^ 1 * (P ^ 1 * R) = P * Q * R by ring]
        · refine ⟨2,?_⟩
          rwa [show Q ^ 2 * (P ^ 1 * R) = P * Q ^ 2 * R by ring]
      · refine ⟨2,?_⟩
        rwa [show Q ^ 2 * (P ^ 2 * R) = P ^ 2 * Q ^ 2 * R by ring]

private theorem cast_zero_implies_order_dvd {n m k : ℕ} [NeZero n]
    (hn : n = m * k) (x : ZMod n)
    (hx : ZMod.castHom (hn ▸ Nat.dvd_mul_right m k) (ZMod m) x = 0) :
    addOrderOf x ∣ k := by
  subst n
  exact addOrderOf_dvd_right_factor_of_cast_eq_zero x hx

private theorem cast_zero_of_order_dvd_last_factor {M q : ℕ} [NeZero ((M * q) * q)]
    (hq : Nat.Prime q) (x : ZMod ((M * q) * q))
    (hx : addOrderOf x ∣ q) :
    ZMod.castHom (Nat.dvd_mul_right (M * q) q) (ZMod (M * q)) x = 0 := by
  have ho := addOrderOf_dvd_iff_nsmul_eq_zero.mp hx
  have hv : (M * q) * q ∣ q * x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
  have hz : M * q ∣ x.val :=
    (Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm q] using hv)
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hz

/-- If every coarse fiber contains a multiple of q points and the
spectrum forbids order-q² differences, each nonempty coarse fiber
fills its fine q-point coset. In particular the whole set is periodic. -/
theorem prime_period_of_divisible_fibers {n M q : ℕ} [NeZero n]
    (hq : Nat.Prime q) (hn : n = (M * q) * q)
    (A B : Finset (ZMod n)) (h : IsSpectrum n A B)
    (hhigh : ¬cyclotomic (q ^ 2) ℤ ∣ maskPolynomial A)
    (hd : M ∣ n)
    (hfib : ∀ x : ZMod M, q ∣ (B.filter (fun b => ZMod.castHom hd (ZMod M) b = x)).card) :
    ∀ b ∈ B, b + ((M * q : ℕ) : ZMod n) ∈ B := by
  classical
  subst n
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (M * q) := ⟨left_ne_zero_of_mul (NeZero.ne ((M * q) * q))⟩
  let f := ZMod.castHom hd (ZMod M)
  let g := ZMod.castHom (Nat.dvd_mul_right (M * q) q) (ZMod (M * q))
  intro b hb
  let S := B.filter (fun a => f a = f b)
  let T := fiberPreimage (k := q) ({g b} : Finset (ZMod (M * q)))
  have hsub : S ⊆ T := by
    intro a ha
    obtain ⟨haB,hab⟩ := Finset.mem_filter.mp ha
    have hz : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hs : addOrderOf (a - b) ∣ q ^ 2 :=
      cast_zero_implies_order_dvd (by ring : (M * q) * q = M * q ^ 2) (a - b) hz
    have ho : addOrderOf (a - b) ≠ q ^ 2 := by
      intro he
      have hne : a ≠ b := by
        intro hn
        rw [hn, sub_self, addOrderOf_zero] at he
        exact (one_lt_pow₀ hq.one_lt (by decide : (2 : ℕ) ≠ 0)).ne he
      exact hhigh (by
        simpa only [he] using isSpectrum_difference_forces_cyclotomic A B h a haB b hb hne)
    have hsmall : addOrderOf (a - b) ∣ q := by
      obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hq).mp hs
      interval_cases i
      · rw [he, pow_zero]
        exact one_dvd _
      · rw [he, pow_one]
      · exact (ho he).elim
    have hg : g (a - b) = 0 := cast_zero_of_order_dvd_last_factor hq (a - b) hsmall
    rw [map_sub, sub_eq_zero] at hg
    simpa only [T, fiberPreimage_eq_filter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton] using hg
  have hle : T.card ≤ S.card := by
    rw [show T.card = q by simp [T,card_fiberPreimage]]
    exact Nat.le_of_dvd (Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩)
      (hfib (f b))
  have he : S = T := Finset.eq_of_subset_of_card_le hsub hle
  have hmem : b + ((M * q : ℕ) : ZMod ((M * q) * q)) ∈ T := by
    simp only [T, fiberPreimage_eq_filter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, ← show g = ZMod.castHom _ _ from rfl]
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  rw [← he] at hmem
  exact (Finset.mem_filter.mp hmem).1

/-- In the large-cardinality both-top-zero signature, if one member has
its singleton zero as well as both squared-prime low modes, then one
of the members is Q-periodic. The other member does not need a
singleton zero. -/
theorem Q_periodic_side_of_both_top_zero_with_singleton_zero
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
    (hBlowQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hBlowR : cyclotomic R ℤ ∣ maskPolynomial B) :
    let N := P ^ 2 * Q ^ 2 * R
    let t : ZMod N := (N / Q : ℕ)
    (∀ a ∈ A, a + t ∈ A) ∨ (∀ b ∈ B, b + t ∈ B) := by
  let n := P ^ 2 * Q ^ 2 * R
  let m := P ^ 2 * R
  rcases mixed_row_zero_or_Q_period_of_both_top_zero_large hP hQ hR hPQ hPR hQR
    A B h hPval hQval hlarge hAtop hAlowP hBlowQ with hper | hrow
  · exact Or.inl hper
  · right
    have hd : m ∣ n := ⟨Q ^ 2, by dsimp [m,n]; ring⟩
    have hn : n = (m * Q) * Q := by dsimp [m,n]; ring
    have ht : n / Q = m * Q :=
      (congrArg (fun v => v / Q) hn).trans (Nat.mul_div_cancel _ hQ.pos)
    have hBcard : Q ∣ B.card :=
      prime_dvd_card_of_pure_cyclotomic_mode (j := 0) hQ B (by simpa using hBlowQ)
    have hBmixed := (both_double_square_modes_of_large_card hP hQ hR hPQ hPR hQR
      A B h hPval hQval hlarge).2
    have hAhig : ¬cyclotomic (Q ^ 2) ℤ ∣ maskPolynomial A := by
      intro hh
      apply hQval
      have hz := card_dvd_of_prime_power_modes hQ A {0, 1} (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simpa using hAlowQ
        · simpa using hh)
      simpa using hz
    have hdiv := Q_dvd_every_PsquareR_fiber_of_mixed_row hP hQ hR hPQ hQR B
      hBcard hBlowR hBlowP hBmixed hBtop hrow hd
    intro b hb
    change b + ((n / Q : ℕ) : ZMod n) ∈ B
    rw [ht]
    exact prime_period_of_divisible_fibers hQ hn A B h hAhig hd hdiv b hb

end FugledeP2Q2R
