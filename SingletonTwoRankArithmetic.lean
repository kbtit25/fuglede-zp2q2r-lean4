module

public import RadialGridCardinality

public section
open Polynomial
namespace FugledeP2Q2R

/-- The integral trace denominator is exactly the reduced denominator
of c/k. This cancellation uses only ordinary natural-number divisibility. -/
theorem reduced_denominator_dvd_of_rank_trace {s k c z : ℕ}
    (hs : 0 < s) (hk : 0 < k) (h : s*k ∣ (s*c)*z) :
    k / k.gcd c ∣ z := by
  let g := k.gcd c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hk
  have hkc : k ∣ c*z := Nat.dvd_of_mul_dvd_mul_left hs (by simpa only [mul_assoc] using h)
  have hkr : k / g * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k c)
  have hcr : c / g * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right k c)
  have hred : k / g ∣ c / g * z := Nat.dvd_of_mul_dvd_mul_right hg (by
    rw [hkr, mul_right_comm, hcr]
    exact hkc)
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left hred

/-- An odd nondivisor branch is impossible once the local cell geometry
and the integral traces have been established on the actual sets. This
theorem does not assume tiling or a lower-modulus Fuglede implication. -/
theorem no_actual_prime_grid_of_integral_traces {n P Q k c : ℕ}
    [NeZero n] [NeZero P] [NeZero Q]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q)
    (hPn : P ∣ n) (hQn : Q ∣ n)
    (hc : 0 < c) (hck : c < k) (hk : k ≤ 2*P)
    (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (A : Finset (ZMod n)) (hs : A.card = (P*Q)*k)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hcell : ∀ x : ZMod P, ∀ y : ZMod Q,
      let z := (A.filter (fun a => ZMod.castHom hPn (ZMod P) a = x ∧
        ZMod.castHom hQn (ZMod Q) a = y)).card
      (P ∣ z ∨ Q ∣ z) ∧ A.card ∣ ((P*Q)*c)*z) : False := by
  let g := k.gcd c
  let d := k / g
  have hk0 : 0 < k := hc.trans hck
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left c hk0
  have hgk : g ∣ k := Nat.gcd_dvd_left k c
  have hglt : g < k := (Nat.gcd_le_right k hc).trans_lt hck
  have hmul : d*g = k := Nat.div_mul_cancel hgk
  have hd0 : 0 < d := by
    by_contra! hd
    have hz : d = 0 := Nat.eq_zero_of_le_zero hd
    simp [hz] at hmul
    omega
  have hd2 : 2 ≤ d := by
    by_contra! hd
    have he : d = 1 := by omega
    simp [he] at hmul
    omega
  have hgP : g ≤ P := by
    have h2 : 2*g ≤ 2*P := calc
      2*g ≤ d*g := Nat.mul_le_mul_right g hd2
      _ = k := hmul
      _ ≤ 2*P := hk
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  have hPd : P.Coprime d := hkP.coprime_dvd_right ⟨g,hmul.symm⟩
  have hQd : Q.Coprime d := hkQ.coprime_dvd_right ⟨g,hmul.symm⟩
  have hPg : ¬ P ∣ g := fun he => hP.coprime_iff_not_dvd.mp hkP (he.trans hgk)
  have hs' : A.card = d*g*(P*Q) := by rw [hmul,hs,mul_comm]
  apply no_actual_scaled_prime_grid hP hQ hPQ.ne hPn hQn hd0 hPd hQd
    (hgP.trans_lt hPQ) hPg A hs' hP0 hQ0
  intro x y
  obtain ⟨hline,hrank⟩ := hcell x y
  rw [hs] at hrank
  exact ⟨hline,reduced_denominator_dvd_of_rank_trace (Nat.mul_pos hP.pos hQ.pos) hk0 hrank⟩

end FugledeP2Q2R
#print axioms FugledeP2Q2R.reduced_denominator_dvd_of_rank_trace
#print axioms FugledeP2Q2R.no_actual_prime_grid_of_integral_traces
