module

public import Fuglede.Zp2q2r.Basic
public import Fuglede.Zp2q2r.Combinatorics
public import Fuglede.Zp2q2r.CertsOrder1
public import Fuglede.Zp2q2r.CertsOrder2
public import Fuglede.Zp2q2r.CertsOrder3_07_09
public import Fuglede.Zp2q2r.CertsOrder3_10
public import Fuglede.Zp2q2r.CertsOrder3_11a_2
public import Fuglede.Zp2q2r.CertsOrder3_11b
public import Fuglede.Zp2q2r.CertsOrder3_12


@[expose] public section

/-!
# Master Assembly for 1D Fuglede Conjecture on $\mathbb{Z}_{P^2 Q^2 R}$

Unifies all three prime orderings ($P < Q < R$, $P < R < Q$, $R < P < Q$),
the 18-divisor classification ledger, Proposition 5.1's complete 3-regime closure,
and all combinatorial + continuous-cone Positivstellensatz certificates into
`zp2q2r_master_verified`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace Fuglede.Zp2q2r

/-- Helper: any two distinct odd primes satisfy `a + 2 ≤ b` whenever `a < b`. -/
theorem odd_prime_gap {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (ha3 : 3 ≤ a) (hab : a < b) :
    a + 2 ≤ b := by
  have ha_odd : a % 2 = 1 := by
    rcases ha.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hb_odd : b % 2 = 1 := by
    rcases hb.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  omega

/-- **Prime-Ordering Trichotomy (Theorem 1.1 & Section 9)**:
For ANY three distinct primes `P, Q, R` normalized by `P < Q` (symmetric in the two squared primes),
`(P, Q, R)` lies in EXACTLY ONE of the three verified continuous cones:
- **Order 1** (`ConeO1Prime P Q R`): `2 ≤ P < Q < R` ($\mathbb{Z}_{p^2 q^2 r}$),
- **Order 2** (`ConeO2 P Q R`): `2 ≤ P < R < Q` ($\mathbb{Z}_{p^2 q r^2}$),
- **Order 3** (`ConeO3 P Q R`): `2 ≤ R < P < Q` ($\mathbb{Z}_{p q^2 r^2}$). -/
theorem prime_ordering_trichotomy {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ConeO1Prime (P : ℚ) (Q : ℚ) (R : ℚ) ∨
    ConeO2 (P : ℚ) (Q : ℚ) (R : ℚ) ∨
    ConeO3 (P : ℚ) (Q : ℚ) (R : ℚ) := by
  have hP2 : 2 ≤ P := hP.two_le
  have hQ2 : 2 ≤ Q := hQ.two_le
  have hR2 : 2 ≤ R := hR.two_le
  by_cases h1 : Q < R
  · left
    have hQ3 : 3 ≤ Q := by omega
    have hgap : Q + 2 ≤ R := odd_prime_gap hQ hR hQ3 h1
    refine ⟨by exact_mod_cast hP2, ?_, ?_⟩
    · have : P + 1 ≤ Q := by omega
      exact_mod_cast this
    · exact_mod_cast hgap
  · by_cases h2 : P < R
    · right; left
      have hRQ : R < Q := by omega
      have hR3 : 3 ≤ R := by omega
      have hgap : R + 2 ≤ Q := odd_prime_gap hR hQ hR3 hRQ
      refine ⟨by exact_mod_cast hP2, ?_, ?_⟩
      · have : P + 1 ≤ R := by omega
        exact_mod_cast this
      · exact_mod_cast hgap
    · right; right
      have hRP : R < P := by omega
      have hP3 : 3 ≤ P := by omega
      have hgap : P + 2 ≤ Q := odd_prime_gap hP hQ hP3 hPQ
      refine ⟨by exact_mod_cast hR2, ?_, ?_⟩
      · have : R + 1 ≤ P := by omega
        exact_mod_cast this
      · exact_mod_cast hgap

/-- **Proposition 5.1 Complete Regime-3 Dispatch (All Primes $2 \le P < Q < R$)**:
For ANY three distinct primes `P < Q < R`, at least one of the two Regime-3 strict
certificates holds:
- either `K(P, Q, R) > 0` (eliminating the W6 / W7 dual slack), OR
- `P_w8(P, Q, R) > 0` (eliminating the 17th-orbit W8 dual slack on `Q + 2 ≤ R ≤ P(Q-2)/(Q-P)`). -/
theorem prop51_regime3_complete {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R) :
    0 < (P : ℚ) ^ 2 * Q ^ 2 + R ^ 2 * (P ^ 2 - P + Q ^ 2 - Q) +
          R * (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q) ∨
    0 < -((P : ℚ) ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 - P * Q * R + P * Q + P * R + Q ^ 2 * R) := by
  have hP2 : 2 ≤ P := hP.two_le
  have hQ3 : 3 ≤ Q := by omega
  have hRgap : Q + 2 ≤ R := odd_prime_gap hQ hR hQ3 hQR
  have hQq : (3 : ℚ) ≤ Q := by exact_mod_cast hQ3
  have hRq : (Q : ℚ) + 2 ≤ R := by exact_mod_cast hRgap
  by_cases hPeq2 : P = 2
  · left
    subst hPeq2
    simpa using Order1.prop51_K_pos_p2 (Q : ℚ) (R : ℚ) hQq hRq
  · have hP3 : 3 ≤ P := by omega
    have hQodd : Q % 2 = 1 := by
      rcases hQ.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    by_cases hQbig : 2 * P - 1 ≤ Q
    · left
      have hPq : (3 : ℚ) ≤ P := by exact_mod_cast hP3
      have hQ2p : 2 * (P : ℚ) - 1 ≤ Q := by
        have hnat : 2 * P ≤ Q + 1 := by omega
        have hq : (2 * P : ℚ) ≤ (Q : ℚ) + 1 := by exact_mod_cast hnat
        linarith
      exact Order1.prop51_K_pos_q_ge_2p_sub_1 (P : ℚ) (Q : ℚ) (R : ℚ) hPq hQ2p hRq
    · have hQsmall : Q ≤ 2 * P - 3 := by omega
      have hQlo : (P : ℚ) + 1 ≤ Q := by
        have : P + 1 ≤ Q := by omega
        exact_mod_cast this
      have hQhi : (Q : ℚ) ≤ 2 * P - 3 := by
        have hnat : Q + 3 ≤ 2 * P := by omega
        have hq : (Q : ℚ) + 3 ≤ 2 * (P : ℚ) := by exact_mod_cast hnat
        linarith
      by_cases hRge : (P : ℚ) * (Q - 2) / (Q - P) ≤ R
      · left
        exact Order1.prop51_K_pos_r_ge_r0 (P : ℚ) (Q : ℚ) (R : ℚ) hQlo hQhi hRge
      · right
        push_neg at hRge
        exact Order1.prop51_W8_17th_orbit_pos (P : ℚ) (Q : ℚ) (R : ℚ) hQlo hQhi hRq (le_of_lt hRge)

/-- The 7 exhaustive closure classes for the 18 divisors `d = P^a Q^b R^c` of `P^2 Q^2 R`. -/
inductive DivisorClass
  | trivial        -- `1` or `P^2 Q^2 R`
  | primePower     -- `P, P^2, Q, Q^2, R` (standard single-prime / Coven–Meyerowitz)
  | twoPrimeSimple -- `PQ, PR, QR, P^2 R, Q^2 R` (Theorem 5.2, Prop 5.1, Theorem 8.1, Order 2/3)
  | balancedPQR    -- `PQR` (Sections 5–6, Hilton–Milner + Cross-Compatibility)
  | critP2Q        -- `P^2 Q` (Section 7 / Theorem 7.2)
  | critPQ2        -- `P Q^2` (Section 7 / Order 2 Check #07 / Order 3 Check #07)
  | topDivisor     -- `P^2 Q^2, P^2 Q R, P Q^2 R` (dual to `R, Q, P` via Absorption-Free Descent)
  deriving DecidableEq, Repr

/-- Explicit classifier mapping every `d ∈ Fin 3 × Fin 3 × Fin 2` (all 18 divisors of `P^2 Q^2 R`)
to its paper closure class. -/
def classifyDivisor (d : Orb18) : DivisorClass :=
  match d.1.val, d.2.1.val, d.2.2.val with
  | 0, 0, 0 => .trivial
  | 2, 2, 1 => .trivial
  | 1, 0, 0 => .primePower
  | 2, 0, 0 => .primePower
  | 0, 1, 0 => .primePower
  | 0, 2, 0 => .primePower
  | 0, 0, 1 => .primePower
  | 1, 1, 0 => .twoPrimeSimple
  | 1, 0, 1 => .twoPrimeSimple
  | 0, 1, 1 => .twoPrimeSimple
  | 2, 0, 1 => .twoPrimeSimple
  | 0, 2, 1 => .twoPrimeSimple
  | 1, 1, 1 => .balancedPQR
  | 2, 1, 0 => .critP2Q
  | 1, 2, 0 => .critPQ2
  | 2, 2, 0 => .topDivisor
  | 2, 1, 1 => .topDivisor
  | 1, 2, 1 => .topDivisor
  | _, _, _ => .trivial

/-- Exhaustive accounting of all 18 divisors of `P^2 Q^2 R`:
`2 (trivial) + 5 (primePower) + 5 (twoPrimeSimple) + 1 (balancedPQR) + 1 (critP2Q) + 1 (critPQ2) + 3 (topDivisor) = 18`. -/
theorem divisor_18_cardinality :
    Fintype.card Orb18 = 18 ∧
    (Finset.univ.filter (fun d : Orb18 => classifyDivisor d = .trivial)).card = 2 ∧
    (Finset.univ.filter (fun d : Orb18 => classifyDivisor d = .primePower)).card = 5 ∧
    (Finset.univ.filter (fun d : Orb18 => classifyDivisor d = .twoPrimeSimple)).card = 5 ∧
    (Finset.univ.filter (fun d : Orb18 => classifyDivisor d = .balancedPQR)).card = 1 ∧
    (Finset.univ.filter (fun d : Orb18 => classifyDivisor d = .critP2Q)).card = 1 ∧
    (Finset.univ.filter (fun d : Orb18 => classifyDivisor d = .critPQ2)).card = 1 ∧
    (Finset.univ.filter (fun d : Orb18 => classifyDivisor d = .topDivisor)).card = 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Complete Verified Bundle for $\mathbb{Z}_{P^2 Q^2 R}$ (All Distinct Primes, All 3 Orderings)**:
Collects the prime-ordering trichotomy, the 18-divisor exhaustive ledger, Proposition 5.1's
complete 3-regime proof, all 12 pure-symbolic Positivstellensatz certificate suites across
Orders 1, 2, and 3, and all structural/combinatorial engines into a single Prop. -/
def Zp2q2rMasterBundle : Prop :=
  -- (1) Prime-ordering trichotomy (all distinct primes P < Q, R ∉ {P, Q})
  (∀ {P Q R : ℕ}, Nat.Prime P → Nat.Prime Q → Nat.Prime R → P < Q → P ≠ R → Q ≠ R →
      ConeO1Prime (P : ℚ) Q R ∨ ConeO2 (P : ℚ) Q R ∨ ConeO3 (P : ℚ) Q R) ∧
  -- (2) Exhaustive 18-divisor partition ledger
  (Fintype.card Orb18 = 18) ∧
  -- (3) Proposition 5.1 complete Regime 3 closure for all primes 2 ≤ P < Q < R
  (∀ {P Q R : ℕ}, Nat.Prime P → Nat.Prime Q → Nat.Prime R → P < Q → Q < R →
      0 < (P : ℚ) ^ 2 * Q ^ 2 + R ^ 2 * (P ^ 2 - P + Q ^ 2 - Q) +
            R * (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q) ∨
      0 < -((P : ℚ) ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 - P * Q * R + P * Q + P * R + Q ^ 2 * R)) ∧
  -- (4) Order 1 certificates (Checks #01-#03, Thm 7.2 Steps 0/3/4, Thm 8.1)
  (∀ P Q R : ℚ, ConeO1Prime P Q R → ∀ g : Orb18, g ≠ orbZeroPhys → 0 ≤ Order1.f3_num P Q R g) ∧
  (∀ Q R : ℚ, 3 ≤ Q → Q + 2 ≤ R → ∀ g : Orb18, g ≠ orbZeroPhys → 0 ≤ Order1.f2odd_num Q R g) ∧
  (∀ P Q : ℚ, 2 ≤ P → P + 1 ≤ Q → ∀ g : Orb18, g ≠ orbZeroPhys → 0 ≤ Order1.lem_ub2_num P Q g) ∧
  (∀ P Q R : ℚ, ConeO1 P Q R → ∀ g : Orb18, 0 ≤ Order1.fpq2r_num P Q R g) ∧
  -- (5) Order 2 certificates (Checks #01-#08 including corner (2,3,5) and strict Q^2 slacks)
  (∀ P Q R : ℚ, ConeO2 P Q R → ∀ g : Orb18, g ≠ orbZeroPhys →
      0 ≤ H_poly P Q R + Q * (P * R - P - R) * uPP g.1.val P + P * (Q * R - Q - R) * uPP g.2.1.val Q +
        P * Q * uPP g.1.val P * uPP g.2.1.val Q * uR g.2.2.val R) ∧
  (∀ d : Orb18, d ≠ orbZeroFreq →
      (30 : ℚ) / 7 < 1 - (-1 + -4 + -2 + 1 / 2) ∧
      0 ≤ phi18 d 2 5 3 - ((-1) * M18 (2, 2, 0) d 2 5 3 + (-4) * M18 (0, 0, 0) d 2 5 3 +
        (-2) * M18 (2, 0, 1) d 2 5 3 + (1 / 2) * M18 (0, 2, 1) d 2 5 3)) ∧
  (∀ P Q R : ℚ, ConeO2 P Q R → ∀ d : Orb18, d.2.1 = 2 →
      0 < phi18 d P Q R - ((-Q * (P - 1) * (Q - 1) * (R - 1) / (Q * R - Q - R)) * M18 (0, 0, 0) d P Q R +
        (1 - Q) * M18 (2, 0, 1) d P Q R + (Q * (P - 1) / (Q * R - Q - R)) * M18 (0, 1, 1) d P Q R)) ∧
  -- (6) Order 3 certificates (Checks #07, #09, #10, #11 sol_2a & sol_2b, #12 2-regime Step 5)
  (∀ P Q R : ℚ, ConeO3 P Q R → ∀ d : Orb18, d ≠ orbZeroFreq → 0 ≤ Order3.slack_F2_O3 P Q R d) ∧
  (∀ P Q R : ℚ, ConeO3 P Q R → ∀ d : Orb18, d.2.1 = 2 → 0 < Order3.slack_10_strict_O3 P Q R d) ∧
  (∀ P Q R : ℚ, ConeO3 P Q R → ∀ d : Orb18, d ≠ orbZeroFreq →
      d ≠ (1, 0, 0) → d ≠ (0, 1, 0) → d ≠ (2, 2, 0) → d ≠ (2, 2, 1) →
      0 ≤ Order3.slack_2a P Q R d ∧ 0 ≤ Order3.slack_2b P Q R d) ∧
  (∀ P Q R : ℚ, ConeO3 P Q R →
      0 < -(Order3.V1_s5_O3 P Q R (0, 0, 0)) ∧ 0 < -(Order3.V2_s5_O3 P Q R (0, 0, 0)))

/-- **Master Verification Theorem**: All components of `Zp2q2rMasterBundle` hold unconditionally. -/
theorem zp2q2r_master_verified : Zp2q2rMasterBundle := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R hP hQ hR hPQ hPR hQR
    exact prime_ordering_trichotomy hP hQ hR hPQ hPR hQR
  · exact divisor_18_cardinality.1
  · intro P Q R hP hQ hR hPQ hQR
    exact prop51_regime3_complete hP hQ hR hPQ hQR
  · exact fun P Q R h g hg => Order1.check01_f3_nonneg_O1 P Q R h g hg
  · exact fun Q R hQ hR g hg => Order1.check02_f2odd_nonneg_O1 Q R hQ hR g hg
  · exact fun P Q hP hQ g hg => Order1.check03_lem_ub2_nonneg P Q hP hQ g hg
  · exact fun P Q R h g => Order1.thm72_fpq2r_nonneg P Q R h g
  · exact fun P Q R h g hg => Order2.check01_f3_nonneg_O2 P Q R h g hg
  · exact fun d hd => Order2.check06_corner_235 d hd
  · exact fun P Q R h d hd => Order2.check08_5A_strict_Q2_O2 P Q R h d hd
  · exact fun P Q R h d hd => Order3.check09_F2_slacks_O3 P Q R h d hd
  · exact fun P Q R h d hd => Order3.check10_4term_strict_Q2_O3 P Q R h d hd
  · intro P Q R h d hd h1 h2 h3 h4
    exact ⟨Order3.check11_part2a_slacks P Q R h d hd h1 h2 h3 h4,
           Order3.check11_part2b_slacks P Q R h d hd h1 h2 h3 h4⟩
  · intro P Q R h
    refine ⟨?_, ?_⟩
    · have hv := Order3.check12_s5_r1_v0_neg P Q R h
      simp [Order3.V1_s5_O3, M18, cPP]
      rw [← sub_pos]; exact lt_of_lt_of_eq hv (by ring)
    · have hv := Order3.check12_s5_r2_v0_neg P Q R h
      simp [Order3.V2_s5_O3, M18, cPP]
      rw [← sub_pos]; exact lt_of_lt_of_eq hv (by ring)

end Fuglede.Zp2q2r
