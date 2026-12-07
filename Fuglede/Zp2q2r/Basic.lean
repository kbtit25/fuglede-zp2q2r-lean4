module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset


@[expose] public section

/-!
# $\mathbb{Z}_{P^2 Q^2 R}$ 18-Orbit Ramanujan Character Table & Delsarte–Turán Engine

This module defines the 18-orbit index set `Orb18 := Fin 3 × Fin 3 × Fin 2` for
$\mathbb{Z}_{P^2 Q^2 R} \cong \mathbb{Z}_{P^2} \times \mathbb{Z}_{Q^2} \times \mathbb{Z}_R$,
the Ramanujan character table `M18`, Euler totient weights `phi18`, radial basis characters
`uPP`, `vPP`, `uR`, `hPP`, the three prime-ordering continuous cones (`ConeO1`, `ConeO2`, `ConeO3`),
and the abstract Delsarte–Turán / B-side dual / complementary-slackness contradiction engines.
-/

namespace Fuglede.Zp2q2r

/-- The 18 divisor / orbit classes of $\mathbb{Z}_{P^2 Q^2 R}$, indexed by $(e_P, e_Q, e_R)$
with $e_P \in \{0,1,2\}$, $e_Q \in \{0,1,2\}$, $e_R \in \{0,1\}$.
In physical space `g`, `(2, 2, 1)` is the origin $0 \in \mathbb{Z}_N$ (maximal valuation).
In Fourier space `d`, `(0, 0, 0)` is the DC frequency $0$ (order $1$). -/
abbrev Orb18 := Fin 3 × Fin 3 × Fin 2

/-- The physical origin orbit `(2, 2, 1)` (maximal valuations at $P, Q, R$). -/
def orbZeroPhys : Orb18 := (2, 2, 1)

/-- The Fourier DC orbit `(0, 0, 0)` (order $1$). -/
def orbZeroFreq : Orb18 := (0, 0, 0)

/-- Prime-power Ramanujan sum $c_{p^e}(p^g)$ over $\mathbb{Q}$. -/
def cPP (e g : ℕ) (pr : ℚ) : ℚ :=
  if e = 0 then 1
  else if e ≤ g then (pr - 1) * pr ^ (e - 1)
  else if g + 1 = e then -(pr ^ (e - 1))
  else 0

/-- Euler totient factor $\phi(p^e)$ over $\mathbb{Q}$. -/
def phiPP (e : ℕ) (pr : ℚ) : ℚ :=
  if e = 0 then 1 else (pr - 1) * pr ^ (e - 1)

/-- The $18 \times 18$ Ramanujan character matrix $M(g, d)$ on $\mathbb{Z}_{P^2 Q^2 R}$. -/
def M18 (g d : Orb18) (P Q R : ℚ) : ℚ :=
  cPP d.1.val g.1.val P * cPP d.2.1.val g.2.1.val Q * cPP d.2.2.val g.2.2.val R

/-- The orbit size $\phi(d)$ on $\mathbb{Z}_{P^2 Q^2 R}$. -/
def phi18 (d : Orb18) (P Q R : ℚ) : ℚ :=
  phiPP d.1.val P * phiPP d.2.1.val Q * phiPP d.2.2.val R

/-- Radial basis character $v_P$ (Fourier order $P$). -/
def vPP (g : ℕ) (pr : ℚ) : ℚ :=
  if 1 ≤ g then pr - 1 else -1

/-- Radial basis character $u_P$ (Fourier order $P^2$). -/
def uPP (g : ℕ) (pr : ℚ) : ℚ :=
  if g = 2 then pr - 1 else if g = 1 then -1 else 0

/-- Radial basis character $u_R$ (Fourier order $R$). -/
def uR (g : ℕ) (pr : ℚ) : ℚ :=
  if g = 1 then pr - 1 else -1

/-- Nonnegative factor $h_P = 1 + u_P$ (Fourier support $\{1, P^2\}$, $h_P(0) = P$). -/
def hPP (g : ℕ) (pr : ℚ) : ℚ := 1 + uPP g pr

lemma uPP_mul_vPP (g : Fin 3) (pr : ℚ) :
    uPP g.val pr * vPP g.val pr = (pr - 1) * uPP g.val pr := by
  fin_cases g <;> simp [uPP, vPP]

lemma hPP_nonneg (g : Fin 3) {pr : ℚ} (hpr : 1 ≤ pr) : 0 ≤ hPP g.val pr := by
  fin_cases g <;> (simp [hPP, uPP]; try linarith)

lemma cPP_zero_left (g : ℕ) (pr : ℚ) : cPP 0 g pr = 1 := by
  simp [cPP]

lemma M18_zero_freq (g : Orb18) (P Q R : ℚ) : M18 g orbZeroFreq P Q R = 1 := by
  simp [M18, orbZeroFreq, cPP]

lemma M18_zero_phys (d : Orb18) (P Q R : ℚ) : M18 orbZeroPhys d P Q R = phi18 d P Q R := by
  rcases d with ⟨d0, d1, d2⟩
  fin_cases d0 <;> fin_cases d1 <;> fin_cases d2 <;>
    simp [M18, orbZeroPhys, phi18, cPP, phiPP]

lemma phi18_zero_freq (P Q R : ℚ) : phi18 orbZeroFreq P Q R = 1 := by
  simp [phi18, orbZeroFreq, phiPP]

lemma phiPP_pos (e : ℕ) {pr : ℚ} (hpr : 2 ≤ pr) : 0 < phiPP e pr := by
  unfold phiPP
  split_ifs
  · exact zero_lt_one
  · have h1 : 0 < pr - 1 := by linarith
    have h2 : 0 < pr := by linarith
    positivity

lemma phi18_pos (d : Orb18) {P Q R : ℚ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hR : 2 ≤ R) :
    0 < phi18 d P Q R :=
  mul_pos (mul_pos (phiPP_pos d.1.val hP) (phiPP_pos d.2.1.val hQ)) (phiPP_pos d.2.2.val hR)

/-! ### Prime-Ordering Continuous Cones -/

/-- Order 1 continuous cone: $2 \le P < Q < R$ (with integer gaps $Q \ge P + 1$, $R \ge Q + 1$). -/
def ConeO1 (P Q R : ℚ) : Prop :=
  2 ≤ P ∧ P + 1 ≤ Q ∧ Q + 1 ≤ R

/-- Order 1 prime cone: $2 \le P < Q < R$ with $R \ge Q + 2$ (holds for all distinct primes). -/
def ConeO1Prime (P Q R : ℚ) : Prop :=
  2 ≤ P ∧ P + 1 ≤ Q ∧ Q + 2 ≤ R

/-- Order 1 odd-prime cone: $3 \le P < Q < R$ with $Q \ge P + 2$, $R \ge Q + 2$. -/
def ConeO1Odd (P Q R : ℚ) : Prop :=
  3 ≤ P ∧ P + 2 ≤ Q ∧ Q + 2 ≤ R

/-- Order 2 continuous cone: $2 \le P < R < Q$ with $R \ge P + 1$, $Q \ge R + 2$ (primes). -/
def ConeO2 (P Q R : ℚ) : Prop :=
  2 ≤ P ∧ P + 1 ≤ R ∧ R + 2 ≤ Q

/-- Order 2 odd-prime cone: $3 \le P < R < Q$ with $R \ge P + 2$, $Q \ge R + 2$. -/
def ConeO2Odd (P Q R : ℚ) : Prop :=
  3 ≤ P ∧ P + 2 ≤ R ∧ R + 2 ≤ Q

/-- Order 3 continuous cone: $2 \le R < P < Q$ with $P \ge R + 1$, $Q \ge P + 2$. -/
def ConeO3 (P Q R : ℚ) : Prop :=
  2 ≤ R ∧ R + 1 ≤ P ∧ P + 2 ≤ Q

/-- The universal denominator $H = 2 P Q R - P Q - P R - Q R$. -/
def H_poly (P Q R : ℚ) : ℚ := 2 * P * Q * R - P * Q - P * R - Q * R

lemma H_poly_pos_of_ge2 {P Q R : ℚ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hR : 2 ≤ R)
    (hsum : 7 ≤ P + Q + R) : 0 < H_poly P Q R := by
  unfold H_poly
  have h1 : (P - 2) * (Q - 2) * (R - 2) ≥ 0 := by
    have : 0 ≤ P - 2 := by linarith
    have : 0 ≤ Q - 2 := by linarith
    have : 0 ≤ R - 2 := by linarith
    positivity
  have h2 : 0 ≤ (P - 2) * (Q - 2) := by nlinarith
  have h3 : 0 ≤ (P - 2) * (R - 2) := by nlinarith
  have h4 : 0 ≤ (Q - 2) * (R - 2) := by nlinarith
  nlinarith

lemma H_poly_pos_O1 {P Q R : ℚ} (h : ConeO1 P Q R) : 0 < H_poly P Q R := by
  rcases h with ⟨hP, hQ, hR⟩
  exact H_poly_pos_of_ge2 hP (by linarith) (by linarith) (by linarith)

lemma H_poly_pos_O2 {P Q R : ℚ} (h : ConeO2 P Q R) : 0 < H_poly P Q R := by
  rcases h with ⟨hP, hR, hQ⟩
  exact H_poly_pos_of_ge2 hP (by linarith) (by linarith) (by linarith)

lemma H_poly_pos_O3 {P Q R : ℚ} (h : ConeO3 P Q R) : 0 < H_poly P Q R := by
  rcases h with ⟨hR, hP, hQ⟩
  exact H_poly_pos_of_ge2 (by linarith) (by linarith) hR (by linarith)

/-! ### Abstract Delsarte–Turán & B-Side Dual Contradiction Engines -/

/-- Delsarte upper bound: if `f ≥ 0` on all non-origin orbits, `w ≥ 0`, and `w(0) = 1`,
then `∑ g, f g * w g ≥ f(0)`. -/
theorem delsarte_upper_bound (f w : Orb18 → ℚ)
    (hf : ∀ g, g ≠ orbZeroPhys → 0 ≤ f g)
    (hw : ∀ g, 0 ≤ w g)
    (hw0 : w orbZeroPhys = 1) :
    f orbZeroPhys ≤ ∑ g : Orb18, f g * w g := by
  have hsplit : ∑ g : Orb18, f g * w g =
      f orbZeroPhys * w orbZeroPhys +
      ∑ g ∈ Finset.univ.erase orbZeroPhys, f g * w g := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ orbZeroPhys)]
  rw [hsplit, hw0, mul_one]
  have hnonneg : 0 ≤ ∑ g ∈ Finset.univ.erase orbZeroPhys, f g * w g := by
    apply Finset.sum_nonneg
    intro g hg
    exact mul_nonneg (hf g (Finset.ne_of_mem_erase hg)) (hw g)
  linarith

/-- Delsarte lower bound: if `g ≥ 0`, `g(0) = 1`, `a ≥ 0`, `a(0) = 1`,
then `1 ≤ ∑ x, g x * a x`. -/
theorem delsarte_lower_bound (g a : Orb18 → ℚ)
    (hg : ∀ x, 0 ≤ g x) (hg0 : g orbZeroPhys = 1)
    (ha : ∀ x, 0 ≤ a x) (ha0 : a orbZeroPhys = 1) :
    1 ≤ ∑ x : Orb18, g x * a x := by
  have h := delsarte_upper_bound g a (fun x _ => hg x) ha ha0
  linarith [hg0]

/-- Exact algebraic duality identity on the 18-orbit Ramanujan table. -/
theorem dual_bside_identity (P Q R : ℚ) (a coeff : Orb18 → ℚ) (ha0 : a orbZeroFreq = 1) :
    (∑ d : Orb18, phi18 d P Q R * a d) -
      (∑ g : Orb18, coeff g * (∑ d : Orb18, M18 g d P Q R * a d)) =
    (1 - ∑ g : Orb18, coeff g) +
      ∑ d ∈ Finset.univ.erase orbZeroFreq,
        (phi18 d P Q R - ∑ g : Orb18, coeff g * M18 g d P Q R) * a d := by
  have hswap : ∑ g : Orb18, coeff g * (∑ d : Orb18, M18 g d P Q R * a d) =
      ∑ d : Orb18, (∑ g : Orb18, coeff g * M18 g d P Q R) * a d := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext d
    rw [Finset.sum_mul]
    congr 1; ext g; ring
  rw [hswap, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ orbZeroFreq)]
  simp_rw [← sub_mul]
  rw [phi18_zero_freq, ha0]
  have h0 : ∑ g : Orb18, coeff g * M18 g orbZeroFreq P Q R = ∑ g : Orb18, coeff g := by
    congr 1; ext g; rw [M18_zero_freq, mul_one]
  rw [h0]
  ring

theorem dual_bside_lower_bound (P Q R : ℚ) (a coeff : Orb18 → ℚ)
    (ha0 : a orbZeroFreq = 1)
    (ha_nonneg : ∀ d, 0 ≤ a d)
    (hMa_nonneg : 0 ≤ ∑ g : Orb18, coeff g * (∑ d : Orb18, M18 g d P Q R * a d))
    (hslack : ∀ d, d ≠ orbZeroFreq → a d ≠ 0 →
      0 ≤ phi18 d P Q R - ∑ g : Orb18, coeff g * M18 g d P Q R) :
    1 - ∑ g : Orb18, coeff g ≤ ∑ d : Orb18, phi18 d P Q R * a d := by
  have hid := dual_bside_identity P Q R a coeff ha0
  have hsum : 0 ≤ ∑ d ∈ Finset.univ.erase orbZeroFreq,
      (phi18 d P Q R - ∑ g : Orb18, coeff g * M18 g d P Q R) * a d := by
    apply Finset.sum_nonneg
    intro d hd
    by_cases hzero : a d = 0
    · rw [hzero, mul_zero]
    · exact mul_nonneg (hslack d (Finset.ne_of_mem_erase hd) hzero) (ha_nonneg d)
  linarith

/-- Complementary slackness: if `∑ d, phi18 d * a d = 1 - ∑ g, coeff g` and
the slack at `d₀ ≠ 0` is strictly positive, then `a d₀ = 0`. -/
theorem dual_bside_complementary_slackness (P Q R : ℚ) (a coeff : Orb18 → ℚ)
    (ha0 : a orbZeroFreq = 1)
    (ha_nonneg : ∀ d, 0 ≤ a d)
    (hMa_nonneg : 0 ≤ ∑ g : Orb18, coeff g * (∑ d : Orb18, M18 g d P Q R * a d))
    (hslack : ∀ d, d ≠ orbZeroFreq → a d ≠ 0 →
      0 ≤ phi18 d P Q R - ∑ g : Orb18, coeff g * M18 g d P Q R)
    (heq : ∑ d : Orb18, phi18 d P Q R * a d = 1 - ∑ g : Orb18, coeff g)
    {d0 : Orb18} (hd0 : d0 ≠ orbZeroFreq)
    (hstrict : 0 < phi18 d0 P Q R - ∑ g : Orb18, coeff g * M18 g d0 P Q R) :
    a d0 = 0 := by
  by_contra hne
  have hid := dual_bside_identity P Q R a coeff ha0
  have hpos_d0 : 0 < (phi18 d0 P Q R - ∑ g : Orb18, coeff g * M18 g d0 P Q R) * a d0 :=
    mul_pos hstrict (lt_of_le_of_ne (ha_nonneg d0) (Ne.symm hne))
  have hmem : d0 ∈ Finset.univ.erase orbZeroFreq := Finset.mem_erase.mpr ⟨hd0, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ d ∈ Finset.univ.erase orbZeroFreq,
      (phi18 d P Q R - ∑ g : Orb18, coeff g * M18 g d P Q R) * a d := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : 0 ≤ ∑ d ∈ (Finset.univ.erase orbZeroFreq).erase d0,
        (phi18 d P Q R - ∑ g : Orb18, coeff g * M18 g d P Q R) * a d := by
      apply Finset.sum_nonneg
      intro d hd
      have hd' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
      by_cases hz : a d = 0
      · rw [hz, mul_zero]
      · exact mul_nonneg (hslack d hd' hz) (ha_nonneg d)
    linarith
  linarith

/-- Physical-identity contradiction engine (Order 2 & Order 3 Step 5):
If `V(0) < 0` and `V(d) ≤ 0` for all `d ≠ 0` with `a d ≠ 0`, then `∑ d, V(d) * a d < 0`. -/
theorem physical_identity_neg (a V : Orb18 → ℚ)
    (ha0 : a orbZeroFreq = 1)
    (ha_nonneg : ∀ d, 0 ≤ a d)
    (hV0 : V orbZeroFreq < 0)
    (hVd : ∀ d, d ≠ orbZeroFreq → a d ≠ 0 → V d ≤ 0) :
    ∑ d : Orb18, V d * a d < 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ orbZeroFreq), ha0, mul_one]
  have hrest : ∑ d ∈ Finset.univ.erase orbZeroFreq, V d * a d ≤ 0 := by
    apply Finset.sum_nonpos
    intro d hd
    by_cases hz : a d = 0
    · rw [hz, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hVd d (Finset.ne_of_mem_erase hd) hz) (ha_nonneg d)
  linarith

end Fuglede.Zp2q2r

/-- Fast linear-time tactic for `0 ≤ sum of nonnegative monomials` in nonnegative variables. -/
macro "cone_nonneg" : tactic =>
  `(tactic| repeat' (first | assumption | apply add_nonneg | apply mul_nonneg | apply pow_nonneg | apply div_nonneg | norm_num))

/-- Fast linear-time tactic for `0 < (... + positive_const)` in nonnegative variables. -/
macro "cone_pos" : tactic =>
  `(tactic| repeat' (first | assumption | apply add_pos_of_nonneg_of_pos | apply add_pos_of_pos_of_nonneg | apply add_nonneg | apply mul_nonneg | apply pow_nonneg | apply div_pos | apply div_nonneg | norm_num))
