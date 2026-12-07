module

public import Fuglede.Zp2q2r

public section

open scoped Pointwise

namespace Fuglede.Zp2q2r.Challenge

theorem absorption_free_tiling_descent {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S T : Finset G)
    (hAS_direct : ∀ a₁ ∈ A, ∀ s₁ ∈ S, ∀ a₂ ∈ A, ∀ s₂ ∈ S,
      a₁ + s₁ = a₂ + s₂ → a₁ = a₂ ∧ s₁ = s₂)
    (htile : ∀ g : G, ∃! p : {x // x ∈ A + S} × {t // t ∈ T}, p.1.1 + p.2.1 = g) :
    ∀ g : G, ∃! p : {a // a ∈ A} × {u // u ∈ S + T}, p.1.1 + p.2.1 = g :=
  Fuglede.Zp2q2r.absorption_free_tiling_descent A S T hAS_direct htile

theorem absorption_free_card_lift {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S : Finset G)
    (hAS_direct : ∀ a₁ ∈ A, ∀ s₁ ∈ S, ∀ a₂ ∈ A, ∀ s₂ ∈ S,
      a₁ + s₁ = a₂ + s₂ → a₁ = a₂ ∧ s₁ = s₂) :
    (A + S).card = A.card * S.card :=
  Fuglede.Zp2q2r.absorption_free_card_lift A S hAS_direct

theorem disjoint_slice_oscillation {α β : Type*} (r : α → ℤ) (c : β → ℤ)
    (hrange : ∀ x y, r x + c y = -1 ∨ r x + c y = 0 ∨ r x + c y = 1)
    (hneg : ∃ x₀ y₀, r x₀ + c y₀ = -1)
    (hpos : ∃ x₁ y₁, r x₁ + c y₁ = 1)
    (hr_nc : ∃ x a, r x ≠ r a)
    (hc_nc : ∃ y b, c y ≠ c b) :
    ∃ (X₀ : Set α) (Y₀ : Set β),
      (∀ x y, r x + c y = -1 ↔ x ∈ X₀ ∧ y ∈ Y₀) ∧
      (∀ x y, r x + c y = 1 ↔ x ∉ X₀ ∧ y ∉ Y₀) :=
  Fuglede.Zp2q2r.disjoint_slice_oscillation r c hrange hneg hpos hr_nc hc_nc

theorem pqr_order_cuboid_lemma {α β γ : Type*}
    (U : α → β → ℕ) (V : α → γ → ℕ) (W : β → γ → ℕ)
    (a : α → ℕ) (b : β → ℕ) (c : γ → ℕ)
    (ha : ∀ x, a x ≤ 1) (hb : ∀ y, b y ≤ 1) (hc : ∀ z, c z ≤ 1)
    (heq : ∀ x y z, U x y + V x z + W y z + 1 = a x + b y + c z)
    (hUc : ∀ x y z, U x y = 1 → c z = 0)
    (hVb : ∀ x y z, V x z = 1 → b y = 0)
    (hWa : ∀ x y z, W y z = 1 → a x = 0)
    (hUV : ∀ x₁ y₁ x₂ z₂, U x₁ y₁ = 1 → V x₂ z₂ = 1 → x₁ = x₂)
    (hUW : ∀ x₁ y₁ y₂ z₂, U x₁ y₁ = 1 → W y₂ z₂ = 1 → y₁ = y₂)
    (hVW : ∀ x₁ z₁ y₂ z₂, V x₁ z₁ = 1 → W y₂ z₂ = 1 → z₁ = z₂) :
    (∀ x y, U x y ≠ 1) ∧ (∀ x z, V x z ≠ 1) ∨
    (∀ x y, U x y ≠ 1) ∧ (∀ y z, W y z ≠ 1) ∨
    (∀ x z, V x z ≠ 1) ∧ (∀ y z, W y z ≠ 1) :=
  Fuglede.Zp2q2r.pqr_order_cuboid_lemma U V W a b c ha hb hc heq hUc hVb hWa hUV hUW hVW

theorem fiber_cap_p_q2 {p q r : ℕ}
    (B : Finset (Fin (p ^ 2) × Fin (q ^ 2) × Fin r))
    (havoid_p2 : ∀ a ∈ B, ∀ b ∈ B, a.2.1 = b.2.1 → a.1.val % p = b.1.val % p)
    (havoid_r : ∀ a ∈ B, ∀ b ∈ B, a.2.1 = b.2.1 → a.1 = b.1 → a.2.2 = b.2.2) :
    B.card ≤ p * q ^ 2 :=
  Fuglede.Zp2q2r.fiber_cap_p_q2 B havoid_p2 havoid_r

theorem order3_pigeonhole {R P : ℕ} (hRP : R < P) (z : Fin P → Fin R) :
    ∃ i j : Fin P, i ≠ j ∧ z i = z j :=
  Fuglede.Zp2q2r.order3_pigeonhole hRP z

theorem prop51_regime3_complete {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R) :
    0 < (P : ℚ) ^ 2 * Q ^ 2 + R ^ 2 * (P ^ 2 - P + Q ^ 2 - Q) +
          R * (-2 * P ^ 2 * Q - 2 * P * Q ^ 2 + 3 * P * Q) ∨
    0 < -((P : ℚ) ^ 2 * Q - P ^ 2 * R - P * Q ^ 2 - P * Q * R + P * Q + P * R + Q ^ 2 * R) :=
  Fuglede.Zp2q2r.prop51_regime3_complete hP hQ hR hPQ hQR

end Fuglede.Zp2q2r.Challenge
