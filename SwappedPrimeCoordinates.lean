module

public import TopOrderReduction
public import CyclotomicMask
public import Fuglede.Zp2q2r.Combinatorics

public section

open Fuglede.Zp2q2r

namespace FugledeP2Q2R

/-- Dependent transport along a reordered product, limited to equal
cyclic moduli. No relabeling of residues or rescaling of masks. -/
@[expose] def transportCyclicSet {m n : ℕ} (h : m = n) (A : Finset (ZMod m)) :
    Finset (ZMod n) := h ▸ A

@[simp] theorem transportCyclicSet_rfl {m : ℕ} (A : Finset (ZMod m)) :
    transportCyclicSet rfl A = A := rfl

theorem transportCyclicSet_card {m n : ℕ} (h : m = n) (A : Finset (ZMod m)) :
    (transportCyclicSet h A).card = A.card := by subst n; rfl

theorem transportCyclicSet_mask {m n : ℕ} (h : m = n) (A : Finset (ZMod m)) :
    maskPolynomial (transportCyclicSet h A) = maskPolynomial A := by subst n; rfl

theorem transportCyclicSet_spectrum {m n : ℕ} (h : m = n) (A B : Finset (ZMod m)) :
    IsSpectrum n (transportCyclicSet h A) (transportCyclicSet h B) ↔ IsSpectrum m A B := by
  subst n; rfl

theorem transportCyclicSet_residue_plane_iff {m n d : ℕ} (h : m = n)
    (hm : d ∣ m) (hn : d ∣ n) (A : Finset (ZMod m)) :
    (∀ t : ZMod d, ∃ b ∈ A, ZMod.castHom hm (ZMod d) b ≠ t) ↔
    (∀ t : ZMod d, ∃ b ∈ transportCyclicSet h A, ZMod.castHom hn (ZMod d) b ≠ t) := by
  subst n
  rfl

theorem noPlane_iff_each_residue_not_constant {P Q R : ℕ}
    (A : Finset (ZMod (P^2*Q^2*R))) :
    NoCoordPlane (lowTriple P Q R '' (↑A : Set _)) ↔
    ((∀ i : ZMod P, ∃ a ∈ A, (lowTriple P Q R a).1 ≠ i) ∧
      (∀ j : ZMod Q, ∃ a ∈ A, (lowTriple P Q R a).2.1 ≠ j) ∧
      (∀ k : ZMod R, ∃ a ∈ A, (lowTriple P Q R a).2.2 ≠ k)) := by
  unfold NoCoordPlane
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨_,⟨a,ha,rfl⟩,hne⟩ := h.1 i
      exact ⟨a,ha,hne⟩
    · intro j
      obtain ⟨_,⟨a,ha,rfl⟩,hne⟩ := h.2.1 j
      exact ⟨a,ha,hne⟩
    · intro k
      obtain ⟨_,⟨a,ha,rfl⟩,hne⟩ := h.2.2 k
      exact ⟨a,ha,hne⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨a,ha,hne⟩ := h.1 i
      exact ⟨_,⟨a,ha,rfl⟩,hne⟩
    · intro j
      obtain ⟨a,ha,hne⟩ := h.2.1 j
      exact ⟨_,⟨a,ha,rfl⟩,hne⟩
    · intro k
      obtain ⟨a,ha,hne⟩ := h.2.2 k
      exact ⟨_,⟨a,ha,rfl⟩,hne⟩

/-- Switching the names of the squared primes swaps only the first two
components of the abstract low-plane condition. -/
theorem noPlane_swap_squared_primes {P Q R : ℕ}
    (A : Finset (ZMod (P^2*Q^2*R))) (he : P^2*Q^2*R = Q^2*P^2*R)
    (hA : NoCoordPlane (lowTriple P Q R '' (↑A : Set _))) :
    NoCoordPlane (lowTriple Q P R '' (↑(transportCyclicSet he A) : Set _)) := by
  rw [noPlane_iff_each_residue_not_constant] at hA ⊢
  refine ⟨?_,?_,?_⟩
  · exact (transportCyclicSet_residue_plane_iff he
      (dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _))
      (dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _)) A).mp hA.2.1
  · exact (transportCyclicSet_residue_plane_iff he
      (dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _))
      (dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _)) A).mp hA.1
  · exact (transportCyclicSet_residue_plane_iff he (Nat.dvd_mul_left _ _)
      (Nat.dvd_mul_left _ _) A).mp hA.2.2

end FugledeP2Q2R

#print axioms FugledeP2Q2R.noPlane_swap_squared_primes
