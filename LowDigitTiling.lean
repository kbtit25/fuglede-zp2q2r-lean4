module

public import PrimeEquidistribution
public import ProjectionLift
public import LoneTopCenter

public section

open scoped BigOperators ZMod
open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private theorem dft_residueCounts {p k : ℕ} [NeZero p] [NeZero k] [NeZero (p * k)]
    (A : Finset (ZMod (p * k))) (b : ZMod p) :
    𝓕 (fun x : ZMod p => (residueCount (Nat.dvd_mul_right p k) A x : ℂ)) b =
      ∑ a ∈ A, character (p * k) a (scaledPoint p k (-b)) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right p k) (ZMod p)
  rw [dft_eq_sum_character]
  have hterm (a : ZMod (p * k)) :
      character (p * k) a (scaledPoint p k (-b)) = character p (f a) (-b) := by
    calc
      _ = character (p * k) (scaledPoint p k (-b)) a := by simp only [character_eq_stdAddChar,mul_comm]
      _ = character p (-b) (f a) := character_scaledPoint (-b) a
      _ = _ := by simp only [character_eq_stdAddChar,mul_comm]
  simp only [hterm]
  rw [← Finset.sum_fiberwise A f (fun a => character p (f a) (-b))]
  apply Finset.sum_congr rfl
  intro x _
  change character p x (-b) * ↑(A.filter (fun a => f a = x)).card =
    ∑ a ∈ A.filter (fun a => f a = x), character p (f a) (-b)
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

/-! Orthogonality detects the quotient marginal without a size assumption. -/
theorem quotient_fibers_uniform_of_full_vanishing {n m : ℕ} [NeZero n] [NeZero m]
    (hd : m ∣ n) (A : Finset (ZMod n))
    (hvan : ∀ d : ℕ, d ∣ m → d ≠ 1 → cyclotomic d ℤ ∣ maskPolynomial A) :
    ∀ x y : ZMod m, residueCount hd A x = residueCount hd A y := by
  classical
  obtain ⟨k,hk⟩ := hd
  subst n
  let : NeZero k := ⟨fun he => (NeZero.ne (m*k)) (by simp [he])⟩
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  let F : ZMod m → ℂ := fun x => residueCount (Nat.dvd_mul_right m k) A x
  have hon (b : ZMod m) (hb : b ≠ 0) : 𝓕 F b = 0 := by
    change 𝓕 (fun x : ZMod m => (residueCount (Nat.dvd_mul_right m k) A x : ℂ)) b = 0
    rw [dft_residueCounts]
    have hdvd : addOrderOf (scaledPoint m k (-b)) ∣ m := by
      rw [scaledPoint_addOrder]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    have hne : addOrderOf (scaledPoint m k (-b)) ≠ 1 := by
      rw [scaledPoint_addOrder, addOrderOf_neg]
      exact fun hz => hb (AddMonoid.addOrderOf_eq_one_iff.mp hz)
    exact (spectral_sum_zero_iff_cyclotomic_order A _).mpr (hvan _ hdvd hne)
  have hf (x : ZMod m) : F x = (m : ℂ)⁻¹ * 𝓕 F 0 := by
    rw [fourier_inversion F x]
    congr 1
    have he := Finset.sum_eq_single (0 : ZMod m)
      (s := Finset.univ) (f := fun b => character m x b * 𝓕 F b)
      (fun b _ hb => by rw [hon b hb, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim)
    simpa only [character_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one, one_mul] using he
  intro x y
  exact Nat.cast_injective (R := ℂ) ((hf x).trans (hf y).symm)

theorem card_eq_quotient_mul_residueCount {n m : ℕ} [NeZero n] [NeZero m]
    (hd : m ∣ n) (A : Finset (ZMod n))
    (hvan : ∀ d : ℕ, d ∣ m → d ≠ 1 → cyclotomic d ℤ ∣ maskPolynomial A)
    (r : ZMod m) : A.card = m * residueCount hd A r := by
  classical
  calc
    A.card = ∑ j : ZMod m, residueCount hd A j :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ _ : ZMod m, residueCount hd A r :=
      Finset.sum_congr rfl (fun j _ => quotient_fibers_uniform_of_full_vanishing hd A hvan j r)
    _ = _ := by simp [ZMod.card]

/-- Vanishing at every nontrivial character order in a quotient, together
with the minimal possible positive size, gives exactly one point per fiber. -/
theorem quotient_unique_of_full_vanishing {n m : ℕ} [NeZero n] [NeZero m]
    (hd : m ∣ n) (A : Finset (ZMod n)) (hs : A.card = m)
    (hvan : ∀ d : ℕ, d ∣ m → d ≠ 1 → cyclotomic d ℤ ∣ maskPolynomial A) :
    ∀ x : ZMod m, ∃! a, a ∈ A ∧ ZMod.castHom hd (ZMod m) a = x := by
  classical
  let f := ZMod.castHom hd (ZMod m)
  have hcard (x : ZMod m) : (A.filter (fun a => f a = x)).card = 1 := by
    have h0 (y : ZMod m) : (A.filter (fun a => f a = y)).card =
        (A.filter (fun a => f a = x)).card := by
      exact quotient_fibers_uniform_of_full_vanishing hd A hvan y x
    have hcount : A.card = m * (A.filter (fun a => f a = x)).card := by
      calc
        A.card = ∑ y : ZMod m, (A.filter (fun a => f a = y)).card :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        _ = ∑ _ : ZMod m, (A.filter (fun a => f a = x)).card :=
          Finset.sum_congr rfl (fun y _ => h0 y)
        _ = _ := by simp [ZMod.card]
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne m))
    rw [← hcount, hs, mul_one]
  have huniq (x : ZMod m) : ∃! a, a ∈ A ∧ f a = x := by
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (hcard x)
    refine ⟨a, Finset.mem_filter.mp (ha.symm ▸ Finset.mem_singleton_self a), ?_⟩
    intro b hb
    exact Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr hb)
  exact huniq

theorem tiles_of_full_quotient_vanishing {n m : ℕ} [NeZero n] [NeZero m]
    (hd : m ∣ n) (A : Finset (ZMod n)) (hs : A.card = m)
    (hvan : ∀ d : ℕ, d ∣ m → d ≠ 1 → cyclotomic d ℤ ∣ maskPolynomial A) :
    Tiles n A := by
  classical
  let f := ZMod.castHom hd (ZMod m)
  have huniq (x : ZMod m) : ∃! a, a ∈ A ∧ f a = x :=
    quotient_unique_of_full_vanishing hd A hs hvan x
  let f' : ZMod n →+ ZMod m := f.toAddMonoidHom
  have hinj : Set.InjOn f' (↑A : Set _) := by
    intro a ha b hb he
    obtain ⟨c,_,hc⟩ := huniq (f a)
    exact (hc a ⟨ha,rfl⟩).trans (hc b ⟨hb,he.symm⟩).symm
  apply tiles_lift_of_injOn f' A {0} hinj
  intro x
  have hx : x ∈ A.image f' := by
    obtain ⟨a,ha,_⟩ := huniq x
    exact Finset.mem_image.mpr ⟨a,ha.1,ha.2⟩
  refine ⟨(x,0), ⟨hx,Finset.mem_singleton_self _,add_zero _⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨_,hb,hab⟩
  have he : b = 0 := Finset.mem_singleton.mp hb
  subst b
  change a + 0 = x at hab
  rw [add_zero] at hab
  simp [hab]

theorem all_divisor_modes_of_seven_low_modes {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P^2*Q^2*R))) 
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hPQ0 : cyclotomic (P*Q) ℤ ∣ maskPolynomial A)
    (hPR0 : cyclotomic (P*R) ℤ ∣ maskPolynomial A)
    (hQR0 : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hN0 : cyclotomic (P*Q*R) ℤ ∣ maskPolynomial A) :
    ∀ d : ℕ, d ∣ P*Q*R → d ≠ 1 → cyclotomic d ℤ ∣ maskPolynomial A := by
  intro d hdd hn
  obtain ⟨e,f,he,hf,rfl⟩ := dvd_mul.mp hdd
  obtain ⟨g,k,hg,hk,rfl⟩ := dvd_mul.mp he
  rcases (Nat.dvd_prime hP).mp hg with rfl | rfl <;>
    rcases (Nat.dvd_prime hQ).mp hk with rfl | rfl <;>
    rcases (Nat.dvd_prime hR).mp hf with rfl | rfl <;>
    (try simp only [one_mul,mul_one] at hn ⊢) <;>
    first
    | exact (hn rfl).elim
    | exact hR0
    | exact hQ0
    | exact hQR0
    | exact hP0
    | exact hPR0
    | exact hPQ0
    | exact hN0

theorem tiles_of_seven_low_modes {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A : Finset (ZMod (P^2*Q^2*R))) (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hPQ0 : cyclotomic (P*Q) ℤ ∣ maskPolynomial A)
    (hPR0 : cyclotomic (P*R) ℤ ∣ maskPolynomial A)
    (hQR0 : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hN0 : cyclotomic (P*Q*R) ℤ ∣ maskPolynomial A) :
    Tiles (P^2*Q^2*R) A := by
  let : NeZero (P*Q*R) := ⟨(Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos).ne'⟩
  have hd : P*Q*R ∣ P^2*Q^2*R := ⟨P*Q, by ring⟩
  exact tiles_of_full_quotient_vanishing hd A hs
    (all_divisor_modes_of_seven_low_modes hP hQ hR A hP0 hQ0 hR0 hPQ0 hPR0 hQR0 hN0)

/-- The ordered-odd balanced missing-top branch now gives actual tiling
of the missing-top member once its three pure low modes vanish. -/
theorem tiles_balanced_missing_top_of_pure_low_modes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hPlane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    Tiles (P^2*Q^2*R) A := by
  obtain ⟨_,hPQ0,hPR0,hQR0,hN0⟩ := balanced_missing_top_no_plane_forces_mixed_low_modes
    hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hTop hPlane
  exact tiles_of_seven_low_modes hP hQ hR A hs hP0 hQ0 hR0 hPQ0 hPR0 hQR0 hN0

theorem quotient_unique_balanced_missing_top_of_pure_low_modes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP3 : 3 ≤ P) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hPlane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    ∀ x : ZMod (P*Q*R), ∃! a, a ∈ A ∧
      ZMod.castHom (show P*Q*R ∣ P^2*Q^2*R from ⟨P*Q, by ring⟩) (ZMod (P*Q*R)) a = x := by
  let : NeZero (P*Q*R) := ⟨(Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos).ne'⟩
  obtain ⟨_,hPQ0,hPR0,hQR0,hN0⟩ := balanced_missing_top_no_plane_forces_mixed_low_modes
    hP hQ hR hP3 hPQ hQR A B h hs hP0 hQ0 hTop hPlane
  exact quotient_unique_of_full_vanishing (show P*Q*R ∣ P^2*Q^2*R from ⟨P*Q, by ring⟩)
    A hs (all_divisor_modes_of_seven_low_modes hP hQ hR A hP0 hQ0 hR0 hPQ0 hPR0 hQR0 hN0)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_of_full_quotient_vanishing

#print axioms FugledeP2Q2R.tiles_balanced_missing_top_of_pure_low_modes

#print axioms FugledeP2Q2R.quotient_unique_of_full_vanishing

#print axioms FugledeP2Q2R.quotient_unique_balanced_missing_top_of_pure_low_modes
