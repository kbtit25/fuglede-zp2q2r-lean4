module

public import LowDigitTiling
public import BothFullModes
public import BothFullSingletonClosure

public section

open Polynomial

namespace FugledeP2Q2R

/-- With balanced size and uniform low QR marginal, A's two large
zeros force P-periodicity: a whole Q-line cannot fit in a fiber of
mass P when P<Q. -/
theorem P_period_of_balanced_uniform_QR_and_two_top_modes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q)
    (A : Finset (ZMod (P^2*Q^2*R))) (hs : A.card = P*Q*R)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hQR0 : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hMix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hTop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    ∀ a ∈ A, ∀ s : ZMod (P^2*Q^2*R), P • s = 0 → a+s ∈ A := by
  classical
  let n := P^2*Q^2*R
  let : NeZero (Q*R) := ⟨mul_ne_zero hQ.ne_zero hR.ne_zero⟩
  have hd : Q*R ∣ n := ⟨P^2*Q,by dsimp [n]; ring⟩
  let f := ZMod.castHom hd (ZMod (Q*R))
  have hvan (d : ℕ) (hdd : d ∣ Q*R) (h1 : d ≠ 1) :
      cyclotomic d ℤ ∣ maskPolynomial A := by
    obtain ⟨u,v,hu,hv,rfl⟩ := dvd_mul.mp hdd
    rcases (Nat.dvd_prime hQ).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hR).mp hv with rfl | rfl <;>
      (try simp only [one_mul,mul_one] at h1 ⊢) <;>
      first | exact (h1 rfl).elim | exact hQ0 | exact hR0 | exact hQR0
  have hcount (r : ZMod (Q*R)) : residueCount hd A r = P := by
    have e := card_eq_quotient_mul_residueCount hd A hvan r
    rw [hs, show P*Q*R = (Q*R)*P by ring] at e
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hQ.pos hR.pos) e).symm
  intro a ha
  apply (pure_torsion_line_through_point_of_two_top_modes hP hQ hR A hMix hTop a ha).resolve_right
  intro hline
  let t : ZMod n := (n/Q : ℕ)
  have hq : Q ∣ n := dvd_trans (dvd_pow_self Q (by decide))
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
  have ht : addOrderOf t = Q := addOrderOf_cast_cofactor hq
  have ht0 : Q • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
  have hft : f t = 0 := by
    change f (↑(n/Q : ℕ)) = 0
    have hEq : n/Q = (Q*R)*P^2 := by
      rw [show n = ((Q*R)*P^2)*Q by dsimp [n]; ring, Nat.mul_div_cancel _ hQ.pos]
    rw [hEq, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  let C := A.filter (fun x => f x = f a)
  let g : Fin Q → ZMod n := fun i => a + i.val • t
  have hi : Function.Injective g := by
    intro u v huv
    apply Fin.ext
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ (add_left_cancel huv) <;> simp [ht]
  have hmem (i : Fin Q) : g i ∈ C := by
    apply Finset.mem_filter.mpr
    refine ⟨hline _ ?_,?_⟩
    · rw [smul_comm Q i.val, ht0, nsmul_zero]
    · simp [g, map_add, hft]
  have hle : Q ≤ C.card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin Q))) g
        (fun i _ => hmem i) hi.injOn
  change Q ≤ residueCount hd A (f a) at hle
  exact hPQ.not_ge ((hcount (f a)) ▸ hle)

/-- The verified periodic case gives both actual tilings via the
specified prime-index quotient and its common complement. -/
theorem tiles_both_of_balanced_QR_marginal_and_two_top_modes {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = P*Q*R)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hQR0 : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hMix : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    (hTop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (lower : PeriodicDescentInputs (P*Q^2*R)) :
    Tiles (P^2*Q^2*R) A ∧ Tiles (P^2*Q^2*R) B := by
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  exact tiles_both_of_torsion_closure_of_eq hP.pos (by ring) A B hA h
    (P_period_of_balanced_uniform_QR_and_two_top_modes hP hQ hR hPQ A hs hQ0 hR0 hQR0 hMix hTop)
    lower.spectralTile lower.commonComplement

/-- A torsion-closed finite set has cardinality divisible by the
torsion order: it is a full preimage in a cyclic quotient. -/
theorem dvd_card_of_torsion_closed_cyclic {n m d : ℕ} [NeZero n]
    (hn : n = m*d) (hd : 0 < d) (C : Finset (ZMod n))
    (hp : ∀ x ∈ C, ∀ s : ZMod n, d • s = 0 → x+s ∈ C) :
    d ∣ C.card := by
  subst n
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero m := ⟨fun h => (NeZero.ne (m*d)) (by simp [h])⟩
  rw [eq_fiberPreimage_of_torsion_closure C hp, card_fiberPreimage]
  exact Nat.dvd_mul_left _ _

/-- With the additional low P zero, the implied P-period contradicts
the balanced size, without any lower Fuglede input. -/
theorem balanced_QR_marginal_forces_square_square_nonzero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hPR : P ≠ R)
    (A : Finset (ZMod (P^2*Q^2*R))) (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hQR0 : cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hTop : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
  intro hMix
  classical
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  have hn : n = (P*Q^2*R)*P := by dsimp [n]; ring
  have hd : P ∣ n := ⟨P*Q^2*R,by rw [hn, mul_comm (P*Q^2*R) P]⟩
  let f := ZMod.castHom hd (ZMod P)
  let C := A.filter (fun x => f x = 0)
  have hz (s : ZMod n) (hs : P • s = 0) : f s = 0 := by
    have hdiv : n ∣ P*s.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rwa [Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    have hdiv' : P*Q^2*R ∣ s.val := by
      apply (Nat.mul_dvd_mul_iff_left hP.pos).mp
      rwa [mul_comm P (P*Q^2*R),← hn]
    change ZMod.castHom hd (ZMod P) s = 0
    conv_lhs => rw [← ZMod.natCast_zmod_val s, map_natCast]
    apply (ZMod.natCast_eq_zero_iff s.val P).mpr
    exact ((Nat.dvd_mul_right P (Q^2)).trans (Nat.dvd_mul_right (P*Q^2) R)).trans hdiv'
  have hclosed (x : ZMod n) (hx : x ∈ C) (s : ZMod n) (hs' : P • s = 0) : x+s ∈ C := by
    obtain ⟨hxA,hx0⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · exact P_period_of_balanced_uniform_QR_and_two_top_modes hP hQ hR hPQ
        A hs hQ0 hR0 hQR0 hMix hTop x hxA s hs'
    · rw [map_add,hz s hs',add_zero]
      exact hx0
  have hdiv := dvd_card_of_torsion_closed_cyclic hn hP.pos C hclosed
  have hc := card_eq_prime_mul_residueCount hP A hd hP0 0
  have he : C.card = Q*R := by
    change A.card = P*C.card at hc
    rw [hs,show P*Q*R = P*(Q*R) by ring] at hc
    exact (Nat.eq_of_mul_eq_mul_left hP.pos hc).symm
  rw [he] at hdiv
  rcases hP.dvd_mul.mp hdiv with h | h
  · exact hPQ.ne (((Nat.dvd_prime hQ).mp h).resolve_left hP.ne_one)
  · exact hPR (((Nat.dvd_prime hR).mp h).resolve_left hP.ne_one)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.P_period_of_balanced_uniform_QR_and_two_top_modes

#print axioms FugledeP2Q2R.tiles_both_of_balanced_QR_marginal_and_two_top_modes

#print axioms FugledeP2Q2R.balanced_QR_marginal_forces_square_square_nonzero
