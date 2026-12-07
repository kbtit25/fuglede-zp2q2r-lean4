module

public import EvenSquaredOddBalancedRouter
public import BothFullSingletonClosure

/-! The squared-even odd-divisor QR branch: route the degenerate boxes
as R-lines, and combine the verified geometric alternatives. -/

public section
open Polynomial
namespace FugledeP2Q2R

/-- An exact complementary box with an empty side in the R-coordinate
has a constant R-membership pattern. Only genuinely occupied boxes
need the checkerboard branch. -/
theorem even_squared_cell_lines_or_genuine_board {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    let M := fun x y z => e.symm ((x,y),z) ∈ B
    (∀ (y y' : ZMod (Q*Q)) (z : ZMod R), qLow Q y = v → qLow Q y' = v →
      (M a y z ↔ M a y' z) ∧ (M (a+2) y z ↔ M (a+2) y' z)) ∨
    (∀ (y : ZMod (Q*Q)) (z z' : ZMod R), qLow Q y = v →
      (M a y z ↔ M a y z') ∧ (M (a+2) y z ↔ M (a+2) y z')) ∨
    EvenSquaredNondegenerateBoard e B := by
  classical
  rcases even_square_top_zero_cell_dispatch hQ hR hQ2 hR2 hQR A B h hTopB hA2 a v with
    hQline | hRline | ⟨Y,Z,hY,hYc,hboard⟩
  · exact Or.inl hQline
  · exact Or.inr (Or.inl hRline)
  · by_cases hgen : Z.Nonempty ∧ ∃ z, z ∉ Z
    · exact Or.inr (Or.inr (show EvenSquaredNondegenerateBoard _ _ from
        ⟨a,v,Y,Z,hY,hYc,hgen.1,hgen.2,hboard⟩))
    · have hconst (z z' : ZMod R) : z ∈ Z ↔ z' ∈ Z := by
        constructor
        · intro hz
          by_contra hz'
          exact hgen ⟨⟨z,hz⟩,z',hz'⟩
        · intro hz'
          by_contra hz
          exact hgen ⟨⟨z',hz'⟩,z,hz⟩
      right; left
      intro y z z' hy
      have hpar := (show ∀ x : ZMod 4, evenParity (x+2) = evenParity x by decide) a
      exact ⟨(hboard a y z rfl hy).trans (by rw [hconst z z']; exact (hboard a y z' rfl hy).symm),
        (hboard (a+2) y z hpar hy).trans (by rw [hconst z z']; exact (hboard (a+2) y z' hpar hy).symm)⟩

private theorem evenComplete_mod_annihilator {m l : ℕ} (hm : m.Coprime l) (a : ZMod m)
    (ha : l • a = 0) : a = 0 := by
  have hm0 : m • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hmd : addOrderOf a ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm0
  have hld : addOrderOf a ∣ l := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp (hm ▸ Nat.dvd_gcd hmd hld))

private theorem evenComplete_Q_torsion_CRT {Q R : ℕ}
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hQR : Q ≠ R)
    [NeZero Q] [NeZero (Q*Q)]
    (t : ZMod (2^2*Q^2*R)) (ht : Q • t = 0) :
    ∃ v : ZMod (Q*Q), e t = ((0,v),0) ∧ qLow Q v = 0 := by
  have hQt : Q • e t = 0 := by rw [← map_nsmul,ht,map_zero]
  have h4Q : (4 : ℕ).Coprime Q := by
    simpa using ((Nat.coprime_primes Nat.prime_two hQ).mpr hQ2.symm).pow_left 2
  have hRQ := (Nat.coprime_primes hR hQ).mpr hQR.symm
  have hx : (e t).1.1 = 0 := evenComplete_mod_annihilator h4Q _
    (congrArg (fun a : EvenSquareCRT Q R => a.1.1) hQt)
  have hz : (e t).2 = 0 := evenComplete_mod_annihilator hRQ _
    (congrArg (fun a : EvenSquareCRT Q R => a.2) hQt)
  refine ⟨(e t).1.2, Prod.ext (Prod.ext hx rfl) hz,?_⟩
  exact primeSquare_cast_eq_zero_of_small_order (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (congrArg (fun a : EvenSquareCRT Q R => a.1.2) hQt))

private theorem evenComplete_R_torsion_CRT {Q R : ℕ}
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (t : ZMod (2^2*Q^2*R)) (ht : R • t = 0) :
    ∃ v : ZMod R, e t = ((0,0),v) := by
  have hRt : R • e t = 0 := by rw [← map_nsmul,ht,map_zero]
  have h4R : (4 : ℕ).Coprime R := by
    simpa using ((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2
  have hQR' := (Nat.coprime_primes hQ hR).mpr hQR
  have hx : (e t).1.1 = 0 := evenComplete_mod_annihilator h4R _
    (congrArg (fun a : EvenSquareCRT Q R => a.1.1) hRt)
  have hy : (e t).1.2 = 0 := evenComplete_mod_annihilator (hQR'.mul_left hQR') _
    (congrArg (fun a : EvenSquareCRT Q R => a.1.2) hRt)
  exact ⟨(e t).2, Prod.ext (Prod.ext hx hy) rfl⟩

/-- If no genuine Q/R checkerboard occurs, the top-zero side is split into
disjoint genuinely Q-periodic and R-periodic pieces. The proof keeps
the full high-2 coordinate and uses the already-verified common
direction of the two layers inside each cell. -/
theorem even_square_no_genuine_board_periodic_split {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hboard : ¬ EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    ∃ D E : Finset (ZMod (2^2*Q^2*R)),
      Disjoint D E ∧ D ∪ E = B ∧
      (∀ b ∈ D, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → b+t ∈ D) ∧
      (∀ b ∈ E, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → b+t ∈ E) := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let D := singletonTwoFullLinePart Q B
  let E := B \ D
  have hD (b) : b ∈ D ↔ b ∈ B ∧ ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → b+t ∈ B :=
    mem_singletonTwoFullLinePart B b
  have hE (b) : b ∈ E ↔ b ∈ B ∧ b ∉ D := Finset.mem_sdiff
  refine ⟨D,E,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun b hd he => ((hE b).mp he).2 hd)
  · ext b
    rw [Finset.mem_union,hE]
    constructor
    · rintro (hd | ⟨hb,_⟩)
      · exact ((hD b).mp hd).1
      · exact hb
    · intro hb
      by_cases hd : b ∈ D
      · exact Or.inl hd
      · exact Or.inr ⟨hb,hd⟩
  · intro b hb t ht
    have hp := ((hD b).mp hb).2
    refine (hD _).mpr ⟨hp t ht,?_⟩
    intro s hs
    rw [add_assoc]
    apply hp
    rw [nsmul_add,ht,hs,add_zero]
  · intro b hb t ht
    obtain ⟨hbB,hbD⟩ := (hE b).mp hb
    generalize hbC : e b = xyz
    rcases xyz with ⟨⟨x,y⟩,z⟩
    have hb' : e.symm ((x,y),z) ∈ B := by rwa [← hbC,e.symm_apply_apply]
    have hqTrans (b' : ZMod (2^2*Q^2*R)) (y' : ZMod (Q*Q)) (z' : ZMod R)
        (hbC' : e b' = ((x,y'),z')) (s) (hs : Q • s = 0) :
        ∃ v : ZMod (Q*Q), qLow Q (y'+v) = qLow Q y' ∧
          b'+s = e.symm ((x,y'+v),z') := by
      obtain ⟨v,hvC,hv⟩ := evenComplete_Q_torsion_CRT e hQ hR hQ2 hQR s hs
      refine ⟨v,by rw [map_add,hv,add_zero],?_⟩
      apply e.injective
      rw [e.apply_symm_apply,map_add,hbC',hvC]
      change ((x+0,y'+v),z'+0) = ((x,y'+v),z')
      simp
    rcases even_squared_cell_lines_or_genuine_board hQ hR hQ2 hR2 hQR A B h hTopB hA2 x (qLow Q y) with
      hQline | hRline | hboard'
    · exfalso
      apply hbD
      refine (hD b).mpr ⟨hbB,?_⟩
      intro s hs
      obtain ⟨v,hv,he⟩ := hqTrans b y z hbC s hs
      rw [he]
      exact (hQline y (y+v) z rfl hv).1.mp hb'
    · obtain ⟨w,hwC⟩ := evenComplete_R_torsion_CRT e hQ hR hR2 hQR t ht
      have hbtC : e (b+t) = ((x,y),z+w) := by
        rw [map_add,hbC,hwC]
        change ((x+0,y+0),z+w) = ((x,y),z+w)
        simp
      have hbt : b+t = e.symm ((x,y),z+w) := e.injective (hbtC.trans (e.apply_symm_apply _).symm)
      have hbtB : b+t ∈ B := hbt.symm ▸ (hRline y z (z+w) rfl).1.mp hb'
      refine (hE _).mpr ⟨hbtB,?_⟩
      intro hbtD
      apply hbD
      refine (hD b).mpr ⟨hbB,?_⟩
      intro s hs
      obtain ⟨v,hv,he⟩ := hqTrans b y z hbC s hs
      obtain ⟨v',hv',he'⟩ := hqTrans (b+t) y (z+w) hbtC s hs
      have hvv : v = v' := by
        obtain ⟨u,huC,hu⟩ := evenComplete_Q_torsion_CRT e hQ hR hQ2 hQR s hs
        have hsame (b' : ZMod (2^2*Q^2*R)) (z' : ZMod R)
            (hCb : e b' = ((x,y),z')) (v₀ : ZMod (Q*Q))
            (hh : b'+s = e.symm ((x,y+v₀),z')) : v₀ = u := by
          have hj := congrArg (fun a => (e a).1.2) hh
          rw [map_add, hCb, huC, e.apply_symm_apply] at hj
          exact (add_left_cancel hj).symm
        exact (hsame b z hbC v he).trans (hsame (b+t) (z+w) hbtC v' he').symm
      have hh := ((hD (b+t)).mp hbtD).2 s hs
      rw [he',← hvv] at hh
      rw [he]
      exact (hRline (y+v) (z+w) z hv).1.mp hh
    · exact (hboard hboard').elim

/-- At the odd divisor QR, a checkerboard-free member with primitive
zero must have a global odd-prime period: two nonempty prime-periodic
pieces would each have cardinality divisible by QR. -/
theorem even_square_odd_divisor_no_genuine_board_is_periodic {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = Q*R)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hboard : ¬ EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    (∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → b+t ∈ B) ∨
    (∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → b+t ∈ B) := by
  have hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A := by
    intro hz
    have ht := prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two A (by simpa using hz)
    rw [hs,Nat.prime_two.dvd_mul] at ht
    exact ht.elim (fun hh => hQ2 (((Nat.dvd_prime hQ).mp hh).resolve_left (by decide)).symm)
      (fun hh => hR2 (((Nat.dvd_prime hR).mp hh).resolve_left (by decide)).symm)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    even_square_no_genuine_board_periodic_split hQ hR hQ2 hR2 hQR A B h hTopB hA2 hboard
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · exfalso
      have hdQ : Q ∣ 2^2*Q^2*R := (dvd_pow_self Q (by decide)).trans
        ((Nat.dvd_mul_left _ (2^2)).trans (Nat.dvd_mul_right _ R))
      have hdR : R ∣ 2^2*Q^2*R := Nat.dvd_mul_left _ _
      obtain ⟨hcd,hce⟩ :=
        both_prime_parts_dvd_of_periodic_split hQ hR hQR hdQ hdR A B D E h hd he hDE hu hD hE
      have hleD := Nat.le_of_dvd (Finset.card_pos.mpr hd) hcd
      have hleE := Nat.le_of_dvd (Finset.card_pos.mpr he) hce
      have hsum : D.card + E.card = Q*R := by
        rw [← Finset.card_union_of_disjoint hDE,hu,h.1,hs]
      have hpos : 0 < Q*R := Nat.mul_pos hQ.pos hR.pos
      omega
    · have he' : D = B := by simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hu
      exact Or.inl (he' ▸ hD)
  · have hd' : E = B := by simpa [Finset.not_nonempty_iff_eq_empty.mp hd] using hu
    exact Or.inr (hd' ▸ hE)

/-- Two primitive zeros at odd divisor QR always force either a
native parity coset or an actual odd-prime period in one member. -/
theorem even_squared_odd_divisor_both_top_zero_plane_or_period {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B) :
    (∃ u : ZMod 2, ∀ a ∈ A, (lowTriple 2 Q R a).1 = u) ∨
    ((∀ a ∈ A, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → a+t ∈ A) ∨
      (∀ a ∈ A, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → a+t ∈ A)) ∨
    ((∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → b+t ∈ B) ∨
      (∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → b+t ∈ B)) := by
  classical
  by_cases hba : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) A
  · by_cases hbb : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B
    · exact Or.inl (even_squared_odd_divisor_two_boards_forces_parity_plane
        hQ hR hQ2 hR2 hQR A B h hs hTA hTB hba hbb)
    · exact Or.inr (Or.inr (even_square_odd_divisor_no_genuine_board_is_periodic
        hQ hR hQ2 hR2 hQR A B h hs hTB hbb))
  · exact Or.inr (Or.inl (even_square_odd_divisor_no_genuine_board_is_periodic
      hQ hR hQ2 hR2 hQR B A (isSpectrum_swap h) (h.1.trans hs) hTA hba))

/-- Both sides actually tile at the odd divisor QR and both top zeros,
conditional only on the exact lower spectral/periodic lift packages.
The parity-coset branch does not need a common-complement input. -/
theorem tiles_both_even_squared_odd_divisor_both_top_zero {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (lowerParity : ∀ C : Finset (ZMod (2*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C)
    (lowerQ : PeriodicDescentInputs (2^2*Q*R))
    (lowerR : PeriodicDescentInputs (2^2*Q^2)) :
    Tiles _ A ∧ Tiles _ B := by
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos hQ.pos hR.pos)
  have hB : B.Nonempty := Finset.card_pos.mp ((h.1.trans hs).symm ▸ Nat.mul_pos hQ.pos hR.pos)
  have go (C D : Finset (ZMod (2^2*Q^2*R))) (hC : C.Nonempty) (hCD : IsSpectrum _ C D)
      (hp : (∀ a ∈ C, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → a+t ∈ C) ∨
        (∀ a ∈ C, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → a+t ∈ C)) :
      Tiles _ C ∧ Tiles _ D := by
    rcases hp with hpQ | hpR
    · exact tiles_both_of_torsion_closure_of_eq hQ.pos
        (show 2^2*Q^2*R = (2^2*Q*R)*Q by ring) C D hC hCD hpQ lowerQ.spectralTile lowerQ.commonComplement
    · exact tiles_both_of_torsion_closure_of_eq hR.pos rfl
        C D hC hCD hpR lowerR.spectralTile lowerR.commonComplement
  rcases even_squared_odd_divisor_both_top_zero_plane_or_period hQ hR hQ2 hR2 hQR A B h hs hTA hTB
    with ⟨u,hpar⟩ | hpA | hpB
  · have hd : 2 ∣ 2^2*Q^2*R := ⟨2*Q^2*R,by ring⟩
    exact (tiles_both_of_prime_index_coset hd (by decide : 0 < 2)
      (show 2^2*Q^2*R = (2*Q^2*R)*2 by ring) B A hB (isSpectrum_swap h) u hpar lowerParity).symm
  · exact go A B hA h hpA
  · exact (go B A hB (isSpectrum_swap h) hpB).symm

end FugledeP2Q2R
#print axioms FugledeP2Q2R.even_squared_cell_lines_or_genuine_board
#print axioms FugledeP2Q2R.even_square_no_genuine_board_periodic_split
#print axioms FugledeP2Q2R.even_square_odd_divisor_no_genuine_board_is_periodic
#print axioms FugledeP2Q2R.even_squared_odd_divisor_both_top_zero_plane_or_period
#print axioms FugledeP2Q2R.tiles_both_even_squared_odd_divisor_both_top_zero
