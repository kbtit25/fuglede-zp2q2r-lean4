module

public import EvenSquaredBalancedDispatch
public import SingletonTwoPartSizes
public import SingletonTwoPeriodicSplit

/-! The checkerboard-free odd-divisor reduction at the squared even prime. -/

public section
open scoped BigOperators
open Polynomial
namespace FugledeP2Q2R

/-- Exact complementary boxes in a single low (parity,Q) cell. -/
def EvenSquaredBoard {Q R : ℕ}
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (B : Finset (ZMod (2^2*Q^2*R))) : Prop :=
  ∃ (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R)),
    (∃ y ∈ Y, qLow Q y = v) ∧ (∃ y ∉ Y, qLow Q y = v) ∧
    ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      (e.symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))

private theorem oddEven_mod_annihilator {m l : ℕ} (hm : m.Coprime l) (a : ZMod m)
    (ha : l • a = 0) : a = 0 := by
  have hm0 : m • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hmd : addOrderOf a ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm0
  have hld : addOrderOf a ∣ l := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp (hm ▸ Nat.dvd_gcd hmd hld))

private theorem oddEven_Q_torsion_CRT {Q R : ℕ}
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hQR : Q ≠ R)
    [NeZero Q] [NeZero (Q*Q)]
    (t : ZMod (2^2*Q^2*R)) (ht : Q • t = 0) :
    ∃ v : ZMod (Q*Q), e t = ((0,v),0) ∧ qLow Q v = 0 := by
  have hQt : Q • e t = 0 := by rw [← map_nsmul,ht,map_zero]
  have h4Q : (4 : ℕ).Coprime Q := by
    simpa using ((Nat.coprime_primes Nat.prime_two hQ).mpr hQ2.symm).pow_left 2
  have hRQ := (Nat.coprime_primes hR hQ).mpr hQR.symm
  have hx : (e t).1.1 = 0 := oddEven_mod_annihilator h4Q _
    (congrArg (fun a : EvenSquareCRT Q R => a.1.1) hQt)
  have hz : (e t).2 = 0 := oddEven_mod_annihilator hRQ _
    (congrArg (fun a : EvenSquareCRT Q R => a.2) hQt)
  refine ⟨(e t).1.2, Prod.ext (Prod.ext hx rfl) hz,?_⟩
  exact primeSquare_cast_eq_zero_of_small_order (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (congrArg (fun a : EvenSquareCRT Q R => a.1.2) hQt))

private theorem oddEven_R_torsion_CRT {Q R : ℕ}
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (t : ZMod (2^2*Q^2*R)) (ht : R • t = 0) :
    ∃ v : ZMod R, e t = ((0,0),v) := by
  have hRt : R • e t = 0 := by rw [← map_nsmul,ht,map_zero]
  have h4R : (4 : ℕ).Coprime R := by
    simpa using ((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2
  have hQR' := (Nat.coprime_primes hQ hR).mpr hQR
  have hx : (e t).1.1 = 0 := oddEven_mod_annihilator h4R _
    (congrArg (fun a : EvenSquareCRT Q R => a.1.1) hRt)
  have hy : (e t).1.2 = 0 := oddEven_mod_annihilator (hQR'.mul_left hQR') _
    (congrArg (fun a : EvenSquareCRT Q R => a.1.2) hRt)
  exact ⟨(e t).2, Prod.ext (Prod.ext hx hy) rfl⟩

/-- If no Q/R checkerboard occurs, the top-zero side is split into
disjoint genuinely Q-periodic and R-periodic pieces. The proof keeps
the full high-2 coordinate and uses the already-verified common
direction of the two layers inside each cell. -/
theorem even_square_no_board_periodic_split {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hboard : ¬ EvenSquaredBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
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
      obtain ⟨v,hvC,hv⟩ := oddEven_Q_torsion_CRT e hQ hR hQ2 hQR s hs
      refine ⟨v,by rw [map_add,hv,add_zero],?_⟩
      apply e.injective
      rw [e.apply_symm_apply,map_add,hbC',hvC]
      change ((x+0,y'+v),z'+0) = ((x,y'+v),z')
      simp
    rcases even_square_top_zero_cell_dispatch hQ hR hQ2 hR2 hQR A B h hTopB hA2 x (qLow Q y) with
      hQline | hRline | ⟨Y,Z,hY,hYc,hboard'⟩
    · exfalso
      apply hbD
      refine (hD b).mpr ⟨hbB,?_⟩
      intro s hs
      obtain ⟨v,hv,he⟩ := hqTrans b y z hbC s hs
      rw [he]
      exact (hQline y (y+v) z rfl hv).1.mp hb'
    · obtain ⟨w,hwC⟩ := oddEven_R_torsion_CRT e hQ hR hR2 hQR t ht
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
        obtain ⟨u,huC,hu⟩ := oddEven_Q_torsion_CRT e hQ hR hQ2 hQR s hs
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
    · exact (hboard ⟨x,qLow Q y,Y,Z,hY,hYc,hboard'⟩).elim

/-- At the odd divisor QR, a checkerboard-free member with primitive
zero must have a global odd-prime period: two nonempty prime-periodic
pieces would each have cardinality divisible by QR. -/
theorem even_square_odd_divisor_no_board_is_periodic {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = Q*R)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hboard : ¬ EvenSquaredBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    (∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → b+t ∈ B) ∨
    (∀ b ∈ B, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → b+t ∈ B) := by
  have hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A := by
    intro hz
    have ht := prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two A (by simpa using hz)
    rw [hs,Nat.prime_two.dvd_mul] at ht
    exact ht.elim (fun hh => hQ2 (((Nat.dvd_prime hQ).mp hh).resolve_left (by decide)).symm)
      (fun hh => hR2 (((Nat.dvd_prime hR).mp hh).resolve_left (by decide)).symm)
  obtain ⟨D,E,hDE,hu,hD,hE⟩ :=
    even_square_no_board_periodic_split hQ hR hQ2 hR2 hQR A B h hTopB hA2 hboard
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

set_option maxHeartbeats 1500000 in
/-- Any exact checkerboard forces the unsigned double-square mode to
be nonzero. If that mode vanished, its two-variable marginal would
satisfy the exact rectangle identity, but this board has both
cross-corners empty after summing over the singleton coordinate. -/
theorem even_square_board_forces_unsigned_double_square_nonzero {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (B : Finset (ZMod (2^2*Q^2*R)))
    (hboard : EvenSquaredBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B) :
    ¬ cyclotomic (2^2*Q^2) ℤ ∣ maskPolynomial B := by
  classical
  intro hz
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let n := 2^2*Q^2*R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  obtain ⟨a,v,Y,Z,⟨y,hy,hyv⟩,⟨y',hy',hy'v⟩,hboard⟩ := hboard
  let p (x : ZMod 4) (q : ZMod (Q*Q)) (z : ZMod R) : ZMod n := e.symm ((x,q),z)
  let w := p 0 0 1
  let s := p 2 0 0
  let t := p 0 (y'-y) 0
  have hw : addOrderOf w = R := by
    dsimp only [w,p]
    rw [AddEquiv.addOrderOf_eq,Prod.addOrderOf]
    change Nat.lcm (addOrderOf (0 : ZMod 4 × ZMod (Q*Q))) (addOrderOf (1 : ZMod R)) = R
    simp [addOrderOf_zero,ZMod.addOrderOf_one]
  have hs : 2 • s = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero,show e s = ((2,0),0) from e.apply_symm_apply _]
    change ((2 • (2 : ZMod 4),2 • (0 : ZMod (Q*Q))),2 • (0 : ZMod R)) = ((0,0),0)
    rw [show 2 • (2 : ZMod 4) = 0 by decide,nsmul_zero,nsmul_zero]
  have ht : Q • t = 0 := by
    have hlow : qLow Q (y'-y) = 0 := by rw [map_sub,hyv,hy'v,sub_self]
    have hkill := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hlow)
    apply e.injective
    rw [map_nsmul,map_zero,show e t = ((0,y'-y),0) from e.apply_symm_apply _]
    change ((Q • (0 : ZMod 4),Q • (y'-y)),Q • (0 : ZMod R)) = ((0,0),0)
    rw [hkill,nsmul_zero,nsmul_zero]
  let M (x : ZMod 4) (q : ZMod (Q*Q)) : ℕ :=
    (Finset.univ.filter (fun k : Fin R => p x q (k.val : ZMod R) ∈ B)).card
  have hM (x : ZMod 4) (q : ZMod (Q*Q)) :
      (M x q : ℂ) = alongOrbit R (indicator B) w (p x q 0) := by
    have hadd (k : Fin R) : p x q 0 + k.val • w = p x q (k.val : ZMod R) := by
      dsimp only [p,w]
      rw [← map_nsmul,← map_add]
      congr 1
      change ((x + k.val • (0 : ZMod 4), q + k.val • (0 : ZMod (Q*Q))),
        (0 : ZMod R) + k.val • (1 : ZMod R)) = ((x,q),(k.val : ZMod R))
      simp
    simp only [M,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      alongOrbit,hadd,indicator_apply]
  have hs₀ : p a y 0 + s = p (a+2) y 0 := by
    simp [p,s,← map_add]
  have haddQ : y + (y'-y) = y' := by abel
  have ht₀ : p a y 0 + t = p a y' 0 := by
    simp [p,t,← map_add,haddQ]
  have hst : p a y 0 + s + t = p (a+2) y' 0 := by
    simp [p,s,t,← map_add,haddQ]
  have he := square_square_mode_implies_marginal_rectangle Nat.prime_two hQ hR B hz w s t hw hs ht
    (p a y 0)
  rw [hst,hs₀,ht₀,← hM,← hM,← hM,← hM] at he
  have hmN : M (a+2) y' + M a y = M (a+2) y + M a y' := by exact_mod_cast he
  have hpar := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) a
  have hane := (show ∀ c : ZMod 4, c ≠ c+2 by decide) a
  have hn₀ (k : Fin R) : p a y' (k.val : ZMod R) ∉ B := by
    intro hm
    exact (by simpa [hane,hy'] using (hboard a y' _ rfl hy'v).mp hm : False)
  have hn₁ (k : Fin R) : p (a+2) y (k.val : ZMod R) ∉ B := by
    intro hm
    exact (by simpa [hane.symm,hy] using (hboard (a+2) y _ hpar hyv).mp hm : False)
  have hM₀ : M a y' = 0 := by simp [M,hn₀]
  have hM₁ : M (a+2) y = 0 := by simp [M,hn₁]
  let k₀ : Fin R := ⟨0,hR.pos⟩
  have hk₀ : (k₀.val : ZMod R) = 0 := by simp [k₀]
  by_cases hZ : (0 : ZMod R) ∈ Z
  · have hm : p a y (k₀.val : ZMod R) ∈ B := by
      rw [hk₀]
      exact (hboard a y _ rfl hyv).mpr (Or.inl ⟨rfl,hy,hZ⟩)
    have hpos : 0 < M a y := Finset.card_pos.mpr ⟨k₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    omega
  · have hm : p (a+2) y' (k₀.val : ZMod R) ∈ B := by
      rw [hk₀]
      exact (hboard (a+2) y' _ hpar hy'v).mpr (Or.inr ⟨rfl,hy',hZ⟩)
    have hpos : 0 < M (a+2) y' := Finset.card_pos.mpr ⟨k₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    omega

private theorem oddEven_qfiber_card {Q : ℕ} [NeZero Q] [NeZero (Q*Q)] (v : ZMod Q) :
    (Finset.univ.filter fun y : ZMod (Q*Q) => qLow Q y = v).card = Q := by
  classical
  let e := cyclicDigits Q Q
  have he (y : ZMod (Q * Q)) : (e y).1 = qLow Q y := cyclicDigits_fst Q Q y
  rw [← Finset.card_image_of_injective _ e.injective]
  have hset : Finset.image e (Finset.univ.filter fun y => qLow Q y = v) =
      {v} ×ˢ (Finset.univ : Finset (Fin Q)) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (he a).trans ha
    · intro hc
      exact ⟨e.symm c, (he _).symm.trans ((congrArg Prod.fst (e.apply_symm_apply c)).trans hc),
        e.apply_symm_apply c⟩
  rw [hset,Finset.card_product]
  simp

/-- The full squared-Q representatives of one low-Q class belonging to Y. -/
noncomputable def evenSquaredLowQPart {Q : ℕ} [NeZero Q] [NeZero (Q*Q)]
    (v : ZMod Q) (Y : Set (ZMod (Q*Q))) : Finset (ZMod (Q*Q)) := by
  classical
  exact Finset.univ.filter (fun y => qLow Q y = v ∧ y ∈ Y)

set_option maxHeartbeats 1000000 in
/-- If the opposite member misses the order QR, a nondegenerate actual
checkerboard has one singleton side in each box, in opposite directions.
Hence its number of actual points is Q+R-2. -/
theorem even_square_board_minimal_of_missing_QR {Q R : ℕ}
    [NeZero (2^2*Q^2*R)] [NeZero Q] [NeZero (Q*Q)] [NeZero R]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hmiss : ¬ cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R))
    (hY : ∃ y ∈ Y, qLow Q y = v) (hYc : ∃ y ∉ Y, qLow Q y = v)
    (hZ : Z.Nonempty) (hZc : ∃ z, z ∉ Z)
    (hboard : ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      ((evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))) :
    let F := evenSquaredLowQPart v Y
    let C := evenSquaredLowQPart v Yᶜ
    ((F.card = 1 ∧ Z.card = R-1 ∧ C.card = Q-1 ∧ (Zᶜ).card = 1) ∨
      (F.card = Q-1 ∧ Z.card = 1 ∧ C.card = 1 ∧ (Zᶜ).card = R-1)) ∧
      F.card*Z.card + C.card*(Zᶜ).card = Q+R-2 := by
  classical
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let L := (Finset.univ : Finset (ZMod (Q*Q))).filter (fun y => qLow Q y = v)
  let F := evenSquaredLowQPart v Y
  let C := evenSquaredLowQPart v Yᶜ
  change ((F.card = 1 ∧ Z.card = R-1 ∧ C.card = Q-1 ∧ (Zᶜ).card = 1) ∨
      (F.card = Q-1 ∧ Z.card = 1 ∧ C.card = 1 ∧ (Zᶜ).card = R-1)) ∧
      F.card*Z.card + C.card*(Zᶜ).card = Q+R-2
  have hFR : F = L.filter (· ∈ Y) := by
    simp only [F,L,evenSquaredLowQPart,Finset.filter_filter]
  have hCR : C = L.filter (· ∉ Y) := by
    simp only [C,L,evenSquaredLowQPart,Finset.filter_filter,Set.mem_compl_iff]
  have hFC : F.card + C.card = Q := by
    rw [hFR,hCR,Finset.card_filter_add_card_filter_not]
    exact oddEven_qfiber_card v
  have hZsum : Z.card + (Zᶜ).card = R := by rw [Finset.card_add_card_compl,ZMod.card]
  obtain ⟨y,hy,hyv⟩ := hY
  obtain ⟨y',hy',hy'v⟩ := hYc
  obtain ⟨z',hz'⟩ := hZc
  have hFp : 0 < F.card := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyv,hy⟩⟩
  have hCp : 0 < C.card := by
    rw [hCR]
    exact Finset.card_pos.mpr ⟨y',Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy'v⟩,hy'⟩⟩
  have hZp := Finset.card_pos.mpr hZ
  have hZcp : 0 < (Zᶜ).card := Finset.card_pos.mpr ⟨z',Finset.mem_compl.mpr hz'⟩
  have hforbid (x : ZMod 4) {q q' : ZMod (Q*Q)} {z₀ z₁ : ZMod R}
      (hq : qLow Q q = qLow Q q') (hqq : q ≠ q') (hzz : z₀ ≠ z₁)
      (hb : e.symm ((x,q),z₀) ∈ B) (hb' : e.symm ((x,q'),z₁) ∈ B) : False := by
    have hq0 : qLow Q (q-q') = 0 := by rw [map_sub,hq,sub_self]
    have hordQ : addOrderOf (q-q') = Q := ((Nat.dvd_prime hQ).mp
      (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hq0)).resolve_left
      (fun hc => hqq (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hc)))
    have hdvdR : addOrderOf (z₀-z₁) ∣ R := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
    have hordR : addOrderOf (z₀-z₁) = R := ((Nat.dvd_prime hR).mp hdvdR).resolve_left
      (fun hc => hzz (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hc)))
    have ho : addOrderOf (e.symm ((x,q),z₀) - e.symm ((x,q'),z₁)) = Q*R := by
      rw [← map_sub,AddEquiv.addOrderOf_eq,Prod.addOrderOf,Prod.addOrderOf]
      change Nat.lcm (Nat.lcm (addOrderOf (x-x)) (addOrderOf (q-q'))) (addOrderOf (z₀-z₁)) = Q*R
      rw [sub_self,addOrderOf_zero,Nat.lcm_one_left,hordQ,hordR,
        ((Nat.coprime_primes hQ hR).mpr hQR).lcm_eq_mul]
    have hn : e.symm ((x,q),z₀) ≠ e.symm ((x,q'),z₁) :=
      fun he => hqq (congrArg (fun a : EvenSquareCRT Q R => a.1.2) (e.symm.injective he))
    exact hmiss (by simpa only [ho] using
      isSpectrum_difference_forces_cyclotomic A B h _ hb _ hb' hn)
  have hfirst : F.card ≤ 1 ∨ Z.card ≤ 1 := by
    by_contra! hbig
    obtain ⟨q,hq,q',hq',hqq⟩ := Finset.one_lt_card.mp hbig.1
    obtain ⟨z₀,hz₀,z₁,hz₁,hzz⟩ := Finset.one_lt_card.mp hbig.2
    have hqF := (Finset.mem_filter.mp hq).2
    have hqF' := (Finset.mem_filter.mp hq').2
    exact hforbid a (hqF.1.trans hqF'.1.symm) hqq hzz
      ((hboard _ _ _ rfl hqF.1).mpr (Or.inl ⟨rfl,hqF.2,hz₀⟩))
      ((hboard _ _ _ rfl hqF'.1).mpr (Or.inl ⟨rfl,hqF'.2,hz₁⟩))
  have hsecond : C.card ≤ 1 ∨ (Zᶜ).card ≤ 1 := by
    by_contra! hbig
    obtain ⟨q,hq,q',hq',hqq⟩ := Finset.one_lt_card.mp hbig.1
    obtain ⟨z₀,hz₀,z₁,hz₁,hzz⟩ := Finset.one_lt_card.mp hbig.2
    rw [hCR] at hq hq'
    have hqC : qLow Q q = v ∧ q ∉ Y :=
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,(Finset.mem_filter.mp hq).2⟩
    have hqC' : qLow Q q' = v ∧ q' ∉ Y :=
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).2,(Finset.mem_filter.mp hq').2⟩
    have hpar := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) a
    exact hforbid (a+2) (hqC.1.trans hqC'.1.symm) hqq hzz
      ((hboard _ _ _ hpar hqC.1).mpr (Or.inr ⟨rfl,hqC.2,Finset.mem_compl.mp hz₀⟩))
      ((hboard _ _ _ hpar hqC'.1).mpr (Or.inr ⟨rfl,hqC'.2,Finset.mem_compl.mp hz₁⟩))
  have hQ3 : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
  have hR3 : 2 < R := lt_of_le_of_ne hR.two_le hR2.symm
  rcases hfirst with hF | hZmin
  · have hF₁ : F.card = 1 := by omega
    have hC' : C.card = Q-1 := by omega
    have hZc₁ : (Zᶜ).card = 1 := by
      rcases hsecond with hbad | he <;> omega
    have hZ' : Z.card = R-1 := by omega
    refine ⟨Or.inl ⟨hF₁,hZ',hC',hZc₁⟩,?_⟩
    rw [hF₁,hZ',hC',hZc₁,one_mul,mul_one]
    omega
  · have hZ₁ : Z.card = 1 := by omega
    have hZc' : (Zᶜ).card = R-1 := by omega
    have hC₁ : C.card = 1 := by
      rcases hsecond with he | hbad <;> omega
    have hF' : F.card = Q-1 := by omega
    refine ⟨Or.inr ⟨hF',hZ₁,hC₁,hZc'⟩,?_⟩
    rw [hF',hZ₁,hC₁,hZc',one_mul,mul_one]
    omega

private theorem oddEven_q_square_order {Q : ℕ} (hQ : Nat.Prime Q)
    [NeZero Q] [NeZero (Q*Q)] {y y' : ZMod (Q*Q)} (hne : qLow Q y ≠ qLow Q y') :
    addOrderOf (y-y') = Q^2 := by
  have hyy : y ≠ y' := fun he => hne (congrArg (qLow Q) he)
  rcases primeSquare_order_ne_zero hQ (sub_ne_zero.mpr hyy) with h | h
  · have h0 := primeSquare_cast_eq_zero_of_small_order
      (show addOrderOf (y-y') ∣ Q from h.symm ▸ dvd_refl Q)
    change qLow Q (y-y') = 0 at h0
    rw [map_sub,sub_eq_zero] at h0
    exact (hne h0).elim
  · exact h

private theorem oddEven_parity_difference_order (x x' : ZMod 4)
    (h : evenParity x ≠ evenParity x') : addOrderOf (x-x') = 4 := by
  have hm : (x-x').val = 1 ∨ (x-x').val = 3 :=
    (show ∀ a b : ZMod 4, evenParity a ≠ evenParity b →
       (a-b).val = 1 ∨ (a-b).val = 3 by decide) x x' h
  conv_lhs => rw [← ZMod.natCast_zmod_val (x-x')]
  rw [ZMod.addOrderOf_coe _ (by decide : 4 ≠ 0)]
  rcases hm with hm | hm <;> rw [hm] <;> decide

set_option maxHeartbeats 1000000 in
/-- With the two indicated modes absent on its mate, the points of B
outside a nondegenerate board's low-Q class must have the board parity,
and no full R-line can occur there. These are actual order-Q² and
order-4Q² exclusions in the cyclic group. -/
theorem even_square_points_outside_board_have_parity_and_no_R_line {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hmQ2 : ¬ cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬ cyclotomic (2^2*Q^2) ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R))
    (hY : ∃ y ∈ Y, qLow Q y = v) (hYc : ∃ y ∉ Y, qLow Q y = v)
    (hZ : Z.Nonempty) (hZc : ∃ z, z ∉ Z)
    (hboard : ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      ((evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))) :
    let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
    (∀ x y z, qLow Q y ≠ v → e.symm ((x,y),z) ∈ B → evenParity x = evenParity a) ∧
    (∀ x y, qLow Q y ≠ v → ¬ ∀ z, e.symm ((x,y),z) ∈ B) := by
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  let C (x : ZMod 4) (y : ZMod (Q*Q)) (z : ZMod R) := e.symm ((x,y),z)
  obtain ⟨y₁,hy₁,hv₁⟩ := hY
  obtain ⟨y₂,hy₂,hv₂⟩ := hYc
  have hpar := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) a
  have hforce {x x' : ZMod 4} {y y' : ZMod (Q*Q)} {z : ZMod R}
      (hyy : qLow Q y ≠ qLow Q y') (hb : C x y z ∈ B) (hc : C x' y' z ∈ B) :
      cyclotomic (Nat.lcm (addOrderOf (x-x')) (Q^2)) ℤ ∣ maskPolynomial A := by
    have hne : C x y z ≠ C x' y' z := by
      intro he
      have hh : y = y' := congrArg (fun c : EvenSquareCRT Q R => c.1.2) (e.symm.injective he)
      exact hyy (congrArg (qLow Q) hh)
    have he := isSpectrum_difference_forces_cyclotomic A B h _ hb _ hc hne
    have ho : addOrderOf (C x y z - C x' y' z) =
        Nat.lcm (addOrderOf (x-x')) (Q^2) := by
      dsimp [C]
      rw [← map_sub,AddEquiv.addOrderOf_eq,Prod.addOrderOf,Prod.addOrderOf]
      change Nat.lcm (Nat.lcm (addOrderOf (x-x')) (addOrderOf (y-y'))) (addOrderOf (z-z)) = _
      rw [sub_self,addOrderOf_zero,Nat.lcm_one_right,oddEven_q_square_order hQ hyy]
    rwa [ho] at he
  have h4Q : (2^2 : ℕ).Coprime (Q^2) :=
    Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have hlcm : Nat.lcm 4 (Q^2) = 2^2*Q^2 := h4Q.lcm_eq_mul
  have hparOut (x y z) (hy : qLow Q y ≠ v) (hb : C x y z ∈ B) :
      evenParity x = evenParity a := by
    by_contra hp
    apply hmMix
    by_cases hz : z ∈ Z
    · have hc : C a y₁ z ∈ B := (hboard _ _ _ rfl hv₁).mpr (Or.inl ⟨rfl,hy₁,hz⟩)
      have he := hforce (fun hh => hy (hh.trans hv₁)) hb hc
      rwa [oddEven_parity_difference_order _ _ hp,hlcm] at he
    · have hc : C (a+2) y₂ z ∈ B := (hboard _ _ _ hpar hv₂).mpr (Or.inr ⟨rfl,hy₂,hz⟩)
      have he := hforce (fun hh => hy (hh.trans hv₂)) hb hc
      have hp' : evenParity x ≠ evenParity (a+2) := fun he => hp (he.trans hpar)
      rwa [oddEven_parity_difference_order _ _ hp',hlcm] at he
  refine ⟨hparOut,?_⟩
  intro x y hy hl
  have hx := hparOut x y 0 hy (hl 0)
  have hcase := (show ∀ a x : ZMod 4, evenParity x = evenParity a →
    x = a ∨ x = a+2 by decide) a x hx
  apply hmQ2
  rcases hcase with ha | ha
  · rw [ha] at hl
    obtain ⟨z,hz⟩ := hZ
    have hc : C a y₁ z ∈ B := (hboard _ _ _ rfl hv₁).mpr (Or.inl ⟨rfl,hy₁,hz⟩)
    have he := hforce (fun hh => hy (hh.trans hv₁)) (hl z) hc
    rwa [sub_self,addOrderOf_zero,Nat.lcm_one_left] at he
  · rw [ha] at hl
    obtain ⟨z,hz⟩ := hZc
    have hc : C (a+2) y₂ z ∈ B := (hboard _ _ _ hpar hv₂).mpr (Or.inr ⟨rfl,hy₂,hz⟩)
    have he := hforce (fun hh => hy (hh.trans hv₂)) (hl z) hc
    rwa [sub_self,addOrderOf_zero,Nat.lcm_one_left] at he

set_option maxHeartbeats 1000000 in
private theorem oddEven_exact_board_row_card {Q R : ℕ}
    [NeZero Q] [NeZero (Q*Q)] [NeZero R]
    (e : ZMod (2^2*Q^2*R) ≃+ EvenSquareCRT Q R)
    (B : Finset (ZMod (2^2*Q^2*R)))
    (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R))
    (hu : ∀ b ∈ B, qLow Q (e b).1.2 = v → evenParity (e b).1.1 = evenParity a)
    (hboard : ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      (e.symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))) :
    (B.filter (fun b => qLow Q (e b).1.2 = v)).card =
      (evenSquaredLowQPart v Y).card*Z.card + (evenSquaredLowQPart v Yᶜ).card*(Zᶜ).card := by
  classical
  let D := B.filter (fun b => qLow Q (e b).1.2 = v)
  let F := evenSquaredLowQPart v Y
  let G := evenSquaredLowQPart v Yᶜ
  let C₁ := (({a} : Finset (ZMod 4)) ×ˢ F) ×ˢ Z
  let C₂ := (({a+2} : Finset (ZMod 4)) ×ˢ G) ×ˢ (Zᶜ)
  have hpar := (show ∀ c : ZMod 4, evenParity (c+2) = evenParity c by decide) a
  have hane := (show ∀ c : ZMod 4, c ≠ c+2 by decide) a
  have hf (y : ZMod (Q*Q)) : y ∈ F ↔ qLow Q y = v ∧ y ∈ Y := by
    simp only [F,evenSquaredLowQPart,Finset.mem_filter,Finset.mem_univ,true_and]
  have hg (y : ZMod (Q*Q)) : y ∈ G ↔ qLow Q y = v ∧ y ∉ Y := by
    simp only [G,evenSquaredLowQPart,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_compl_iff]
  have hdis : Disjoint C₁ C₂ := Finset.disjoint_left.mpr (by
    rintro ⟨⟨x,y⟩,z⟩ hc₁ hc₂
    have hx := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_product.mp hc₁).1).1
    have hx' := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_product.mp hc₂).1).1
    exact hane (hx.symm.trans hx'))
  have heq : D.map e.toEmbedding = C₁ ∪ C₂ := by
    ext c
    rcases c with ⟨⟨x,y⟩,z⟩
    constructor
    · intro hmem
      obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hmem
      change e b = ((x,y),z) at he
      obtain ⟨hbB,hq⟩ := Finset.mem_filter.mp hb
      have hx := hu b hbB hq
      rw [he] at hq hx
      have hb' : e.symm ((x,y),z) ∈ B := by rwa [← he,e.symm_apply_apply]
      rcases (hboard x y z hx hq).mp hb' with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hx,(hf y).mpr ⟨hq,hy⟩⟩,hz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hx,(hg y).mpr ⟨hq,hy⟩⟩,
            Finset.mem_compl.mpr hz⟩)
    · intro hc
      refine Finset.mem_map.mpr ⟨e.symm ((x,y),z),?_,e.apply_symm_apply _⟩
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hc with h₁ | h₂
      · obtain ⟨hxy,hz⟩ := Finset.mem_product.mp h₁
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        have hxx := Finset.mem_singleton.mp hx
        have hy' := (hf y).mp hy
        refine ⟨(hboard x y z (congrArg evenParity hxx) hy'.1).mpr
          (Or.inl ⟨hxx,hy'.2,hz⟩),?_⟩
        rw [e.apply_symm_apply]
        exact hy'.1
      · obtain ⟨hxy,hz⟩ := Finset.mem_product.mp h₂
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        have hxx := Finset.mem_singleton.mp hx
        have hy' := (hg y).mp hy
        refine ⟨(hboard x y z ((congrArg evenParity hxx).trans hpar) hy'.1).mpr
          (Or.inr ⟨hxx,hy'.2,Finset.mem_compl.mp hz⟩),?_⟩
        rw [e.apply_symm_apply]
        exact hy'.1
  change D.card = F.card*Z.card + G.card*(Zᶜ).card
  rw [← Finset.card_map e.toEmbedding,heq,Finset.card_union_of_disjoint hdis]
  simp [C₁,C₂,Finset.card_product]

private theorem oddEven_lowQ_crt_cast {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (hd : Q ∣ 2^2*Q^2*R) (b : ZMod (2^2*Q^2*R)) :
    qLow Q ((evenSquareCRTEq hQ hR hQ2 hR2 hQR) b).1.2 =
      ZMod.castHom hd (ZMod Q) b := by
  have hc : (2 ^ 2).Coprime (Q * Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 Nat.prime_two hQ hQ2.symm
  have hn : (2 ^ 2 * (Q * Q)).Coprime R := by
    simpa only [pow_two] using
      (((Nat.coprime_primes Nat.prime_two hR).mpr hR2.symm).pow_left 2).mul_left
        (((Nat.coprime_primes hQ hR).mpr hQR).pow_left 2)
  let g : ZMod (2 ^ 2 * Q ^ 2 * R) ≃+* EvenSquareCRT Q R :=
    (ZMod.ringEquivCongr (show 2 ^ 2 * Q ^ 2 * R = 4 * (Q * Q) * R by ring)).trans
      ((ZMod.chineseRemainder hn).trans ((ZMod.chineseRemainder hc).prodCongr (RingEquiv.refl (ZMod R))))
  change qLow Q (g b).1.2 = ZMod.castHom hd (ZMod Q) b
  rw [← ZMod.natCast_zmod_val b,map_natCast,map_natCast]
  change qLow Q ((b.val : ℕ) : ZMod (Q*Q)) = (b.val : ZMod Q)
  rw [map_natCast]

set_option maxHeartbeats 1800000 in
/-- The odd-divisor board branch is impossible once the mate is known
to miss QR, Q² and 4Q² and the board member has its pure Q zero.
In an outside row the only remaining checkerboard size is Q+R−2,
which cannot equal the forced size R. -/
theorem even_square_odd_divisor_board_branch_contradiction {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : B.card = Q*R)
    (hTopB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hBQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hmQR : ¬ cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hmQ2 : ¬ cyclotomic (Q^2) ℤ ∣ maskPolynomial A)
    (hmMix : ¬ cyclotomic (2^2*Q^2) ℤ ∣ maskPolynomial A)
    (a : ZMod 4) (v : ZMod Q) (Y : Set (ZMod (Q*Q))) (Z : Finset (ZMod R))
    (hY : ∃ y ∈ Y, qLow Q y = v) (hYc : ∃ y ∉ Y, qLow Q y = v)
    (hZ : Z.Nonempty) (hZc : ∃ z, z ∉ Z)
    (hboard : ∀ x y z, evenParity x = evenParity a → qLow Q y = v →
      ((evenSquareCRTEq hQ hR hQ2 hR2 hQR).symm ((x,y),z) ∈ B ↔
        (x = a ∧ y ∈ Y ∧ z ∈ Z) ∨ (x = a+2 ∧ y ∉ Y ∧ z ∉ Z))) : False := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : Fact (1 < Q) := ⟨hQ.one_lt⟩
  let n := 2^2*Q^2*R
  let e := evenSquareCRTEq hQ hR hQ2 hR2 hQR
  have hA2 : ¬ cyclotomic 2 ℤ ∣ maskPolynomial A := by
    intro hz
    have ht := prime_dvd_card_of_pure_cyclotomic_mode (j := 0) Nat.prime_two A (by simpa using hz)
    rw [← h.1,hs,Nat.prime_two.dvd_mul] at ht
    exact ht.elim (fun hh => hQ2 (((Nat.dvd_prime hQ).mp hh).resolve_left (by decide)).symm)
      (fun hh => hR2 (((Nat.dvd_prime hR).mp hh).resolve_left (by decide)).symm)
  obtain ⟨v',hv'⟩ := exists_ne v
  let D := B.filter (fun b => qLow Q (e b).1.2 = v')
  have hdQ : Q ∣ n := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_left _ (2^2)).trans (Nat.dvd_mul_right _ R))
  have hcard : D.card = R := by
    have hcard := card_eq_prime_mul_residueCount hQ B hdQ hBQ v'
    change B.card = Q*(B.filter (fun b => ZMod.castHom hdQ (ZMod Q) b = v')).card at hcard
    simp_rw [← oddEven_lowQ_crt_cast hQ hR hQ2 hR2 hQR hdQ] at hcard
    exact (Nat.eq_of_mul_eq_mul_left hQ.pos (hs.symm.trans hcard)).symm
  obtain ⟨hparOut,hnoR⟩ := even_square_points_outside_board_have_parity_and_no_R_line
    hQ hR hQ2 hR2 hQR A B h hmQ2 hmMix a v Y Z hY hYc hZ hZc hboard
  have hrowParity b (hb : b ∈ B) (hv : qLow Q (e b).1.2 = v') :
      evenParity (e b).1.1 = evenParity a := by
    have he : e.symm (((e b).1.1,(e b).1.2),(e b).2) ∈ B := by
      change e.symm (e b) ∈ B
      rwa [e.symm_apply_apply]
    exact hparOut _ _ _ (hv.trans_ne hv') he
  have htwo (x : ZMod 4) (hx : evenParity x = evenParity a) :
      x = a ∨ x = a+2 :=
    (show ∀ c d : ZMod 4, evenParity d = evenParity c → d = c ∨ d = c+2 by decide) a x hx
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (hcard.symm ▸ hR.pos)
  obtain ⟨hbB,hbQ⟩ := Finset.mem_filter.mp hb
  change qLow Q (e b).1.2 = v' at hbQ
  generalize hbC : e b = xyz
  rcases xyz with ⟨⟨x,y⟩,z⟩
  have hby : qLow Q y = v' := by simpa only [hbC] using hbQ
  have hbx : evenParity x = evenParity a := by
    simpa only [hbC] using hrowParity b hbB hbQ
  have hb' : e.symm ((x,y),z) ∈ B := by rwa [← hbC,e.symm_apply_apply]
  rcases even_square_top_zero_cell_dispatch hQ hR hQ2 hR2 hQR A B h hTopB hA2 a v' with
    hQline | hRline | ⟨Y',Z',hY',hYc',hboard'⟩
  · have hn : n = (2^2*Q*R)*Q := by dsimp [n]; ring
    have hqd : Q ∣ D.card := by
      apply dvd_card_of_torsion_closed_cyclic hn hQ.pos D
      intro d hd t ht
      obtain ⟨hdB,hdQ'⟩ := Finset.mem_filter.mp hd
      change qLow Q (e d).1.2 = v' at hdQ'
      have hdP := hrowParity d hdB hdQ'
      obtain ⟨q,hq,hql⟩ := oddEven_Q_torsion_CRT e hQ hR hQ2 hQR t ht
      generalize hdC : e d = uvw
      rcases uvw with ⟨⟨u,w⟩,r⟩
      have hw' : qLow Q w = v' := by simpa only [hdC] using hdQ'
      have hu' : evenParity u = evenParity a := by simpa only [hdC] using hdP
      have hwq : qLow Q (w+q) = v' := by rw [map_add,hw',hql,add_zero]
      have hdt : e (d+t) = ((u,w+q),r) := by
        rw [map_add,hdC,hq]
        change ((u+0,w+q),r+0) = ((u,w+q),r)
        simp
      have hdB' : e.symm ((u,w),r) ∈ B := by rwa [← hdC,e.symm_apply_apply]
      apply Finset.mem_filter.mpr
      refine ⟨?_,by change qLow Q (e (d+t)).1.2 = v'; rw [hdt]; exact hwq⟩
      rw [show d+t = e.symm ((u,w+q),r) from e.injective (hdt.trans (e.apply_symm_apply _).symm)]
      rcases htwo u hu' with rfl | rfl
      · exact (hQline w (w+q) r hw' hwq).1.mp hdB'
      · exact (hQline w (w+q) r hw' hwq).2.mp hdB'
    rw [hcard] at hqd
    exact hQR (((Nat.dvd_prime hR).mp hqd).resolve_left hQ.ne_one)
  · apply hnoR x y (hby.trans_ne hv')
    intro z'
    rcases htwo x hbx with rfl | rfl
    · exact (hRline y z z' hby).1.mp hb'
    · exact (hRline y z z' hby).2.mp hb'
  · have hZ' : Z'.Nonempty := by
      by_contra hn
      have hzero := Finset.not_nonempty_iff_eq_empty.mp hn
      have hh := (hboard' x y z hbx hby).mp hb'
      rcases hh with ⟨_,_,hbad⟩ | ⟨hx',hy',_⟩
      · simp [hzero] at hbad
      · apply hnoR x y (hby.trans_ne hv')
        intro z'
        exact (hboard' x y z' hbx hby).mpr (Or.inr ⟨hx',hy',by simp [hzero]⟩)
    have hZc' : ∃ z, z ∉ Z' := by
      by_contra! hfull
      have hh := (hboard' x y z hbx hby).mp hb'
      rcases hh with ⟨hx',hy',_⟩ | ⟨_,_,hbad⟩
      · apply hnoR x y (hby.trans_ne hv')
        intro z'
        exact (hboard' x y z' hbx hby).mpr (Or.inl ⟨hx',hy',hfull _⟩)
      · exact hbad (hfull _)
    have hm := (even_square_board_minimal_of_missing_QR hQ hR hQ2 hR2 hQR A B h
      hmQR a v' Y' Z' hY' hYc' hZ' hZc' hboard').2
    have hh : D.card = _ := oddEven_exact_board_row_card e B a v' Y' Z' hrowParity hboard'
    rw [hm,hcard] at hh
    have hQ3 : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
    omega

end FugledeP2Q2R
#print axioms FugledeP2Q2R.even_square_no_board_periodic_split
#print axioms FugledeP2Q2R.even_square_odd_divisor_no_board_is_periodic
#print axioms FugledeP2Q2R.even_square_board_forces_unsigned_double_square_nonzero
#print axioms FugledeP2Q2R.even_square_board_minimal_of_missing_QR
#print axioms FugledeP2Q2R.even_square_points_outside_board_have_parity_and_no_R_line
#print axioms FugledeP2Q2R.even_square_odd_divisor_board_branch_contradiction
