module

public import BalancedQRClosure
public import BothFullModes

public section

open scoped BigOperators
open Polynomial

namespace FugledeP2Q2R

private theorem prime_square_not_dvd_balanced_left {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) : ¬p^2 ∣ p*q*r := by
  intro hd
  rw [pow_two, show p*q*r = p*(q*r) by ring] at hd
  exact (hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq).mul_right
    ((Nat.coprime_primes hp hr).mpr hpr))) ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd)

/-- Missing the square-square zero at the balanced boundary saturates every
singleton layer of the opposite spectrum, whether or not its R mark was
known in advance. -/
theorem balanced_missing_square_square_saturates_partner_R_layers {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)] [NeZero R]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hm : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    ∀ z : ZMod R, (B.filter (fun b => (lowTriple P Q R b).2.2 = z)).card = P*Q := by
  classical
  let C (z : ZMod R) := (B.filter (fun b => (lowTriple P Q R b).2.2 = z)).card
  have hPval : ¬P^2 ∣ A.card := hs.symm ▸ prime_square_not_dvd_balanced_left hP hQ hR hPQ hPR
  have hQval : ¬Q^2 ∣ A.card := by
    rw [hs, mul_comm P Q]
    exact prime_square_not_dvd_balanced_left hQ hP hR hPQ.symm hQR
  have hb (z : ZMod R) : C z ≤ P*Q :=
    layer_card_le_of_missing_double_square hP hQ hR hPQ hPR hQR A B h hPval hQval hm z
  have hsum : (∑ z, C z) = ∑ _ : ZMod R, P*Q := by
    calc
      _ = B.card := (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
      _ = P*Q*R := h.1.trans hs
      _ = _ := by simp [ZMod.card, mul_comm]
  intro z
  exact (Finset.sum_eq_sum_iff_of_le (fun z _ => hb z)).mp hsum z (Finset.mem_univ z)

/-- At balanced size the missing square-square zero forces the pure R zero
on the opposite member. -/
theorem balanced_missing_square_square_forces_partner_R_zero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hm : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    cyclotomic R ℤ ∣ maskPolynomial B := by
  let : NeZero R := ⟨hR.ne_zero⟩
  exact cyclotomic_mode_of_uniform_residueCount_qr hR.one_lt (Nat.dvd_mul_left R (P^2*Q^2)) B (P*Q)
    (balanced_missing_square_square_saturates_partner_R_layers hP hQ hR hPQ hPR hQR A B h hs hm)

/-- Fixed-R pairs in the spectrum must agree in a low coordinate when the
square-square zero is missing. -/
private theorem balanced_R_layer_low_star {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hm : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A)
    {b c : ZMod (P^2*Q^2*R)} (hb : b ∈ B) (hc : c ∈ B)
    (hr : (lowTriple P Q R b).2.2 = (lowTriple P Q R c).2.2) :
    (lowTriple P Q R b).1 = (lowTriple P Q R c).1 ∨
    (lowTriple P Q R b).2.1 = (lowTriple P Q R c).2.1 := by
  by_contra! hn
  have ho := double_square_order_of_low_coordinates hP hQ hR (b-c)
    (by simpa only [@lowTriple_sub P Q R b c, Prod.fst_sub] using sub_ne_zero.mpr hn.1)
    (by simpa only [@lowTriple_sub P Q R b c, Prod.snd_sub, Prod.fst_sub] using sub_ne_zero.mpr hn.2)
    (by simpa only [@lowTriple_sub P Q R b c, Prod.snd_sub] using sub_eq_zero.mpr hr)
  have hne : b ≠ c := fun he => hn.1 (congrArg (fun a => (lowTriple P Q R a).1) he)
  exact hm (by simpa only [ho] using isSpectrum_difference_forces_cyclotomic A B h b hb c hc hne)

private def balancedQRCrt {P Q R : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ZMod (P^2*Q^2*R) ≃+* (ZMod (P*P) × ZMod (Q*Q)) × ZMod R :=
  let h₁ : ((P*P)*(Q*Q)).Coprime R := by
    simpa only [pow_two,pow_one] using
      (Nat.coprime_pow_primes 2 1 hP hR hPR).mul_left (Nat.coprime_pow_primes 2 1 hQ hR hQR)
  let h₂ : (P*P).Coprime (Q*Q) := by
    simpa only [pow_two] using Nat.coprime_pow_primes 2 2 hP hQ hPQ
  (ZMod.ringEquivCongr (by simp only [pow_two])).trans
    ((ZMod.chineseRemainder h₁).trans ((ZMod.chineseRemainder h₂).prodCongr (RingEquiv.refl (ZMod R))))

/-- At balanced size, if A has the Q mark but misses the square-square mark,
its partner must miss the Q mark. Saturated R layers and the forced QR
marginal would otherwise need Q full P² coordinates above a single P
residue, which has only P lifts. -/
theorem balanced_Q_and_missing_square_square_forbid_partner_Q_zero {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hm : ¬cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A) :
    ¬cyclotomic Q ℤ ∣ maskPolynomial B := by
  classical
  intro hQB
  let n := P^2*Q^2*R
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P*P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero (Q*R) := ⟨mul_ne_zero hQ.ne_zero hR.ne_zero⟩
  have hsB := h.1.trans hs
  have hRB := balanced_missing_square_square_forces_partner_R_zero
    hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne A B h hs hm
  have hQRB := balanced_QR_zero_of_Q hP hQ hR hPQ hQR B A (isSpectrum_swap h) hsB hQB
  let hd : Q*R ∣ n := ⟨P^2*Q, by dsimp [n]; ring⟩
  let c := ZMod.chineseRemainder ((Nat.coprime_primes hQ hR).mpr hQR.ne)
  let g := ZMod.castHom hd (ZMod (Q*R))
  let p (a : ZMod n) := (lowTriple P Q R a).1
  let q (a : ZMod n) := (lowTriple P Q R a).2.1
  let r (a : ZMod n) := (lowTriple P Q R a).2.2
  have hc (a : ZMod n) : c (g a) = (q a,r a) := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
    change _ = (ZMod.castHom _ (ZMod Q) _, ZMod.castHom _ (ZMod R) _)
    rw [map_natCast, map_natCast]
    rfl
  have hvan (d : ℕ) (hdd : d ∣ Q*R) (h1 : d ≠ 1) :
      cyclotomic d ℤ ∣ maskPolynomial B := by
    obtain ⟨u,v,hu,hv,rfl⟩ := dvd_mul.mp hdd
    rcases (Nat.dvd_prime hQ).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hR).mp hv with rfl | rfl <;>
      (try simp only [one_mul,mul_one] at h1 ⊢) <;>
      first | exact (h1 rfl).elim | exact hQB | exact hRB | exact hQRB
  have hhit (x : ZMod Q) : ∃ b ∈ B, q b = x ∧ r b = 0 := by
    let w := c.symm (x,0)
    have hz := card_eq_quotient_mul_residueCount hd B hvan w
    rw [hsB,show P*Q*R = (Q*R)*P by ring] at hz
    have hp0 := (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hQ.pos hR.pos) hz).symm
    change (B.filter (fun b => g b = w)).card = P at hp0
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (hp0.symm ▸ hP.pos)
    have he : c (g b) = (x,0) := by rw [(Finset.mem_filter.mp hb).2]; exact c.apply_symm_apply _
    exact ⟨b,(Finset.mem_filter.mp hb).1,(Prod.ext_iff.mp ((hc b).symm.trans he))⟩
  choose b hb hq hr using hhit
  have hfixed (x : ZMod Q) : p (b x) = p (b 0) := by
    by_cases hx : x = 0
    · rw [hx]
    · exact (balanced_R_layer_low_star hP hQ hR A B h hm (hb x) (hb 0) ((hr x).trans (hr 0).symm)).resolve_right
        (fun he => hx ((hq x).symm.trans (he.trans (hq 0))))
  have hQ2 : ¬cyclotomic (Q^2) ℤ ∣ maskPolynomial A := by
    intro hz
    have hd := card_dvd_of_prime_power_modes hQ A {0,1} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa using hQA
      · simpa using hz)
    have hv : ¬Q^2 ∣ A.card := by
      rw [hs, mul_comm P Q]
      exact prime_square_not_dvd_balanced_left hQ hP hR hPQ.ne.symm hQR.ne
    exact hv (by simpa using hd)
  let e := balancedQRCrt hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne
  have heP (a : ZMod n) : (cyclicDigits P P (e a).1.1).1 = p a := by
    rw [cyclicDigits_fst, ← ZMod.natCast_zmod_val a, map_natCast]
    change ZMod.castHom _ (ZMod P) (a.val : ZMod (P*P)) = ZMod.castHom _ (ZMod P) (a.val : ZMod n)
    rw [map_natCast, map_natCast]
  have heQ (a : ZMod n) : ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q) (e a).1.2 = q a := by
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    change ZMod.castHom _ (ZMod Q) (a.val : ZMod (Q*Q)) = ZMod.castHom _ (ZMod Q) (a.val : ZMod n)
    rw [map_natCast,map_natCast]
  have heR (a : ZMod n) : (e a).2 = r a := by
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    change (a.val : ZMod R) = ZMod.castHom _ (ZMod R) (a.val : ZMod n)
    rw [map_natCast]
  let f := fun x => (cyclicDigits P P (e (b x)).1.1).2
  have hi : Function.Injective f := by
    intro x y hxy
    by_contra hn
    have hPfull : (e (b x)).1.1 = (e (b y)).1.1 :=
      (cyclicDigits P P).injective (Prod.ext (by rw [heP,heP,hfixed x,hfixed y]) hxy)
    have hcq : ZMod.castHom (Nat.dvd_mul_right Q Q) (ZMod Q)
        ((e (b x)).1.2 - (e (b y)).1.2) ≠ 0 := by
      rw [map_sub,heQ,heQ,hq,hq,sub_ne_zero]
      exact hn
    have hqord : addOrderOf ((e (b x)).1.2 - (e (b y)).1.2) = Q^2 :=
      (primeSquare_order_ne_zero hQ (fun hz => hcq (by rw [hz,map_zero]))).resolve_left
        (fun hz => hcq (primeSquare_cast_eq_zero_of_small_order (by rw [hz])))
    have hord : addOrderOf (b x - b y) = Q^2 := by
      rw [← AddEquiv.addOrderOf_eq e.toAddEquiv (b x - b y)]
      change addOrderOf (e (b x - b y)) = _
      rw [map_sub,Prod.addOrderOf,Prod.addOrderOf]
      change Nat.lcm (Nat.lcm (addOrderOf ((e (b x)).1.1 - (e (b y)).1.1))
        (addOrderOf ((e (b x)).1.2 - (e (b y)).1.2)))
        (addOrderOf ((e (b x)).2 - (e (b y)).2)) = _
      rw [hPfull,heR,heR,hr,hr,sub_self,sub_self,addOrderOf_zero,addOrderOf_zero,hqord,
        Nat.lcm_one_left,Nat.lcm_one_right]
    have hne : b x ≠ b y := fun he => hn ((hq x).symm.trans ((congrArg q he).trans (hq y)))
    exact hQ2 (by simpa only [hord] using
      isSpectrum_difference_forces_cyclotomic A B h (b x) (hb x) (b y) (hb y) hne)
  have hn := Fintype.card_le_of_injective f hi
  exact hPQ.not_ge (by simpa [ZMod.card] using hn)

/-- For the ordered balanced signature with three pure lows and the
primitive zero on A, the pure singleton mode is therefore present on B
and the larger squared prime's pure low mode is absent on B. -/
theorem balanced_pure_lows_and_top_force_partner_R_and_missing_Q {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hPA : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQA : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hRA : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTopA : cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A) :
    (cyclotomic R ℤ ∣ maskPolynomial B) ∧ ¬cyclotomic Q ℤ ∣ maskPolynomial B := by
  have hm := balanced_pure_low_and_top_forbid_own_square_square
    hP hQ hR hPQ hQR A B h hs hPA hQA hRA hTopA
  exact ⟨balanced_missing_square_square_forces_partner_R_zero
      hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne A B h hs hm,
    balanced_Q_and_missing_square_square_forbid_partner_Q_zero
      hP hQ hR hPQ hQR A B h hs hQA hm⟩

end FugledeP2Q2R

#print axioms FugledeP2Q2R.balanced_missing_square_square_saturates_partner_R_layers
#print axioms FugledeP2Q2R.balanced_missing_square_square_forces_partner_R_zero
#print axioms FugledeP2Q2R.balanced_Q_and_missing_square_square_forbid_partner_Q_zero
#print axioms FugledeP2Q2R.balanced_pure_lows_and_top_force_partner_R_and_missing_Q
