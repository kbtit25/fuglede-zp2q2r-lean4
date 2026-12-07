module

public import UniqueFiberForcesLowMode

/-! A low `(P,Q)` cell with a single occupied `R` coordinate is
exactly one prime line if the dual set lacks the opposite prime mode. -/

public section

open Polynomial Fuglede.Zp2q2r

namespace FugledeP2Q2R

private theorem torsion_iff_cofactor_multiple {n d : ℕ} [NeZero n]
    (hn : d ∣ n) (hd : 0 < d) (x : ZMod n) :
    d • x = 0 ↔ x ∈ AddSubgroup.zmultiples ((n / d : ℕ) : ZMod n) := by
  constructor
  · intro hx
    have hx' : n ∣ d * x.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    have he : n = d * (n / d) := (Nat.mul_div_cancel' hn).symm
    have hh : n / d ∣ x.val :=
      (Nat.mul_dvd_mul_iff_left hd).mp ((congrArg (fun m : ℕ => m ∣ d * x.val) he).mp hx')
    obtain ⟨k,hk⟩ := hh
    apply AddSubgroup.mem_zmultiples_iff.mpr
    use (k : ℤ)
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm k, ← hk,
      ZMod.natCast_zmod_val]
  · intro hx
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hg : d • ((n / d : ℕ) : ZMod n) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [addOrderOf_cast_cofactor hn])
    rw [← natCast_zsmul, smul_comm, natCast_zsmul, hg, zsmul_zero]

private theorem lowTriple_zsmul_local {P Q R : ℕ} (k : ℤ)
    (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
    lowTriple P Q R (k • x) = k • lowTriple P Q R x := by
  exact Prod.ext (map_zsmul _ _ _) (Prod.ext (map_zsmul _ _ _) (map_zsmul _ _ _))

private theorem lowTriple_zero_torsion {P Q R d : ℕ} [NeZero (P ^ 2 * Q ^ 2 * R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hd : d = P ∨ d = Q)
    (x : ZMod (P ^ 2 * Q ^ 2 * R)) (hx : d • x = 0) :
    lowTriple P Q R x = 0 := by
  let n := P ^ 2 * Q ^ 2 * R
  have hdvd : d ∣ n := by
    rcases hd with he | he <;> subst d
    · exact dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _)
    · exact dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _)
  have hpos : 0 < d := hd.elim (fun h => h ▸ hP.pos) (fun h => h ▸ hQ.pos)
  have hg : lowTriple P Q R ((n / d : ℕ) : ZMod n) = 0 := by
    rcases hd with he | he <;> subst d
    · have hn : n = (P * Q ^ 2 * R) * P := by dsimp [n]; ring
      have he : n / P = P * Q ^ 2 * R :=
        (congrArg (fun v => v / P) hn).trans (Nat.mul_div_cancel _ hP.pos)
      rw [he]
      simp only [lowTriple, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast,
        Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ZMod.natCast_self, zero_mul, mul_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0), and_self]
    · have hn : n = (P ^ 2 * Q * R) * Q := by dsimp [n]; ring
      have he : n / Q = P ^ 2 * Q * R :=
        (congrArg (fun v => v / Q) hn).trans (Nat.mul_div_cancel _ hQ.pos)
      rw [he]
      simp only [lowTriple, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast,
        Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ZMod.natCast_self, zero_mul, mul_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0), and_self]
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((torsion_iff_cofactor_multiple hdvd hpos x).mp hx)
  rw [← hk, lowTriple_zsmul_local, hg, zsmul_zero]

private theorem nsmul_mul_eq_zero_of_lowTriple_zero {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (x : ZMod (P ^ 2 * Q ^ 2 * R)) (hx : lowTriple P Q R x = 0) :
    (P * Q) • x = 0 := by
  have val_zero {d : ℕ} (hd : d ∣ P ^ 2 * Q ^ 2 * R) :
      ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  have dp : P ∣ x.val := (val_zero _).mp (congrArg Prod.fst hx)
  have dq : Q ∣ x.val := (val_zero _).mp (congrArg (fun a => a.2.1) hx)
  have dr : R ∣ x.val := (val_zero _).mp (congrArg (fun a => a.2.2) hx)
  have cpq : P.Coprime Q := (Nat.coprime_primes hP hQ).mpr hPQ
  have cpr : P.Coprime R := (Nat.coprime_primes hP hR).mpr hPR
  have cqr : Q.Coprime R := (Nat.coprime_primes hQ hR).mpr hQR
  obtain ⟨k,hk⟩ := (cpr.mul_left cqr).mul_dvd_of_dvd_of_dvd
    (cpq.mul_dvd_of_dvd_of_dvd dp dq) dr
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, hk,
    show P * Q * (P * Q * R * k) = (P ^ 2 * Q ^ 2 * R) * k by ring,
    Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem coprime_torsion_split {D : Type*} [AddCommGroup D]
    {p q : ℕ} (hc : p.Coprime q) (x : D) (hx : (p * q) • x = 0) :
    ∃ u v : D, p • u = 0 ∧ q • v = 0 ∧ u + v = x := by
  have hh := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one, Nat.cast_one] at hh
  let u := p.gcdB q • (q • x)
  let v := p.gcdA q • (p • x)
  have hu : p • u = 0 := by
    change p • (p.gcdB q • (q • x)) = 0
    rw [← natCast_zsmul, ← zsmul_comm (q • x) (p : ℤ) (p.gcdB q), natCast_zsmul, ← mul_nsmul,
      mul_comm q p, hx, zsmul_zero]
  have hv : q • v = 0 := by
    change q • (p.gcdA q • (p • x)) = 0
    rw [← natCast_zsmul, ← zsmul_comm (p • x) (q : ℤ) (p.gcdA q), natCast_zsmul, ← mul_nsmul,
      hx, zsmul_zero]
  refine ⟨u,v,hu,hv,?_⟩
  change p.gcdB q • (q • x) + p.gcdA q • (p • x) = x
  rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul,
    mul_comm (p.gcdB q), mul_comm (p.gcdA q), add_comm, ← hh, one_zsmul]

/-- Every occupied low pair with a unique singleton coordinate is precisely
a coset of the allowed prime torsion subgroup. The disjunction on `s,t`
makes the statement usable for either orientation without transporting
the spectral pair through a permutation of the ambient modulus. -/
theorem unique_singleton_fiber_eq_prime_line {P Q R s t : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hst : (s = P ∧ t = Q) ∨ (s = Q ∧ t = P))
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hz : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (hforbid : ¬cyclotomic t ℤ ∣ maskPolynomial B)
    (a : ZMod (P ^ 2 * Q ^ 2 * R)) (ha : a ∈ A)
    (hUnique : ∀ b ∈ A, (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2) :
    ∀ b : ZMod (P ^ 2 * Q ^ 2 * R),
      (b ∈ A ∧ (lowTriple P Q R b).1 = (lowTriple P Q R a).1 ∧
        (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1) ↔ s • (b - a) = 0 := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  let w : ZMod n := (P ^ 2 * Q ^ 2 : ℕ)
  let : NeZero R := ⟨hR.ne_zero⟩
  have hw : addOrderOf w = R := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left R (P ^ 2 * Q ^ 2))
    rw [Nat.mul_div_cancel _ hR.pos] at he
    exact he
  have hwP : (lowTriple P Q R w).1 = 0 := by
    simp only [lowTriple, w, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_mul, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hwQ : (lowTriple P Q R w).2.1 = 0 := by
    simp only [lowTriple, w, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_mul, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hwR : (lowTriple P Q R w).2.2 ≠ 0 := by
    have hdiv : ¬ R ∣ P ^ 2 * Q ^ 2 := by
      intro hr
      rcases hR.dvd_mul.mp hr with hRP | hRQ
      · exact hPR (((Nat.dvd_prime hP).mp (hR.dvd_of_dvd_pow hRP)).resolve_left hR.ne_one).symm
      · exact hQR (((Nat.dvd_prime hQ).mp (hR.dvd_of_dvd_pow hRQ)).resolve_left hR.ne_one).symm
    intro hzero
    exact hdiv ((ZMod.natCast_eq_zero_iff _ R).mp (by
      simpa only [lowTriple, w, map_natCast] using hzero))
  have htPrime : Nat.Prime t := hst.elim (fun h => h.2 ▸ hQ) (fun h => h.2 ▸ hP)
  have hs' : s = P ∨ s = Q := hst.imp And.left And.left
  have ht' : t = P ∨ t = Q := hst.elim (fun h => .inr h.2) (fun h => .inl h.2)
  have hopen : ∀ x : ZMod n, s • x = 0 → lowTriple P Q R x = 0 :=
    lowTriple_zero_torsion hP hQ hs'
  have hforbidShift {x v : ZMod n} (hx : x ∈ A) (hv : t • v = 0) (hne : v ≠ 0) :
      x + v ∉ A := by
    intro hxv
    have ho : addOrderOf v = t :=
      ((Nat.dvd_prime htPrime).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv)).resolve_left
        (fun ho => hne (AddMonoid.addOrderOf_eq_one_iff.mp ho))
    have hne' : x + v ≠ x := fun he =>
      hne (add_left_cancel (show x + v = x + 0 by simpa only [add_zero] using he))
    exact hforbid (by simpa only [add_sub_cancel_left, ho] using
      isSpectrum_difference_forces_cyclotomic B A h (x + v) hxv x hx hne')
  have htDvd : t ∣ n := by
    rcases ht' with he | he <;> subst t
    · exact dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _)
    · exact dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _)
  let t₀ : ZMod n := (n / t : ℕ)
  have ht₀ : addOrderOf t₀ = t := addOrderOf_cast_cofactor htDvd
  have ht₀kill : t • t₀ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht₀])
  have ht₀ne : t₀ ≠ 0 := by
    intro hzero
    rw [hzero, addOrderOf_zero] at ht₀
    exact htPrime.ne_one ht₀.symm
  have hline {u : ZMod n} (hu : s • u = 0) : a + u ∈ A := by
    have h0u := hopen u hu
    have h0t := lowTriple_zero_torsion hP hQ ht' t₀ ht₀kill
    have hrect : indicator A (a + u + t₀) + indicator A a =
        indicator A (a + u) + indicator A (a + t₀) := by
      rcases hst with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · exact indicator_rectangle_of_unique_singleton hP hQ hR A hz a w u t₀
          hw hwP hwQ hwR hUnique (by simpa only [hs] using hu) (by simpa only [ht] using ht₀kill) h0u h0t
      · have hh := indicator_rectangle_of_unique_singleton hP hQ hR A hz a w t₀ u
          hw hwP hwQ hwR hUnique (by simpa only [ht] using ht₀kill) (by simpa only [hs] using hu) h0t h0u
        simpa only [add_right_comm a t₀ u, add_comm (indicator A (a + t₀))] using hh
    exact member_shift_of_binary_rectangle_forbidden_opposite A a u t₀ ha
      (hforbidShift ha ht₀kill ht₀ne) hrect
  intro b
  constructor
  · rintro ⟨hb,hbP,hbQ⟩
    have hbR := hUnique b hb hbP hbQ
    have he : lowTriple P Q R (b - a) = 0 := by
      rw [lowTriple_sub, sub_eq_zero]
      exact Prod.ext hbP (Prod.ext hbQ hbR)
    have hs_t : s * t = P * Q := by
      rcases hst with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · rw [hs,ht]
      · rw [hs,ht,mul_comm]
    have hc : s.Coprime t := by
      rcases hst with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · rw [hs,ht]; exact (Nat.coprime_primes hP hQ).mpr hPQ
      · rw [hs,ht]; exact ((Nat.coprime_primes hP hQ).mpr hPQ).symm
    obtain ⟨u,v,hu,hv,hev⟩ := coprime_torsion_split hc (b - a)
      (by rw [hs_t]; exact nsmul_mul_eq_zero_of_lowTriple_zero hP hQ hR hPQ hPR hQR _ he)
    have hbu : a + u + v = b := by
      rw [add_assoc, hev]
      abel
    have hv0 : v = 0 := by
      by_contra hne
      exact hforbidShift (hline hu) hv hne (hbu ▸ hb)
    rw [hv0, add_zero] at hev
    simpa only [hev] using hu
  · intro htor
    have hmem := hline htor
    have he : a + (b - a) = b := by abel
    rw [he] at hmem
    have he' : lowTriple P Q R b = lowTriple P Q R a := by
      rw [← he, lowTriple_add, hopen _ htor, add_zero]
    exact ⟨hmem, congrArg Prod.fst he', congrArg (fun x => x.2.1) he'⟩

/-- The exact off-center mass needed for the both-top-missing cross
count. No assumption about either member having a tile complement. -/
theorem unique_singleton_fiber_card_eq_prime {P Q R s t : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hst : (s = P ∧ t = Q) ∨ (s = Q ∧ t = P))
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ B A)
    (hz : cyclotomic (P ^ 2 * Q ^ 2) ℤ ∣ maskPolynomial A)
    (hforbid : ¬cyclotomic t ℤ ∣ maskPolynomial B)
    (a : ZMod (P ^ 2 * Q ^ 2 * R)) (ha : a ∈ A)
    (hUnique : ∀ b ∈ A, (lowTriple P Q R b).1 = (lowTriple P Q R a).1 →
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1 →
      (lowTriple P Q R b).2.2 = (lowTriple P Q R a).2.2) :
    (A.filter (fun b => (lowTriple P Q R b).1 = (lowTriple P Q R a).1 ∧
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1)).card = s := by
  classical
  let n := P ^ 2 * Q ^ 2 * R
  let S := A.filter (fun b => (lowTriple P Q R b).1 = (lowTriple P Q R a).1 ∧
      (lowTriple P Q R b).2.1 = (lowTriple P Q R a).2.1)
  have hs : 0 < s := hst.elim (fun h => h.1 ▸ hP.pos) (fun h => h.1 ▸ hQ.pos)
  have hdvd : s ∣ n := by
    rcases hst with ⟨he,_⟩ | ⟨he,_⟩ <;> subst s
    · exact dvd_trans (dvd_trans (dvd_pow_self P (by decide)) (Nat.dvd_mul_right _ _))
        (Nat.dvd_mul_right _ _)
    · exact dvd_trans (dvd_trans (dvd_pow_self Q (by decide)) (Nat.dvd_mul_left _ _))
        (Nat.dvd_mul_right _ _)
  let H := AddSubgroup.zmultiples ((n / s : ℕ) : ZMod n)
  have hm (b : ZMod n) : b ∈ S ↔ (b - a) ∈ H := by
    unfold S H
    rw [Finset.mem_filter, unique_singleton_fiber_eq_prime_line hP hQ hR hPQ hPR hQR
      hst A B h hz hforbid a ha hUnique b, torsion_iff_cofactor_multiple hdvd hs]
  let e : (↥S) ≃ (↥H) :=
    { toFun := fun b => ⟨b.val - a, (hm b.val).mp b.property⟩
      invFun := fun x => ⟨x.val + a, (hm (x.val + a)).mpr (by rw [add_sub_cancel_right]; exact x.property)⟩
      left_inv := fun b => Subtype.ext (sub_add_cancel b.val a)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val a) }
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = Fintype.card H := Fintype.card_congr e
    _ = s := Fintype.card_zmultiples.trans (addOrderOf_cast_cofactor hdvd)

end FugledeP2Q2R
