module

public import CyclotomicMask

/-! A genuine spectral pair with a missing primitive zero has a pairwise
coordinate-agreeing image in the three low coordinates. -/

@[expose] public section

open Polynomial

namespace FugledeP2Q2R

def lowTriple (P Q R : ℕ) (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
    ZMod P × ZMod Q × ZMod R :=
  (ZMod.castHom (dvd_trans (dvd_trans (dvd_pow_self P (by decide))
      (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)) (ZMod P) x,
    ZMod.castHom (dvd_trans (dvd_trans (dvd_pow_self Q (by decide))
      (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)) (ZMod Q) x,
    ZMod.castHom (Nat.dvd_mul_left _ _) (ZMod R) x)

theorem full_order_of_nonzero_lowTriple {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R) (x : ZMod (P ^ 2 * Q ^ 2 * R))
    (h₁ : (lowTriple P Q R x).1 ≠ 0)
    (h₂ : (lowTriple P Q R x).2.1 ≠ 0)
    (h₃ : (lowTriple P Q R x).2.2 ≠ 0) :
    addOrderOf x = P ^ 2 * Q ^ 2 * R := by
  have natCast_val_zero {d : ℕ} (hd : d ∣ P ^ 2 * Q ^ 2 * R) :
      ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  have hP' : P.Coprime x.val :=
    hP.coprime_iff_not_dvd.mpr (fun hd => h₁ ((natCast_val_zero _).mpr hd))
  have hQ' : Q.Coprime x.val :=
    hQ.coprime_iff_not_dvd.mpr (fun hd => h₂ ((natCast_val_zero _).mpr hd))
  have hR' : R.Coprime x.val :=
    hR.coprime_iff_not_dvd.mpr (fun hd => h₃ ((natCast_val_zero _).mpr hd))
  have hcop := ((hP'.pow_left 2).mul_left (hQ'.pow_left 2)).mul_left hR'
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne _), hcop, Nat.div_one]

theorem lowTriple_sub {P Q R : ℕ} (a b : ZMod (P ^ 2 * Q ^ 2 * R)) :
    lowTriple P Q R (a - b) =
      lowTriple P Q R a - lowTriple P Q R b := by
  simp [lowTriple, map_sub]

theorem lowTriple_agree_of_missing_top {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hR : Nat.Prime R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R)))
    (h : IsSpectrum (P ^ 2 * Q ^ 2 * R) A B)
    (hTop : ¬ cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (b : ZMod (P ^ 2 * Q ^ 2 * R)) (hb : b ∈ B)
    (c : ZMod (P ^ 2 * Q ^ 2 * R)) (hc : c ∈ B) :
    (lowTriple P Q R b).1 = (lowTriple P Q R c).1 ∨
    (lowTriple P Q R b).2.1 = (lowTriple P Q R c).2.1 ∨
    (lowTriple P Q R b).2.2 = (lowTriple P Q R c).2.2 := by
  by_contra! hdiff
  have horder := full_order_of_nonzero_lowTriple hP hQ hR (b - c)
    (by simpa only [lowTriple_sub, Prod.fst_sub, sub_eq_zero] using sub_ne_zero.mpr hdiff.1)
    (by simpa only [lowTriple_sub, Prod.snd_sub, Prod.fst_sub, sub_eq_zero] using sub_ne_zero.mpr hdiff.2.1)
    (by simpa only [lowTriple_sub, Prod.snd_sub, sub_eq_zero] using sub_ne_zero.mpr hdiff.2.2)
  have hne : b ≠ c := fun he => hdiff.1 (congrArg (fun x => (lowTriple P Q R x).1) he)
  apply hTop
  simpa only [horder] using isSpectrum_difference_forces_cyclotomic A B h b hb c hc hne

end FugledeP2Q2R
