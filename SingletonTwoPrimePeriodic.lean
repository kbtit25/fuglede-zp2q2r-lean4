module
public import OddPrimeSizeComplement
public import PeriodicModeBridge
public import SingletonTwoActualBranch
public import LowPlaneClosure

public section
open Polynomial
namespace FugledeP2Q2R

private theorem tiles_both_period_in_odd_prime_size {p q k N : ℕ} [NeZero N]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpodd : ¬2 ∣ p) (hq3 : 3 ≤ q)
    (hqp : q ≠ p) (hk : 0 < k) (hn : N = (q*(p^2*2))*k)
    (A B : Finset (ZMod N)) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hcard : A.card = p*k)
    (hperiod : ∀ a ∈ A, ∀ t : ZMod N, k • t = 0 → a+t ∈ A) :
    Tiles _ A ∧ Tiles _ B := by
  subst N
  let m := q*(p^2*2)
  let : NeZero m := ⟨mul_ne_zero hq.ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by decide))⟩
  let : NeZero k := ⟨hk.ne'⟩
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m))
  have hC := hA.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m))
  have hAeq : A = fiberPreimage (k := k) C := eq_fiberPreimage_of_torsion_closure A hperiod
  rw [hAeq] at hcard h ⊢
  rw [card_fiberPreimage] at hcard
  have hc : C.card = p := Nat.eq_of_mul_eq_mul_right hk hcard
  let j : Fin k := ⟨0,hk⟩
  have hj := isSpectrum_actual_periodic_slice C B hC h j
  have hd : (actualSlice B j).card = p := hj.1.symm.trans hc
  have hh := common_complement_prime_size_with_odd_singleton hp hq hpodd hq3 hqp C hc
  obtain ⟨T,hT⟩ := common_complement_prime_size_with_odd_singleton hp hq hpodd hq3 hqp
    (actualSlice B j) hd
  exact tiles_periodic_spectral_pair C B hC h ⟨T,hT C (isSpectrum_swap hj)⟩ hh

/-- In both periodic orientations, the balanced odd R=2 branch needs
no externally supplied common-complement theorem. The three lower
spectral-to-tiling inputs are used only for coordinate-plane branches. -/
theorem tiles_both_singleton_two_balanced_without_common_package {P Q : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P ≠ Q)
    (hP2 : 2 < P) (hQ2 : 2 < Q)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q) (ho : Odd A.card)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hRlower : ∀ C : Finset (ZMod (P^2*Q^2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos hP.pos hQ.pos)
  have hB : B.Nonempty := Finset.card_pos.mp (h.1.symm ▸ Finset.card_pos.mpr hA)
  have pOdd : ¬2 ∣ P := fun hd =>
    hP2.ne ((Nat.dvd_prime hP).mp hd |>.resolve_left (by decide))
  have qOdd : ¬2 ∣ Q := fun hd =>
    hQ2.ne ((Nat.dvd_prime hQ).mp hd |>.resolve_left (by decide))
  have go (C D : Finset (ZMod (P^2*Q^2*2))) (hC : C.Nonempty) (hCD : IsSpectrum _ C D)
      (hc : D.card = P*Q) (ho' : Odd D.card)
      (ht : cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial C) : Tiles _ C ∧ Tiles _ D := by
    rcases odd_balanced_singleton_two_top_zero_is_periodic hP hQ hPQ hP2 hQ2 D C
      (isSpectrum_swap hCD) hc ho' ht with hp | hq
    · exact tiles_both_period_in_odd_prime_size hQ hP qOdd hP2 hPQ hP.pos
        (show P^2*Q^2*2 = (P*(Q^2*2))*P by ring) C D hC hCD
        (by rw [← hCD.1,hc,mul_comm]) hp
    · exact tiles_both_period_in_odd_prime_size hP hQ pOdd hQ2 hPQ.symm hQ.pos
        (show P^2*Q^2*2 = (Q*(P^2*2))*Q by ring) C D hC hCD (hCD.1.symm.trans hc) hq
  rcases full_mode_or_low_plane hP hQ Nat.prime_two hPQ hP2.ne' hQ2.ne' A B h hA with
    ht | ht | hplane | hplane
  · exact go A B hA h (h.1.symm ▸ hs) (h.1.symm ▸ ho) ht
  · exact (go B A hB (isSpectrum_swap h) hs ho ht).symm
  · exact (tiles_both_of_one_low_plane hP hQ Nat.prime_two B A hB (isSpectrum_swap h)
      hplane hPlower hQlower hRlower).symm
  · exact tiles_both_of_one_low_plane hP hQ Nat.prime_two A B hA h hplane hPlower hQlower hRlower
end FugledeP2Q2R

#print axioms FugledeP2Q2R.tiles_both_singleton_two_balanced_without_common_package
