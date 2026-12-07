module
public import OddSingletonActualSplit
public import SingletonTwoSplitCellCap
import all SingletonTwoSplitCellCap
public import SingletonTwoSingleSquareTrace

public section
open Polynomial
namespace FugledeP2Q2R

/-- At any singleton prime, the actual periodic parts of a split with
opposite nonzero singleton mode cannot share a joint low square cell. -/
theorem odd_singleton_native_parts_do_not_share_cell {P Q R : ℕ}
    [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hPd : P ∣ P^2*Q^2*R) (hQd : Q ∣ P^2*Q^2*R)
    (A B D E : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hRnonzero : ¬ cyclotomic R ℤ ∣ maskPolynomial A)
    (hD : D ⊆ B) (hE : E ⊆ B) (hDE : Disjoint D E)
    (hDp : ∀ b ∈ D, ∀ u : ZMod (P^2*Q^2*R), P • u = 0 → b+u ∈ D)
    (hEq : ∀ b ∈ E, ∀ v : ZMod (P^2*Q^2*R), Q • v = 0 → b+v ∈ E)
    {x y : ZMod (P^2*Q^2*R)} (hx : x ∈ D) (hy : y ∈ E)
    (hp : ZMod.castHom hPd (ZMod P) y = ZMod.castHom hPd (ZMod P) x)
    (hq : ZMod.castHom hQd (ZMod Q) y = ZMod.castHom hQd (ZMod Q) x) : False := by
  let n := P^2*Q^2*R
  let z : ZMod n := y-x
  have hpc : P ∣ z.val := (castNative_zero_iff hPd z).mp (by
    change ZMod.castHom hPd (ZMod P) (y-x) = 0
    rw [map_sub,hp,sub_self])
  have hqc : Q ∣ z.val := (castNative_zero_iff hQd z).mp (by
    change ZMod.castHom hQd (ZMod Q) (y-x) = 0
    rw [map_sub,hq,sub_self])
  have hpqc := (Nat.coprime_primes hP hQ).mpr hPQ
  obtain ⟨k,hk⟩ := hpqc.mul_dvd_of_dvd_of_dvd hpc hqc
  have hz : (P*Q*R) • z = 0 := by
    rw [nsmul_eq_mul,← ZMod.natCast_zmod_val z,← Nat.cast_mul,hk,
      show P*Q*R*(P*Q*k) = n*k by dsimp [n]; ring, Nat.cast_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨a,w,ha,hw,haw⟩ := splitCoprimeTorsion
    (((Nat.coprime_primes hP hR).mpr hPR).mul_left ((Nat.coprime_primes hQ hR).mpr hQR)) z hz
  obtain ⟨u,v,hu,hv,huv⟩ := splitCoprimeTorsion hpqc a ha
  have hxu := hDp x hx u hu
  have hvneg : Q • (-v) = 0 := by rw [← zero_sub v,nsmul_sub,nsmul_zero,hv,sub_zero]
  have hyv := hEq y hy (-v) hvneg
  have hdiff : (y+(-v))-(x+u) = w := by
    have hh : u+v+w = y-x := by rw [huv,haw]
    rw [← (eq_sub_iff_add_eq.mp hh)]
    abel
  by_cases hzero : w = 0
  · have he := sub_eq_zero.mp (hdiff.trans hzero)
    exact (Finset.disjoint_left.mp hDE) hxu (he ▸ hyv)
  · have hord : addOrderOf w = R := ((Nat.dvd_prime hR).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hw)).resolve_left
        (fun hh => hzero (AddMonoid.addOrderOf_eq_one_iff.mp hh))
    have hne : y+(-v) ≠ x+u := fun he => hzero (hdiff.symm.trans (sub_eq_zero.mpr he))
    have he := isSpectrum_difference_forces_cyclotomic A B h (y+(-v)) (hE hyv) (x+u) (hD hxu) hne
    exact hRnonzero (by rw [hdiff,hord] at he; exact he)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.odd_singleton_native_parts_do_not_share_cell
