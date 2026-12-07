module

public import PeriodicSlices

public section

namespace FugledeP2Q2R

/-- A set closed under the prime-direction torsion is a full preimage
for the corresponding quotient. -/
theorem eq_fiberPreimage_of_torsion_closure {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m*k)))
    (hperiod : ∀ x ∈ A, ∀ s : ZMod (m*k), k • s = 0 → x+s ∈ A) :
    A = fiberPreimage (k := k)
      (A.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m))) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  rw [fiberPreimage_eq_filter]
  ext x
  change x ∈ A ↔ x ∈ Finset.univ.filter (fun b => f b ∈ A.image f)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,hfy⟩
    have hz : f (x-y) = 0 := by
      rw [map_sub,hfy,sub_self]
    have hd : m ∣ (x-y).val := by
      rw [← ZMod.natCast_zmod_val (x-y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
      exact hz
    obtain ⟨j,hj⟩ := hd
    have hs : k • (x-y) = 0 := by
      rw [← ZMod.natCast_zmod_val (x-y), hj, nsmul_eq_mul, ← Nat.cast_mul,
        show k * (m*j) = (m*k)*j by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    simpa [add_sub_cancel_left] using hperiod y hy (x-y) hs

/-- Feed a torsion-periodic set, not an already decomposed preimage,
into the proven periodic descent. The common-complement hypothesis is
kept separate from lower-order Fuglede. -/
theorem tiles_both_of_torsion_closure {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (A B : Finset (ZMod (m*k))) (hA : A.Nonempty) (h : IsSpectrum _ A B)
    (hperiod : ∀ x ∈ A, ∀ s : ZMod (m*k), k • s = 0 → x+s ∈ A)
    (hlower : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C → Tiles m C)
    (hcommon : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C →
      ∃ T : Finset (ZMod m), ∀ S : Finset (ZMod m), IsSpectrum m S C →
        ∀ x : ZMod m, ∃! p : ZMod m × ZMod m, p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = x) :
    Tiles (m*k) A ∧ Tiles (m*k) B := by
  classical
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m))
  have hC : C.Nonempty := hA.image _
  have he : A = fiberPreimage (k := k) C := eq_fiberPreimage_of_torsion_closure A hperiod
  rw [he] at h ⊢
  let j : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  have hs : Spectral m C :=
    ⟨actualSlice B j, isSpectrum_swap (isSpectrum_actual_periodic_slice C B hC h j)⟩
  exact tiles_periodic_spectral_pair C B hC h (hlower C hC hs) (hcommon C hC hs)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.eq_fiberPreimage_of_torsion_closure

#print axioms FugledeP2Q2R.tiles_both_of_torsion_closure
