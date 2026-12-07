module

public import SpectralDuality
public import ProjectionLift
public import FugledeAudit.ActualTilingLift

/-! Compatibility bridge for Jiahui Liang's MIT-licensed squarefree-fuglede-lean
at 3c043465f7be7e2ab534cd5230852c18d06ab984. This does not prove or claim
prime-square coordinate descent. -/

public section

namespace FugledeP2Q2R

theorem spectralPair_to_liang {n : ℕ} [NeZero n]
    (A L : Finset (ZMod n)) (hA : A.Nonempty) (h : IsSpectrum n A L) :
    FugledeAudit.IsCyclicSpectralPair A L := by
  refine ⟨hA, h.1.symm, ?_⟩
  intro x hx y hy hxy
  simpa only [character_eq_stdAddChar, FugledeAudit.cyclicFourierEntry]
    using h.2 x hx y hy hxy

theorem spectralPair_of_liang {n : ℕ} [NeZero n]
    (A L : Finset (ZMod n)) (h : FugledeAudit.IsCyclicSpectralPair A L) :
    IsSpectrum n A L := by
  refine ⟨h.2.1.symm, ?_⟩
  intro x hx y hy hxy
  simpa only [character_eq_stdAddChar, FugledeAudit.cyclicFourierEntry]
    using h.2.2 x hx y hy hxy

theorem odd_singleton_spectral_projection {q m : ℕ}
    [NeZero q] [NeZero m] [NeZero (q * m)]
    (hq : Nat.Prime q) (hodd : 3 ≤ q) (hc : q.Coprime m)
    (A L : Finset (ZMod (q * m))) (hA : A.Nonempty)
    (h : IsSpectrum (q * m) A L) (hsize : ¬q ∣ A.card) :
    let f := ZMod.castHom (Nat.dvd_mul_left m q) (ZMod m)
    Set.InjOn f (↑A : Set _) ∧ Set.InjOn f (↑L : Set _) ∧
      IsSpectrum m (A.image f) (L.image f) := by
  have hstep := FugledeAudit.automatic_prime_step_descent q m hq hodd hc A L
    (spectralPair_to_liang A L hA h) hsize
  exact ⟨hstep.1, hstep.2.1, spectralPair_of_liang _ _ hstep.2.2.1⟩

theorem tiles_of_odd_singleton_projection {q m : ℕ}
    [NeZero q] [NeZero m] [NeZero (q * m)]
    (hq : Nat.Prime q) (hodd : 3 ≤ q) (hc : q.Coprime m)
    (A L : Finset (ZMod (q * m))) (hA : A.Nonempty)
    (h : IsSpectrum (q * m) A L) (hsize : ¬q ∣ A.card)
    (lower : ∀ C : Finset (ZMod m), C.Nonempty → Spectral m C → Tiles m C) :
    Tiles (q * m) A := by
  let f := ZMod.castHom (Nat.dvd_mul_left m q) (ZMod m)
  obtain ⟨hproj, _, hspec⟩ := odd_singleton_spectral_projection hq hodd hc A L hA h hsize
  obtain ⟨T, ht⟩ := lower (A.image f) (hA.image f)
    ((spectral_iff_exists_isSpectrum m (A.image f)).2 ⟨L.image f, hspec⟩)
  exact tiles_lift_of_injOn f.toAddMonoidHom A T hproj ht

private def transportSet {m n : ℕ} (e : m = n) (A : Finset (ZMod m)) :
    Finset (ZMod n) := e ▸ A

private theorem transportSet_card {m n : ℕ} (e : m = n) (A : Finset (ZMod m)) :
    (transportSet e A).card = A.card := by subst n; rfl

private theorem transportSet_nonempty {m n : ℕ} (e : m = n) (A : Finset (ZMod m)) :
    (transportSet e A).Nonempty ↔ A.Nonempty := by subst n; rfl

private theorem transportSet_spectrum {m n : ℕ} (e : m = n) (A L : Finset (ZMod m)) :
    IsSpectrum n (transportSet e A) (transportSet e L) ↔ IsSpectrum m A L := by subst n; rfl

private theorem transportSet_tiles {m n : ℕ} (e : m = n) (A : Finset (ZMod m)) :
    Tiles n (transportSet e A) ↔ Tiles m A := by subst n; rfl

/-- The missing odd singleton branch of the small-group claim, relative to
the two-prime spectral-to-tiling theorem. The singleton projection proof
is imported, not postulated or repeated. -/
theorem tiles_of_missing_odd_R {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpr : p ≠ r) (hqr : q ≠ r) (hodd : 3 ≤ r)
    (A L : Finset (ZMod (p ^ 2 * q ^ 2 * r)))
    (hA : A.Nonempty) (hs : IsSpectrum (p ^ 2 * q ^ 2 * r) A L) (hsize : ¬r ∣ A.card)
    (lower : ∀ C : Finset (ZMod (p ^ 2 * q ^ 2)),
      C.Nonempty → Spectral (p ^ 2 * q ^ 2) C → Tiles (p ^ 2 * q ^ 2) C) :
    Tiles (p ^ 2 * q ^ 2 * r) A := by
  let m := p ^ 2 * q ^ 2
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  let : NeZero (r * m) := ⟨mul_ne_zero hr.ne_zero (NeZero.ne m)⟩
  have hc : r.Coprime m := by
    have hp' : r.Coprime p := by
      simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hr hp hpr.symm
    have hq' : r.Coprime q := by
      simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hr hq hqr.symm
    exact (hp'.pow_right 2).mul_right (hq'.pow_right 2)
  have e : p ^ 2 * q ^ 2 * r = r * m := mul_comm m r
  refine (transportSet_tiles e A).mp (tiles_of_odd_singleton_projection hr hodd hc
    (transportSet e A) (transportSet e L) ((transportSet_nonempty e A).mpr hA)
    ((transportSet_spectrum e A L).mpr hs) ?_ lower)
  rwa [transportSet_card]

end FugledeP2Q2R
