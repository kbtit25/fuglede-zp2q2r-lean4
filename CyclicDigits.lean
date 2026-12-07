module

public import CosetSpectralDescent

/-! Factoring a cyclic group into residue and quotient digits as a set.
This is not a claim that the digit equivalence preserves group addition. -/

@[expose] public section

namespace FugledeP2Q2R

/-- Reduction mod m and the quotient by m of the standard representative. -/
def cyclicDigits (m k : ℕ) [NeZero m] [NeZero k] [NeZero (m * k)] :
    ZMod (m * k) ≃ ZMod m × Fin k where
  toFun x := ((x.val : ZMod m),
    ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by
      simpa only [mul_comm k m] using x.val_lt)⟩)
  invFun p := (p.1.val + m * p.2.val : ℕ)
  left_inv x := by
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have hlt : p.1.val + m * p.2.val < m * k := by
      calc
        p.1.val + m * p.2.val < m + m * p.2.val :=
          Nat.add_lt_add_right p.1.val_lt _
        _ = m * (p.2.val + 1) := by ring
        _ ≤ m * k := Nat.mul_le_mul_left _ p.2.isLt
    ext
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, add_comm, Nat.mul_add_div (NeZero.pos m),
        Nat.div_eq_of_lt p.1.val_lt, add_zero]

theorem cyclicDigits_fst (m k : ℕ) [NeZero m] [NeZero k] [NeZero (m * k)]
    (x : ZMod (m * k)) :
    (cyclicDigits m k x).1 = ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) x := by
  change (x.val : ZMod m) = _
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]

end FugledeP2Q2R
