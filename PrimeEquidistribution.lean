module

public import TilingSubgroup
public import PrimeBaseCase

/-! Ordinary residue counts of an actual finite subset with a pure prime
zero. In particular each residue occurs if the set is nonempty. -/

@[expose] public section

open scoped BigOperators ZMod
open Polynomial

namespace FugledeP2Q2R

def residueCount {n p : ℕ} (hd : p ∣ n) (A : Finset (ZMod n)) (x : ZMod p) : ℕ :=
  (A.filter (fun a => ZMod.castHom hd (ZMod p) a = x)).card

private theorem dft_residueCounts {p k : ℕ} [NeZero p] [NeZero k] [NeZero (p * k)]
    (A : Finset (ZMod (p * k))) (b : ZMod p) :
    𝓕 (fun x : ZMod p => (residueCount (Nat.dvd_mul_right p k) A x : ℂ)) b =
      ∑ a ∈ A, character (p * k) a (scaledPoint p k (-b)) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right p k) (ZMod p)
  rw [dft_eq_sum_character]
  have hterm (a : ZMod (p * k)) :
      character (p * k) a (scaledPoint p k (-b)) = character p (f a) (-b) := by
    calc
      _ = character (p * k) (scaledPoint p k (-b)) a := by simp only [character_eq_stdAddChar,mul_comm]
      _ = character p (-b) (f a) := character_scaledPoint (-b) a
      _ = _ := by simp only [character_eq_stdAddChar,mul_comm]
  simp only [hterm]
  rw [← Finset.sum_fiberwise A f (fun a => character p (f a) (-b))]
  apply Finset.sum_congr rfl
  intro x _
  change character p x (-b) * ↑(A.filter (fun a => f a = x)).card =
    ∑ a ∈ A.filter (fun a => f a = x), character p (f a) (-b)
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem prime_mode_uniform_residueCount {n p : ℕ} [NeZero n] [NeZero p]
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (hd : p ∣ n)
    (hzero : cyclotomic p ℤ ∣ maskPolynomial A) :
    ∀ x y : ZMod p, residueCount hd A x = residueCount hd A y := by
  obtain ⟨k,hk⟩ := hd
  subst n
  have hk' : k ≠ 0 := fun hz => (NeZero.ne (p * k)) (by simp [hz])
  let : NeZero k := ⟨hk'⟩
  let F : ZMod p → ℂ := fun x => residueCount (Nat.dvd_mul_right p k) A x
  have hnon (b : ZMod p) (hb : b ≠ 0) : 𝓕 F b = 0 := by
    change 𝓕 (fun x : ZMod p => (residueCount (Nat.dvd_mul_right p k) A x : ℂ)) b = 0
    rw [dft_residueCounts]
    have ho : addOrderOf (scaledPoint p k (-b)) = p := by
      rw [scaledPoint_addOrder, addOrderOf_neg]
      apply Nat.dvd_prime hp |>.mp ?_ |>.resolve_left
      · exact fun h1 => hb (AddMonoid.addOrderOf_eq_one_iff.mp h1)
      · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    apply (spectral_sum_zero_iff_cyclotomic_order A _).mpr
    simpa only [ho] using hzero
  have hf (x : ZMod p) : F x = (p : ℂ)⁻¹ * 𝓕 F 0 := by
    rw [fourier_inversion F x]
    congr 1
    classical
    have he := Finset.sum_eq_single (0 : ZMod p)
      (s := Finset.univ) (f := fun b => character p x b * 𝓕 F b)
      (fun b _ hb => by rw [hnon b hb, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim)
    simpa only [character_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one, one_mul] using he
  intro x y
  exact Nat.cast_injective (R := ℂ) ((hf x).trans (hf y).symm)

theorem prime_mode_hits_every_residue {n p : ℕ} [NeZero n] [NeZero p]
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (ha : A.Nonempty) (hd : p ∣ n)
    (hzero : cyclotomic p ℤ ∣ maskPolynomial A) (t : ZMod p) :
    ∃ a ∈ A, ZMod.castHom hd (ZMod p) a = t := by
  obtain ⟨a,ha⟩ := ha
  let f := ZMod.castHom hd (ZMod p)
  have hp' : 0 < residueCount hd A (f a) :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have ht' : 0 < residueCount hd A t :=
    (prime_mode_uniform_residueCount hp A hd hzero (f a) t) ▸ hp'
  obtain ⟨b,hb⟩ := Finset.card_pos.mp ht'
  exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩

theorem card_eq_prime_mul_residueCount {n p : ℕ} [NeZero n] [NeZero p]
    (hp : Nat.Prime p) (A : Finset (ZMod n)) (hd : p ∣ n)
    (hzero : cyclotomic p ℤ ∣ maskPolynomial A) (x : ZMod p) :
    A.card = p * residueCount hd A x := by
  classical
  calc
    A.card = ∑ j : ZMod p, residueCount hd A j :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ _ : ZMod p, residueCount hd A x := by
      apply Finset.sum_congr rfl
      intro j _
      exact prime_mode_uniform_residueCount hp A hd hzero j x
    _ = _ := by simp [ZMod.card, nsmul_eq_mul]

end FugledeP2Q2R
