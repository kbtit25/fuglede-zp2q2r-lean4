module

public import OddPrimeSizeModTwo
public import PrimeProjection

public section
open Polynomial
namespace FugledeP2Q2R

private theorem primeSquareDouble_dvd_cases {p d : ℕ} (hp : Nat.Prime p)
    (hd : d ∣ p^2*2) :
    d = 1 ∨ d = 2 ∨ d = p ∨ d = p*2 ∨ d = p^2 ∨ d = p^2*2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases (Nat.dvd_prime Nat.prime_two).mp hb with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;> simp

private theorem nsmul_primeDouble_eq_zero_iff_mod {p : ℕ} [NeZero (p^2*2)]
    (hp : Nat.Prime p) (x : ZMod (p^2*2)) :
    (p*2) • x = 0 ↔ x.val % p = 0 := by
  have hmod : p ∣ x.val ↔ x.val % p = 0 := Nat.dvd_iff_mod_eq_zero
  rw [← hmod]
  conv_lhs =>
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact (congrArg (fun d : ℕ => d ∣ p*2*x.val) (show p^2*2 = (p*2)*p by ring)).to_iff.trans
    (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp.pos (by decide)))

private theorem low_res_eq_iff_small_order {p : ℕ} [NeZero (p^2*2)]
    (hp : Nat.Prime p) (x y : ZMod (p^2*2)) :
    x.val % p = y.val % p ↔ addOrderOf (x-y) ∣ p*2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^2*2 from ⟨p*2,by ring⟩) (ZMod p)
  have hv (z : ZMod (p^2*2)) : (f z).val = z.val % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    simp only [f,map_natCast,ZMod.val_natCast]
  rw [← hv x,← hv y,(ZMod.val_injective p).eq_iff]
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_primeDouble_eq_zero_iff_mod hp,← hv (x-y),
    ZMod.val_eq_zero,map_sub,sub_eq_zero]

/-- In a prime-sized pair over 2p² the order type of every nonzero
difference is one of the two p-power levels, with optional factor 2. -/
theorem prime_size_difference_two_levels {p : ℕ} [NeZero (p^2*2)]
    (hp : Nat.Prime p) (hodd : ¬2 ∣ p)
    (A B : Finset (ZMod (p^2*2))) (h : IsSpectrum _ A B) (ha : A.card = p)
    {x y : ZMod (p^2*2)} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    (addOrderOf (x-y) = p ∨ addOrderOf (x-y) = p*2) ∨
    (addOrderOf (x-y) = p^2 ∨ addOrderOf (x-y) = p^2*2) := by
  have hd : addOrderOf (x-y) ∣ p^2*2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rcases primeSquareDouble_dvd_cases hp hd with hn | hn | hn | hn | hn | hn
  · exact (hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hn))).elim
  · have hv := isSpectrum_difference_forces_cyclotomic A B h x hx y hy hne
    rw [hn] at hv
    exact (hodd (ha ▸ prime_dvd_card_of_pure_cyclotomic_mode (j := 0)
      Nat.prime_two A (by simpa using hv))).elim
  · exact Or.inl (Or.inl hn)
  · exact Or.inl (Or.inr hn)
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr hn)

private theorem high_mode_forces_low_const {p : ℕ} [NeZero (p^2*2)]
    (hp : Nat.Prime p) (hodd : ¬2 ∣ p) (A : Finset (ZMod (p^2*2))) (ha : A.card = p)
    (hmode : cyclotomic (p^2) ℤ ∣ maskPolynomial A ∨ cyclotomic (p^2*2) ℤ ∣ maskPolynomial A) :
    ∀ x ∈ A, ∀ y ∈ A, x.val % p = y.val % p := by
  obtain ⟨b,hb,he⟩ := high_residue_coset_of_odd_prime_size_mode hp hodd A ha hmode
  have hcon (x) (hx : x ∈ A) : x.val % p = b := by
    have hm := Finset.mem_image_of_mem (f := fun a : ZMod (p^2*2) => a.val % p^2) hx
    rw [he] at hm
    obtain ⟨j,_,hval⟩ := Finset.mem_image.mp hm
    have hh := congrArg (· % p) hval
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by decide))] at hh
    exact hh.symm
  exact fun x hx y hy => (hcon x hx).trans (hcon y hy).symm

/-- For a fixed spectrum at prime size, its low-digit injectivity
determines the opposite low-digit geometry of every partner. -/
theorem prime_size_partner_low_digits {p : ℕ} [NeZero (p^2*2)]
    (hp : Nat.Prime p) (hodd : ¬2 ∣ p)
    (A B : Finset (ZMod (p^2*2))) (h : IsSpectrum _ A B) (hb : B.card = p) :
    (Set.InjOn (fun b : ZMod (p^2*2) => b.val % p) (↑B : Set _) →
      ∀ x ∈ A, ∀ y ∈ A, x.val % p = y.val % p) ∧
    (¬ Set.InjOn (fun b : ZMod (p^2*2) => b.val % p) (↑B : Set _) →
      Set.InjOn (fun a : ZMod (p^2*2) => a.val % p) (↑A : Set _)) := by
  have ha : A.card = p := h.1.symm.trans hb
  have hs := isSpectrum_swap h
  have hh (x y) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :=
    isSpectrum_difference_forces_cyclotomic B A hs x hx y hy hne
  have hsome : 1 < B.card := hb.symm ▸ hp.one_lt
  obtain ⟨r,t,hr,ht,hrt⟩ := Finset.one_lt_card_iff.mp hsome
  constructor
  · intro hinj x hx y hy
    by_cases he : x = y
    · subst y; rfl
    rcases prime_size_difference_two_levels hp hodd B A hs hb hx hy he with hsml | hbig
    · apply (low_res_eq_iff_small_order hp x y).mpr
      rcases hsml with hsml | hsml
      · rw [hsml]; exact Nat.dvd_mul_right _ _
      · rw [hsml]
    · have hzero := hh x y hx hy he
      have hc := high_mode_forces_low_const hp hodd B hb (by
        rcases hbig with hbig | hbig
        · exact Or.inl (by simpa only [hbig] using hzero)
        · exact Or.inr (by simpa only [hbig] using hzero))
      exact (hrt (hinj hr ht (hc r hr t ht))).elim
  · intro hni x hx y hy heq
    by_contra hne
    have hx' : x ∈ A := hx
    have hy' : y ∈ A := hy
    rcases prime_size_difference_two_levels hp hodd B A hs hb hx' hy' hne with hsml | hbig
    · have hzero := hh x y hx' hy' hne
      apply hni
      apply low_residue_transversal_of_odd_prime_size_mode hp hodd B hb
      rcases hsml with hsml | hsml
      · exact Or.inl (by simpa only [hsml] using hzero)
      · exact Or.inr (by simpa only [hsml] using hzero)
    · have hd := (low_res_eq_iff_small_order hp x y).mp heq
      have hp2 : p^2 ≤ p*2 := by
        apply Nat.le_of_dvd (Nat.mul_pos hp.pos (by decide))
        rcases hbig with hbig | hbig
        · simpa only [hbig] using hd
        · apply (Nat.dvd_mul_right (p^2) 2).trans
          simpa only [hbig] using hd
      have hp_le : p ≤ 2 := Nat.le_of_mul_le_mul_left (by simpa only [pow_two] using hp2) hp.pos
      have hp_eq : p = 2 := by have := hp.two_le; omega
      exact hodd (hp_eq ▸ dvd_rfl)


end FugledeP2Q2R

#print axioms FugledeP2Q2R.prime_size_difference_two_levels
#print axioms FugledeP2Q2R.prime_size_partner_low_digits
