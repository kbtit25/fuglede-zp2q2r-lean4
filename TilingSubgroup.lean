module

public import TilingDilation
public import PeriodicSlices
public import PrimaryAllocation

/-! The actual subgroup tilings obtained after a coprime-cardinality
prime dilation, with no extra combinatorial premises. -/

public section

open scoped BigOperators

namespace FugledeP2Q2R

theorem scaledPoint_cast_eq_nsmul {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)] (a : ZMod (m * k)) :
    scaledPoint m k (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) a) = k • a := by
  have hcast : ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) a = (a.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
  have ha : a = ((a.val % m + m * (a.val / m) : ℕ) : ZMod (m * k)) := by
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  rw [hcast, scaledPoint, ZMod.val_natCast, nsmul_eq_mul]
  conv_rhs => rw [ha]
  push_cast
  have hz : (k : ZMod (m * k)) * m = 0 := by
    rw [mul_comm, ← Nat.cast_mul, ZMod.natCast_self]
  rw [mul_add, ← mul_assoc, hz, zero_mul, add_zero]
  exact mul_comm _ _

theorem tiling_slices_of_scaled_tile {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)]
    (C : Finset (ZMod m)) (B : Finset (ZMod (m * k)))
    (ht : ∀ z : ZMod (m * k), ∃! s : ZMod (m * k) × ZMod (m * k),
      s.1 ∈ C.image (scaledPoint m k) ∧ s.2 ∈ B ∧ s.1 + s.2 = z) :
    ∀ j : Fin k, ∀ x : ZMod m, ∃! s : ZMod m × ZMod m,
      s.1 ∈ C ∧ s.2 ∈ actualSlice B j ∧ s.1 + s.2 = x := by
  classical
  intro j x
  let e := scaledDigits m k
  let z := e.symm (x, j)
  have hz : e z = (x, j) := e.apply_symm_apply _
  obtain ⟨⟨c, b⟩, ⟨hc, hb, hsum⟩, hu⟩ := ht z
  obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hc
  change scaledPoint m k u + b = z at hsum
  have hsum' : b + scaledPoint m k u = z := (add_comm _ _).trans hsum
  have he := congrArg e hsum'
  change scaledDigits m k (b + scaledPoint m k u) = e z at he
  rw [scaledDigits_add_scaledPoint] at he
  change ((e b).1 + u, (e b).2) = e z at he
  rw [hz] at he
  have hej : (e b).2 = j := congrArg Prod.snd he
  have hj : (e b).1 ∈ actualSlice B j := by
    apply (mem_actualSlice_iff B _ _).mpr
    change e.symm ((e b).1, j) ∈ B
    rw [← hej, Prod.mk.eta, Equiv.symm_apply_apply]
    exact hb
  refine ⟨(u, (e b).1), ⟨huC, hj, (add_comm _ _).trans (congrArg Prod.fst he)⟩, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
  let b' := e.symm (t, j)
  have hb' : b' ∈ B := (mem_actualSlice_iff B t j).mp ht
  have he' : e b' = (t, j) := e.apply_symm_apply _
  have hsum'' : scaledPoint m k s + b' = z := by
    apply e.injective
    rw [add_comm]
    change scaledDigits m k (b' + scaledPoint m k s) = e z
    rw [scaledDigits_add_scaledPoint]
    change ((e b').1 + s, (e b').2) = e z
    rw [he', hz]
    exact Prod.ext ((add_comm _ _).trans hst) rfl
  have hsame := hu (scaledPoint m k s, b')
    ⟨Finset.mem_image_of_mem _ hs, hb', hsum''⟩
  have hs' : scaledPoint m k s = scaledPoint m k u := congrArg Prod.fst hsame
  have hb'b : b' = b := congrArg Prod.snd hsame
  have ht' : (e b').1 = t := congrArg Prod.fst he'
  exact Prod.ext (scaledPoint_injective hs') (ht'.symm.trans (congrArg (fun w => (e w).1) hb'b))

/-- A coprime-cardinality tile dilates into the subgroup, and its projected
image tiles the subgroup with each corresponding slice of the partner. -/
theorem coprime_prime_subgroup_tiling {m p : ℕ}
    [NeZero m] [NeZero p] [NeZero (m * p)] (hp : Nat.Prime p)
    (A B : Finset (ZMod (m * p))) (ha : ¬ p ∣ A.card)
    (h : ∀ z : ZMod (m * p), ∃! s : ZMod (m * p) × ZMod (m * p),
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = z) :
    let f := ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)
    Set.InjOn f (↑A : Set _) ∧
    ∀ j : Fin p, ∀ x : ZMod m, ∃! s : ZMod m × ZMod m,
      s.1 ∈ A.image f ∧ s.2 ∈ actualSlice B j ∧ s.1 + s.2 = x := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right m p) (ZMod m)
  obtain ⟨hinj, htil⟩ := dilate_tile_by_prime_coprime_card A B hp ha h
  have hcomp (a : ZMod (m * p)) : scaledPoint m p (f a) = p • a :=
    scaledPoint_cast_eq_nsmul a
  have himage : (A.image f).image (scaledPoint m p) = A.image (fun a => p • a) := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun x _ => hcomp x)
  refine ⟨?_, tiling_slices_of_scaled_tile (A.image f) B (by simpa only [himage] using htil)⟩
  intro a ha a' ha' he
  apply hinj ha ha'
  change p • a = p • a'
  change f a = f a' at he
  rw [← hcomp a, ← hcomp a', he]

theorem scaledPoint_addOrder {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (b : ZMod m) : addOrderOf (scaledPoint m k b) = addOrderOf b := by
  let f : ZMod m →+ ZMod (m * k) :=
    { toFun := scaledPoint m k
      map_zero' := by simp [scaledPoint]
      map_add' := scaledPoint_add }
  exact addOrderOf_injective f scaledPoint_injective b

theorem projected_mask_mode_iff {m k d : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (hd : d ∣ m) :
    let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
    Set.InjOn f (↑A : Set _) →
    (Polynomial.cyclotomic d ℤ ∣ maskPolynomial (A.image f) ↔
      Polynomial.cyclotomic d ℤ ∣ maskPolynomial A) := by
  classical
  intro f hinj
  let b : ZMod m := (m / d : ℕ)
  have horder : addOrderOf b = d := addOrderOf_cast_cofactor hd
  have hs : addOrderOf (scaledPoint m k b) = d := (scaledPoint_addOrder b).trans horder
  rw [← horder, ← spectral_sum_zero_iff_cyclotomic_order (A.image f) b]
  rw [horder, ← hs, ← spectral_sum_zero_iff_cyclotomic_order A (scaledPoint m k b)]
  rw [Finset.sum_image hinj]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  calc
    character m (f a) b = character m b (f a) := by simp only [character, mul_comm]
    _ = character (m * k) (scaledPoint m k b) a := (character_scaledPoint b a).symm
    _ = _ := by simp only [character, mul_comm]

/-- In the prime subgroup reduction, all pure modes of the second tile at
orders dividing the subgroup are retained in every smaller tiling slice. -/
theorem partner_primary_mode_in_every_slice {m k p j : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)] (hp : Nat.Prime p)
    (A B : Finset (ZMod (m * k))) (hpd : p ^ (j + 1) ∣ m)
    (ht : ∀ z : ZMod (m * k), ∃! s : ZMod (m * k) × ZMod (m * k),
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = z)
    (hz : Polynomial.cyclotomic (p ^ (j + 1)) ℤ ∣ maskPolynomial B) :
    let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
    Set.InjOn f (↑A : Set _) →
    (∀ j : Fin k, ∀ x : ZMod m, ∃! s : ZMod m × ZMod m,
      s.1 ∈ A.image f ∧ s.2 ∈ actualSlice B j ∧ s.1 + s.2 = x) →
    ∀ t : Fin k, Polynomial.cyclotomic (p ^ (j + 1)) ℤ ∣ maskPolynomial (actualSlice B t) := by
  classical
  intro f hf hs t
  have hdN : p ^ (j + 1) ∣ m * k := hpd.trans (Nat.dvd_mul_right m k)
  have hj : j < (m * k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne _)).mp hdN
  have hB := (mem_primaryLevels B).mpr ⟨hj, hz⟩
  have hd := (tiles_primaryLevels_exact hp A B ht).2.1
  have hx : ¬ Polynomial.cyclotomic (p ^ (j + 1)) ℤ ∣ maskPolynomial A := by
    intro hzero
    exact Finset.disjoint_left.mp hd ((mem_primaryLevels A).mpr ⟨hj, hzero⟩) hB
  have hgt : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (by omega)
  exact (tile_or_complement_has_divisor_mode (A.image f) (actualSlice B t) (hs t) hpd hgt).resolve_left
    (fun h => hx ((projected_mask_mode_iff A hpd hf).mp h))

theorem sum_character_eq_sum_slices {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (B : Finset (ZMod (m * k))) (b : ZMod (m * k)) :
    (∑ a ∈ B, character (m * k) a b) =
      ∑ j : Fin k, character (m * k) (j.val : ZMod (m * k)) b *
        ∑ x ∈ actualSlice B j,
          character m x (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) b) := by
  classical
  let e := scaledDigits m k
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  rw [← Finset.sum_fiberwise B (fun a => (e a).2) (fun a => character (m * k) a b)]
  apply Finset.sum_congr rfl
  intro j _
  have hi : Set.InjOn (fun a => (e a).1) (↑(B.filter fun a => (e a).2 = j) : Set _) := by
    intro a ha c hc he
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hc' := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
    exact e.injective (Prod.ext he (ha'.trans hc'.symm))
  change (∑ a ∈ B.filter (fun a => (e a).2 = j), character (m * k) a b) =
    character (m * k) j.val b *
    ∑ x ∈ (B.filter (fun a => (e a).2 = j)).image (fun a => (e a).1), character m x (f b)
  rw [Finset.sum_image hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hj := (Finset.mem_filter.mp ha).2
  have hrep : scaledPoint m k (e a).1 + (j.val : ZMod (m * k)) = a := by
    rw [← hj]
    exact e.symm_apply_apply a
  conv_lhs => rw [← hrep]
  have hadd (u v : ZMod (m * k)) : character (m * k) (u + v) b =
      character (m * k) v b * character (m * k) u b := by
    simp only [character_eq_stdAddChar, add_mul, AddChar.map_add_eq_mul]
    exact mul_comm _ _
  rw [hadd, character_scaledPoint]

theorem mask_mode_of_every_slice {m r d : ℕ}
    [NeZero m] [NeZero r] [NeZero (m * r)]
    (hc : m.Coprime r) (B : Finset (ZMod (m * r))) (hd : d ∣ m)
    (hs : ∀ j : Fin r, Polynomial.cyclotomic d ℤ ∣ maskPolynomial (actualSlice B j))
    (s : ZMod r) :
    Polynomial.cyclotomic (Nat.lcm d (addOrderOf s)) ℤ ∣ maskPolynomial B := by
  let e := ZMod.chineseRemainder hc
  let t : ZMod m := (m / d : ℕ)
  let b := e.symm (t, s)
  let f := ZMod.castHom (Nat.dvd_mul_right m r) (ZMod m)
  have hfst (a : ZMod (m * r)) : (e a).1 = f a := by
    have hf : f a = (a.val : ZMod m) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
    rw [hf]
    conv_lhs =>
      arg 1
      rw [← ZMod.natCast_zmod_val a, map_natCast]
    rfl
  have hfb : f b = t := by rw [← hfst, show e b = (t, s) from e.apply_symm_apply _]
  have hto : addOrderOf t = d := addOrderOf_cast_cofactor hd
  have hb : addOrderOf b = Nat.lcm d (addOrderOf s) := by
    change addOrderOf (e.symm.toAddEquiv (t, s)) = _
    rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf_mk, hto]
  rw [← hb, ← spectral_sum_zero_iff_cyclotomic_order B b, sum_character_eq_sum_slices]
  apply Finset.sum_eq_zero
  intro j _
  have hlocal := hs j
  rw [← hto, ← spectral_sum_zero_iff_cyclotomic_order (actualSlice B j) t] at hlocal
  change character (m * r) j.val b * (∑ x ∈ actualSlice B j, character m x (f b)) = 0
  rw [hfb, hlocal, mul_zero]

/-- The order of a cyclic character after restricting it to the index-k subgroup. -/
theorem restricted_frequency_order {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)] (b : ZMod (m*k)) :
    addOrderOf (ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) b) =
      addOrderOf b / Nat.gcd (addOrderOf b) k := by
  rw [← scaledPoint_addOrder (k := k), scaledPoint_cast_eq_nsmul, addOrderOf_nsmul]

/-- Restricting the mask of a translated subgroup tile to a character
is exactly the lower mask up to a nonzero phase. -/
theorem scaled_coset_mode_iff {m k d : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)] (C : Finset (ZMod m)) (t : ZMod (m*k))
    (hd : d ∣ m*k) :
    (Polynomial.cyclotomic d ℤ ∣ maskPolynomial
      ((C.image (scaledPoint m k)).image fun c => c + t)) ↔
      Polynomial.cyclotomic (d / Nat.gcd d k) ℤ ∣ maskPolynomial C := by
  classical
  let b : ZMod (m*k) := ((m*k)/d : ℕ)
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  have hb : addOrderOf b = d := addOrderOf_cast_cofactor hd
  have hfb : addOrderOf (f b) = d / Nat.gcd d k := by
    dsimp only [f]
    rw [restricted_frequency_order, hb]
  rw [← hb, ← spectral_sum_zero_iff_cyclotomic_order _ b]
  rw [hb, ← hfb, ← spectral_sum_zero_iff_cyclotomic_order C (f b)]
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h),
    Finset.sum_image scaledPoint_injective.injOn]
  have hsum : (∑ c ∈ C, character (m*k) (scaledPoint m k c + t) b) =
        character (m*k) t b * ∑ c ∈ C, character m c (f b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [← character_scaledPoint]
    simp only [character_eq_stdAddChar, add_mul, AddChar.map_add_eq_mul]
    exact mul_comm _ _
  rw [hsum]
  have hn : character (m*k) t b ≠ 0 := Complex.exp_ne_zero _
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hn, fun h => by rw [h, mul_zero]⟩

/-- When all lower slices vanish at the restricted order, their union
vanishes at the original order. Unlike the coprime version, this works
also when the subgroup still contains part of the removed prime axis. -/
theorem mask_mode_of_every_restricted_slice {m k d : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)] (B : Finset (ZMod (m*k))) (hd : d ∣ m*k)
    (hs : ∀ j : Fin k, Polynomial.cyclotomic (d / Nat.gcd d k) ℤ ∣
      maskPolynomial (actualSlice B j)) :
    Polynomial.cyclotomic d ℤ ∣ maskPolynomial B := by
  let b : ZMod (m*k) := ((m*k)/d : ℕ)
  let f := ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m)
  have hb : addOrderOf b = d := addOrderOf_cast_cofactor hd
  have hfb : addOrderOf (f b) = d / Nat.gcd d k := by
    dsimp only [f]
    rw [restricted_frequency_order, hb]
  rw [← hb, ← spectral_sum_zero_iff_cyclotomic_order B b, sum_character_eq_sum_slices]
  apply Finset.sum_eq_zero
  intro j _
  have hlocal := hs j
  rw [← hfb, ← spectral_sum_zero_iff_cyclotomic_order (actualSlice B j) (f b)] at hlocal
  change character (m*k) j.val b * (∑ x ∈ actualSlice B j, character m x (f b)) = 0
  rw [hlocal, mul_zero]

/-- Translating the subgroup factor does not change any of its partners
in the lower slices. -/
theorem tiling_slices_of_scaled_coset {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)]
    (C : Finset (ZMod m)) (A B : Finset (ZMod (m*k))) (t : ZMod (m*k))
    (hA : A = (C.image (scaledPoint m k)).image fun a => a + t)
    (ht : ∀ x : ZMod (m*k), ∃! s : ZMod (m*k) × ZMod (m*k),
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = x) :
    ∀ j : Fin k, ∀ x : ZMod m, ∃! s : ZMod m × ZMod m,
      s.1 ∈ C ∧ s.2 ∈ actualSlice B j ∧ s.1 + s.2 = x := by
  classical
  apply tiling_slices_of_scaled_tile C B
  intro x
  obtain ⟨⟨a,b⟩,⟨ha,hb,hab⟩,hu⟩ := ht (x+t)
  rw [hA] at ha
  obtain ⟨u,huC,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨(u,b),⟨huC,hb,?_⟩,?_⟩
  · change u+t+b = x+t at hab
    rw [add_right_comm] at hab
    exact add_right_cancel hab
  · rintro ⟨v,w⟩ ⟨hv,hw,hvw⟩
    have hmem : v+t ∈ A := hA.symm ▸ Finset.mem_image_of_mem _ hv
    have hsum : v+t+w = x+t := by rw [add_right_comm]; exact congrArg (· + t) hvw
    have he := hu (v+t,w) ⟨hmem,hw,hsum⟩
    have hwb := congrArg (fun z : ZMod (m*k) × ZMod (m*k) => z.2) he
    have hvu := congrArg (fun z : ZMod (m*k) × ZMod (m*k) => z.1) he
    exact Prod.ext (add_right_cancel hvu) hwb

/-- Purity in the ambient partner forces a nontrivial restricted pure
mode in each slice, using the exact allocation of prime-power zeros. -/
theorem partner_pure_restricted_in_every_slice {m k p j : ℕ}
    [NeZero m] [NeZero k] [NeZero (m*k)] (hp : Nat.Prime p)
    (C : Finset (ZMod m)) (A B : Finset (ZMod (m*k))) (t : ZMod (m*k))
    (hA : A = (C.image (scaledPoint m k)).image fun a => a + t)
    (ht : ∀ x : ZMod (m*k), ∃! s : ZMod (m*k) × ZMod (m*k),
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = x)
    (hpd : p^(j+1) ∣ m*k)
    (hz : Polynomial.cyclotomic (p^(j+1)) ℤ ∣ maskPolynomial B)
    (hdiv : p^(j+1) / Nat.gcd (p^(j+1)) k ∣ m)
    (hgt : 1 < p^(j+1) / Nat.gcd (p^(j+1)) k)
    (l : Fin k) :
    Polynomial.cyclotomic (p^(j+1) / Nat.gcd (p^(j+1)) k) ℤ ∣
      maskPolynomial (actualSlice B l) := by
  have hj : j < (m*k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne _)).mp hpd
  have hB := (mem_primaryLevels B).mpr ⟨hj,hz⟩
  have hdis := (tiles_primaryLevels_exact hp A B ht).2.1
  have hn : ¬ Polynomial.cyclotomic (p^(j+1)) ℤ ∣ maskPolynomial A := by
    intro hzA
    exact Finset.disjoint_left.mp hdis ((mem_primaryLevels A).mpr ⟨hj,hzA⟩) hB
  rw [hA, scaled_coset_mode_iff C t hpd] at hn
  exact (tile_or_complement_has_divisor_mode C (actualSlice B l)
    (tiling_slices_of_scaled_coset C A B t hA ht l) hdiv hgt).resolve_left hn

end FugledeP2Q2R

#print axioms FugledeP2Q2R.restricted_frequency_order
#print axioms FugledeP2Q2R.scaled_coset_mode_iff
#print axioms FugledeP2Q2R.mask_mode_of_every_restricted_slice

#print axioms FugledeP2Q2R.tiling_slices_of_scaled_coset
#print axioms FugledeP2Q2R.partner_pure_restricted_in_every_slice
