module

public import OddPrimeSizeComplement
public import PeriodicModeBridge
public import EvenSquaredOddBalancedComplete

/-! A common complement at exact odd prime size in Z/(4p²).
The fourth-order twist becomes a squared cyclotomic factor in
characteristic two, so the canonical low-digit dichotomy survives. -/

public section
open scoped BigOperators
open Polynomial
namespace FugledeP2Q2R

private theorem evenR_cyclotomic_dvd_sub_residue_power (n k : ℕ) :
    cyclotomic n (ZMod 2) ∣ ((X : Polynomial (ZMod 2))^k - X^(k%n)) := by
  let X₂ : Polynomial (ZMod 2) := X
  have hd : X₂^n - 1 ∣ X₂^(n*(k/n)) - 1 := by
    simpa only [one_pow,pow_mul] using sub_dvd_pow_sub_pow (X₂^n) 1 (k/n)
  apply (cyclotomic.dvd_X_pow_sub_one n (ZMod 2)).trans
  have he : X₂^k - X₂^(k%n) = X₂^(k%n)*(X₂^(n*(k/n))-1) := by
    rw [mul_sub,mul_one,← pow_add,Nat.mod_add_div]
  rw [he]
  exact dvd_mul_of_dvd_right hd _

/-- The quartic twist is removed in characteristic two just as the
quadratic twist is; its image is the square of the odd-order factor. -/
theorem evenR_cyclotomic_dvd_residue_parity {N n : ℕ} (hn : ¬ 2 ∣ n)
    (A : Finset (ZMod N))
    (h : (cyclotomic n ℤ ∣ maskPolynomial A) ∨
      (cyclotomic (n*2) ℤ ∣ maskPolynomial A) ∨ (cyclotomic (n*4) ℤ ∣ maskPolynomial A)) :
    cyclotomic n (ZMod 2) ∣ residueParityMask n A := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  have hmap : cyclotomic n (ZMod 2) ∣ (maskPolynomial A).map f := by
    rcases h with h | h | h
    · have hh := (Polynomial.mapRingHom f).map_dvd h
      change (cyclotomic n ℤ).map f ∣ (maskPolynomial A).map f at hh
      simpa only [map_cyclotomic] using hh
    · have hh := (Polynomial.mapRingHom f).map_dvd h
      change (cyclotomic (n*2) ℤ).map f ∣ (maskPolynomial A).map f at hh
      simpa only [map_cyclotomic,cyclotomic_double_eq_charTwo hn] using hh
    · have hh := (Polynomial.mapRingHom f).map_dvd h
      change (cyclotomic (n*4) ℤ).map f ∣ (maskPolynomial A).map f at hh
      rw [map_cyclotomic] at hh
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have he := cyclotomic_mul_prime_pow_eq (ZMod 2) (k := 2) hn (by decide)
      have he' : cyclotomic (n*4) (ZMod 2) = cyclotomic n (ZMod 2)^2 := by
        change cyclotomic (n * 2^2) (ZMod 2) = _
        rw [mul_comm n,he]
        rfl
      rw [he'] at hh
      exact (dvd_pow_self _ (by decide)).trans hh
  have hmask : residueParityMask n A =
      ∑ a ∈ A, (X : Polynomial (ZMod 2))^(a.val % n) := by
    ext k
    rw [residueParityMask_coeff,finsetSum_coeff]
    symm
    simpa only [coeff_X_pow,eq_comm] using
      (Finset.sum_boole (R := ZMod 2) (fun a : ZMod N => k = a.val % n) A)
  have hsub : cyclotomic n (ZMod 2) ∣ (maskPolynomial A).map f - residueParityMask n A := by
    simpa only [maskPolynomial,hmask,Polynomial.map_sum,Polynomial.map_pow,
      Polynomial.map_X,← Finset.sum_sub_distrib] using
      (Finset.dvd_sum (s := A) (fun a _ => evenR_cyclotomic_dvd_sub_residue_power n a.val))
  exact (dvd_sub hmap hsub).trans (by simp)

private theorem evenR_low_residue_transversal {N p : ℕ} (hp : Nat.Prime p)
    (hodd : ¬2 ∣ p) (A : Finset (ZMod N)) (hs : A.card = p)
    (hz : (cyclotomic p ℤ ∣ maskPolynomial A) ∨
      (cyclotomic (p*2) ℤ ∣ maskPolynomial A) ∨ (cyclotomic (p*4) ℤ ∣ maskPolynomial A)) :
    Set.InjOn (fun a : ZMod N => a.val % p) (↑A : Set _) := by
  let F := residueParityMask p A
  have hdiv := evenR_cyclotomic_dvd_residue_parity hodd A hz
  have hdiv' : cyclotomic (p^(0+1)) (ZMod 2) ∣ residueParityMask (p^(0+1)) A := by simpa using hdiv
  have ha := residueParityMask_coeff_nonzero_some hp.pos A (hs.symm ▸ hodd)
  obtain ⟨i,hi,hni⟩ := ha
  have hcoef (j : ℕ) (hj : j < p) : F.coeff j = F.coeff 0 := by
    have hh := residueParityMask_coeff_eq_low_digit hp A hdiv' j (by simpa using hj)
    simpa [F,Nat.mod_one] using hh
  have hnon : F.coeff 0 ≠ 0 := fun hh => hni ((hcoef i hi).trans hh)
  have hrange : Finset.range p ⊆ A.image (fun a : ZMod N => a.val % p) := by
    intro j hj
    let T := A.filter (fun a => a.val % p = j)
    have hTn : T.Nonempty := by
      by_contra hempty
      apply hnon
      have he := (hcoef j (Finset.mem_range.mp hj)).symm
      rw [he]
      change (residueParityMask p A).coeff j = 0
      rw [residueParityMask_coeff]
      change (T.card : ZMod 2) = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
      simp
    obtain ⟨x,hx⟩ := hTn
    obtain ⟨hxA,hxr⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨x,hxA,hxr⟩
  apply Finset.injOn_of_card_image_eq
  apply le_antisymm Finset.card_image_le
  rw [hs]
  simpa only [Finset.card_range] using Finset.card_le_card hrange

/-- At odd size p, a p² or 2p² zero forces the full projected high-digit
coset, not just a parity relation. -/
private theorem evenR_high_residue_coset {N p : ℕ} (hp : Nat.Prime p)
    (hodd : ¬2 ∣ p) (A : Finset (ZMod N)) (hs : A.card = p)
    (hz : (cyclotomic (p^2) ℤ ∣ maskPolynomial A) ∨
      (cyclotomic (p^2*2) ℤ ∣ maskPolynomial A) ∨ (cyclotomic (p^2*4) ℤ ∣ maskPolynomial A)) :
    ∃ b < p, A.image (fun a : ZMod N => a.val % p^2) =
      (Finset.range p).image (fun j => b+p*j) := by
  have hp2 : 0 < p^2 := pow_pos hp.pos _
  have ho2 : ¬2 ∣ p^2 := fun hh => hodd (Nat.prime_two.dvd_of_dvd_pow hh)
  have hd := evenR_cyclotomic_dvd_residue_parity ho2 A hz
  obtain ⟨i,hi,hni⟩ := residueParityMask_coeff_nonzero_some hp2 A (hs.symm ▸ hodd)
  let F := residueParityMask (p^2) A
  let b := i % p
  have hb : b < p := Nat.mod_lt _ hp.pos
  have hc (k : ℕ) (hk : k < p^2) : F.coeff k = F.coeff (k%p) := by
    have hh := residueParityMask_coeff_eq_low_digit (j := 1) hp A hd k hk
    simpa [F] using hh
  have hnb : F.coeff b ≠ 0 := fun hh => hni ((hc i hi).trans hh)
  refine ⟨b,hb,?_⟩
  let g := fun j : ℕ => b+p*j
  have hsub : (Finset.range p).image g ⊆ A.image (fun a : ZMod N => a.val % p^2) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_range.mp hj
    have hg : g j < p^2 := calc
      b+p*j < p+p*j := Nat.add_lt_add_right hb _
      _ = p*(j+1) := by ring
      _ ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left p hj'
    have hmod : g j % p = b := by dsimp [g]; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    have hnz : F.coeff (g j) ≠ 0 := by rw [hc _ hg,hmod]; exact hnb
    let T := A.filter (fun a => a.val % p^2 = g j)
    have hT : T.Nonempty := by
      by_contra hn
      apply hnz
      change (residueParityMask (p^2) A).coeff (g j) = 0
      rw [residueParityMask_coeff]
      change (T.card : ZMod 2) = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
    obtain ⟨a,ha⟩ := hT
    exact Finset.mem_image.mpr ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have hg : Function.Injective g := by
    intro x y hh
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hh)
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ hg,Finset.card_range,← hs]
  exact Finset.card_image_le

private theorem evenR_primeSquareQuad_dvd_cases {p d : ℕ} (hp : Nat.Prime p)
    (hd : d ∣ p^2*4) :
    (d = 1 ∨ d = 2 ∨ d = 4) ∨ (d = p ∨ d = p*2 ∨ d = p*4) ∨
      (d = p^2 ∨ d = p^2*2 ∨ d = p^2*4) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  change b ∣ (2 : ℕ)^2 at hb
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hj' with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> simp

private theorem evenR_nsmul_eq_zero_iff_mod {p : ℕ} [NeZero (p^2*4)]
    (hp : Nat.Prime p) (x : ZMod (p^2*4)) :
    (p*4) • x = 0 ↔ x.val % p = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  conv_lhs => rw [nsmul_eq_mul,← ZMod.natCast_zmod_val x,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact (congrArg (fun d : ℕ => d ∣ p*4*x.val) (show p^2*4 = (p*4)*p by ring)).to_iff.trans
    (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp.pos (by decide)))

private theorem evenR_low_res_eq_iff_order {p : ℕ} [NeZero (p^2*4)]
    (hp : Nat.Prime p) (x y : ZMod (p^2*4)) :
    x.val % p = y.val % p ↔ addOrderOf (x-y) ∣ p*4 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^2*4 from ⟨p*4,by ring⟩) (ZMod p)
  have hv (z : ZMod (p^2*4)) : (f z).val = z.val % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    simp only [f,map_natCast,ZMod.val_natCast]
  rw [← hv x,← hv y,(ZMod.val_injective p).eq_iff]
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,evenR_nsmul_eq_zero_iff_mod hp,← hv (x-y),
    ZMod.val_eq_zero,map_sub,sub_eq_zero]

private theorem evenR_prime_size_difference_two_levels {p : ℕ} [NeZero (p^2*4)]
    (hp : Nat.Prime p) (hodd : ¬2 ∣ p)
    (A B : Finset (ZMod (p^2*4))) (h : IsSpectrum _ A B) (ha : A.card = p)
    {x y : ZMod (p^2*4)} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    (addOrderOf (x-y) = p ∨ addOrderOf (x-y) = p*2 ∨ addOrderOf (x-y) = p*4) ∨
    (addOrderOf (x-y) = p^2 ∨ addOrderOf (x-y) = p^2*2 ∨ addOrderOf (x-y) = p^2*4) := by
  have hd : addOrderOf (x-y) ∣ p^2*4 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rcases evenR_primeSquareQuad_dvd_cases hp hd with (hn | hn | hn) | hn | hn
  · exact (hne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp hn))).elim
  · have hv := isSpectrum_difference_forces_cyclotomic A B h x hx y hy hne
    rw [hn] at hv
    exact (hodd (ha ▸ prime_dvd_card_of_pure_cyclotomic_mode (j := 0)
      Nat.prime_two A (by simpa using hv))).elim
  · have hv := isSpectrum_difference_forces_cyclotomic A B h x hx y hy hne
    rw [hn] at hv
    exact (hodd (ha ▸ prime_dvd_card_of_pure_cyclotomic_mode (j := 1)
      Nat.prime_two A (by simpa using hv))).elim
  · exact Or.inl hn
  · exact Or.inr hn

/-- At exact prime size in Z/(4p²), the low-digit shape of the fixed
spectrum decides the complementary type of every spatial partner. -/
theorem evenR_prime_size_partner_low_digits {p : ℕ} [NeZero (p^2*4)]
    (hp : Nat.Prime p) (hodd : ¬2 ∣ p)
    (A B : Finset (ZMod (p^2*4))) (h : IsSpectrum _ A B) (hb : B.card = p) :
    (Set.InjOn (fun b : ZMod (p^2*4) => b.val % p) (↑B : Set _) →
      ∀ x ∈ A, ∀ y ∈ A, x.val % p = y.val % p) ∧
    (¬ Set.InjOn (fun b : ZMod (p^2*4) => b.val % p) (↑B : Set _) →
      Set.InjOn (fun a : ZMod (p^2*4) => a.val % p) (↑A : Set _)) := by
  classical
  have ha : A.card = p := h.1.symm.trans hb
  constructor
  · intro hj
    obtain ⟨r,t,hr,ht,hrt⟩ := Finset.one_lt_card_iff.mp (hb.symm ▸ hp.one_lt)
    have hne : r.val % p ≠ t.val % p := fun he => hrt (hj hr ht he)
    have hlarge := (evenR_prime_size_difference_two_levels hp hodd A B h ha hr ht hrt).resolve_left
      (by intro hsmall; apply hne; apply (evenR_low_res_eq_iff_order hp r t).mpr
          rcases hsmall with h₁ | h₂ | h₃
          · rw [h₁]; exact Nat.dvd_mul_right _ _
          · rw [h₂]; exact Nat.mul_dvd_mul_left _ (by decide)
          · rw [h₃])
    have he := isSpectrum_difference_forces_cyclotomic A B h r hr t ht hrt
    have hm : (cyclotomic (p^2) ℤ ∣ maskPolynomial A) ∨
        (cyclotomic (p^2*2) ℤ ∣ maskPolynomial A) ∨ (cyclotomic (p^2*4) ℤ ∣ maskPolynomial A) := by
      rcases hlarge with hn | hn | hn
      · exact Or.inl (by rwa [hn] at he)
      · exact Or.inr (Or.inl (by rwa [hn] at he))
      · exact Or.inr (Or.inr (by rwa [hn] at he))
    obtain ⟨b,hb,he⟩ := evenR_high_residue_coset hp hodd A ha hm
    have hcon (x) (hx : x ∈ A) : x.val % p = b := by
      have hh := Finset.mem_image_of_mem (f := fun a : ZMod (p^2*4) => a.val % p^2) hx
      rw [he] at hh
      obtain ⟨j,_,hh⟩ := Finset.mem_image.mp hh
      have hh' := congrArg (· % p) hh
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by decide))] at hh'
      exact hh'.symm
    exact fun x hx y hy => (hcon x hx).trans (hcon y hy).symm
  · intro hni
    have hex : ∃ x ∈ B, ∃ y ∈ B, x.val % p = y.val % p ∧ x ≠ y := by
      by_contra! ht
      exact hni (fun x hx y hy hxy => ht x hx y hy hxy)
    obtain ⟨r,hr,t,ht,heq,hrt⟩ := hex
    have hsmall := (evenR_prime_size_difference_two_levels hp hodd A B h ha hr ht hrt).resolve_right
      (by intro hlarge
          have hdiv := (evenR_low_res_eq_iff_order hp r t).mp heq
          have hbig : p^2 ∣ addOrderOf (r-t) := by
            rcases hlarge with hh | hh | hh
            · rw [hh]
            · rw [hh]; exact Nat.dvd_mul_right _ _
            · rw [hh]; exact Nat.dvd_mul_right _ _
          have hp4 : p ∣ 4 := Nat.dvd_of_mul_dvd_mul_left hp.pos (by
            simpa only [pow_two] using hbig.trans hdiv)
          have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from hp4)
          exact hodd (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one ▸ dvd_rfl))
    have he := isSpectrum_difference_forces_cyclotomic A B h r hr t ht hrt
    apply evenR_low_residue_transversal hp hodd A ha
    rcases hsmall with hn | hn | hn
    · exact Or.inl (by rwa [hn] at he)
    · exact Or.inr (Or.inl (by rwa [hn] at he))
    · exact Or.inr (Or.inr (by rwa [hn] at he))

private theorem evenR_univ_add_singleton {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (b x : G) :
    ∃! z : G × G, z.1 ∈ (Finset.univ : Finset G) ∧
      z.2 ∈ ({b} : Finset G) ∧ z.1+z.2=x := by
  refine ⟨(x-b,b),by simp,?_⟩
  rintro ⟨u,v⟩ ⟨_,hv,hs⟩
  change u+v=x at hs
  have h : v = b := Finset.mem_singleton.mp hv
  subst v
  exact Prod.ext (eq_sub_of_add_eq hs) rfl

private theorem evenR_constant_low_fiber_common {p : ℕ} [NeZero p] [NeZero (p*p)] :
    ∃ T : Finset (ZMod (p*p)), ∀ D : Finset (ZMod (p*p)), D.card = p →
      (∃ b : ZMod p, ∀ a ∈ D, ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p) a = b) →
      ∀ x : ZMod (p*p), ∃! z : ZMod (p*p) × ZMod (p*p),
        z.1 ∈ D ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
  let l := fun b : ZMod p => (cyclicDigits p p).symm (b,(0 : Fin p))
  let T := Finset.univ.image l
  have hfl (b : ZMod p) : f (l b) = b := by
    change ZMod.castHom _ _ ((cyclicDigits p p).symm (b,(0 : Fin p))) = b
    rw [← cyclicDigits_fst]
    exact congrArg Prod.fst ((cyclicDigits p p).apply_symm_apply (b,(0 : Fin p)))
  have himg : T.image f = Finset.univ := by
    ext b
    simp only [Finset.mem_univ,iff_true]
    exact Finset.mem_image.mpr ⟨l b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,hfl b⟩
  have hi : Set.InjOn f (↑T : Set _) := Finset.injOn_of_card_image_eq (by
    rw [himg]
    apply le_antisymm
    · calc
        Finset.univ.card = (T.image f).card := congrArg Finset.card himg.symm
        _ ≤ T.card := Finset.card_image_le
    · exact Finset.card_image_le)
  refine ⟨T,?_⟩
  rintro D hd ⟨b,hb⟩
  have hsub : D ⊆ fiberPreimage (k := p) ({b} : Finset (ZMod p)) := by
    intro a ha
    rw [fiberPreimage_eq_filter]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_singleton.mpr (hb a ha)⟩
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_fiberPreimage,Finset.card_singleton,one_mul,hd])
  have h0 : ∀ x : ZMod p, ∃! z : ZMod p × ZMod p,
      z.1 ∈ T.image f ∧ z.2 ∈ ({b} : Finset (ZMod p)) ∧ z.1+z.2=x := by
    rw [himg]; exact evenR_univ_add_singleton b
  apply unique_add_comm T D
  rw [he,fiberPreimage_eq_filter]
  exact unique_add_with_preimage_of_injOn f.toAddMonoidHom T {b} hi h0

/-- At size p, every partner of the same spectrum in Z/(4p²)
has one common complement determined by the spectrum's low digits. -/
theorem common_complement_prime_size_quarter_square {p : ℕ} [NeZero (p^2*4)]
    (hp : Nat.Prime p) (hodd : ¬2 ∣ p)
    (B : Finset (ZMod (p^2*4))) (hb : B.card = p) :
    ∃ T : Finset (ZMod (p^2*4)), ∀ A : Finset (ZMod (p^2*4)), IsSpectrum _ A B →
      ∀ x : ZMod (p^2*4), ∃! z : ZMod (p^2*4) × ZMod (p^2*4),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let f := ZMod.castHom (show p*p ∣ p^2*4 by rw [pow_two]; exact Nat.dvd_mul_right _ _) (ZMod (p*p))
  let g := ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p)
  let h0 := ZMod.castHom (show p ∣ p^2*4 from ⟨p*4,by ring⟩) (ZMod p)
  have hv (a : ZMod (p^2*4)) : (h0 a).val = a.val % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    simp only [h0,map_natCast,ZMod.val_natCast]
  have hcomp (a : ZMod (p^2*4)) : g (f a) = h0 a := by
    rw [← ZMod.natCast_zmod_val a]
    simp only [g,f,h0,map_natCast]
  by_cases hB : Set.InjOn (fun b : ZMod (p^2*4) => b.val % p) (↑B : Set _)
  · obtain ⟨T,hT⟩ := evenR_constant_low_fiber_common (p := p)
    refine ⟨Finset.univ.filter (fun a => f a ∈ T),?_⟩
    intro A h
    have ha : A.card = p := h.1.symm.trans hb
    have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ hp.pos)
    have hh : ¬2 ∣ A.card := ha.symm ▸ hodd
    have hi : Set.InjOn f (↑A : Set _) := by
      let f' := ZMod.castHom (Nat.dvd_mul_right (p^2) 4) (ZMod (p^2))
      have hi' : Set.InjOn f' (↑A : Set (ZMod (p^2*4))) :=
        (spectralPair_cast_primePower_injective (e := 2) Nat.prime_two A B h hh).1
      let e := ZMod.ringEquivCongr (pow_two p)
      have heq (a : ZMod (p^2*4)) : e (f' a) = f a := by
        rw [← ZMod.natCast_zmod_val a]
        simp only [f,f',map_natCast]
      intro x hx y hy he
      apply hi' hx hy
      exact e.injective ((heq x).trans (he.trans (heq y).symm))
    obtain ⟨a,ha0⟩ := hA
    have hc := (evenR_prime_size_partner_low_digits hp hodd A B h hb).1 hB
    have hD : (A.image f).card = p := (Finset.card_image_of_injOn hi).trans ha
    have hconst : ∃ b : ZMod p, ∀ y ∈ A.image f, g y = b := by
      refine ⟨h0 a,?_⟩
      intro y hy
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hy
      rw [hcomp]
      exact (ZMod.val_injective p) (by rw [hv,hv]; exact hc a' ha' a ha0)
    exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A T hi (hT _ hD hconst)
  · refine ⟨Finset.univ.filter (fun a => h0 a ∈ ({0} : Finset (ZMod p))),?_⟩
    intro A h
    have hi0 := (evenR_prime_size_partner_low_digits hp hodd A B h hb).2 hB
    have hi : Set.InjOn h0 (↑A : Set _) := by
      intro a ha b hb' he
      apply hi0 ha hb'
      change a.val % p = b.val % p
      rw [← hv,← hv,he]
    have he : A.image h0 = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injOn hi,← h.1,hb,Finset.card_univ,ZMod.card])
    exact unique_add_with_preimage_of_injOn h0.toAddMonoidHom A {0} hi
      (by
        intro x
        change ∃! z : ZMod p × ZMod p, z.1 ∈ A.image h0 ∧ z.2 ∈ ({0} : Finset (ZMod p)) ∧ z.1+z.2=x
        rw [he]
        exact evenR_univ_add_singleton 0 x)
/-- The R-period branch of the squared-even odd divisor QR closes
bilaterally with no external lower-group tiling or common-complement
input. The quotient and each spectral slice have size Q in Z/(4Q²). -/
theorem tiles_both_even_squared_odd_QR_of_R_period {n Q R : ℕ} [NeZero n]
    (hQ : Nat.Prime Q) (hQ2 : Q ≠ 2) (hR : Nat.Prime R)
    (hn : n = (Q^2*4)*R)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hper : ∀ a ∈ A, ∀ t : ZMod n, R • t = 0 → a+t ∈ A) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  subst n
  let m := Q^2*4
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ hQ.ne_zero) (by decide)⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m R) (ZMod m))
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos hQ.pos hR.pos)
  have hC : C.Nonempty := hA.image _
  have hOdd : ¬2 ∣ Q := fun hd => hQ2 (((Nat.dvd_prime hQ).mp hd).resolve_left (by decide)).symm
  have heq : A = fiberPreimage (k := R) C := eq_fiberPreimage_of_torsion_closure A hper
  have hc : C.card = Q := by
    have hh := card_fiberPreimage (k := R) C
    rw [← heq,hs] at hh
    exact (Nat.eq_of_mul_eq_mul_right hR.pos hh).symm
  rw [heq] at h ⊢
  let j : Fin R := ⟨0,hR.pos⟩
  have hj := isSpectrum_actual_periodic_slice C B hC h j
  have hd : (actualSlice B j).card = Q := hj.1.symm.trans hc
  have hcommon := common_complement_prime_size_quarter_square hQ hOdd C hc
  obtain ⟨T,hT⟩ := common_complement_prime_size_quarter_square hQ hOdd (actualSlice B j) hd
  exact tiles_periodic_spectral_pair C B hC h ⟨T,hT C (isSpectrum_swap hj)⟩ hcommon

/-- In Z/(4pq), at odd prime size p, every spectral set is a
transversal mod p. Remove the distinct odd singleton first by the
proved spectral projection, and then use the order-four injectivity. -/
theorem prime_size_transversal_of_four_and_distinct_odd_singleton {p q : ℕ}
    [NeZero (q*(p*4))] [NeZero p] (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (A B : Finset (ZMod (q*(p*4)))) (h : IsSpectrum _ A B) (ha : A.card = p) :
    let f := ZMod.castHom (show p ∣ q*(p*4) from
      (Nat.dvd_mul_right p 4).trans (Nat.dvd_mul_left _ q)) (ZMod p)
    Set.InjOn f (↑A : Set _) ∧ A.image f = Finset.univ := by
  classical
  let : NeZero (p*4) := ⟨mul_ne_zero hp.ne_zero (by decide)⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let fp := ZMod.castHom (show p ∣ q*(p*4) from
    (Nat.dvd_mul_right p 4).trans (Nat.dvd_mul_left _ q)) (ZMod p)
  let f := ZMod.castHom (Nat.dvd_mul_left (p*4) q) (ZMod (p*4))
  let g := ZMod.castHom (Nat.dvd_mul_right p 4) (ZMod p)
  have hc : q.Coprime (p*4) :=
    ((Nat.coprime_primes hq hp).mpr hpq.symm).mul_right
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2 |>.pow_right 2)
  have hq3 : 3 ≤ q := lt_of_le_of_ne hq.two_le hq2.symm
  have hqN : ¬ q ∣ A.card := ha.symm ▸ hq.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hq hp).mpr hpq.symm)
  have hpN : ¬ 2 ∣ p := fun hd => hp2 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
  have hA : A.Nonempty := Finset.card_pos.mp (ha.symm ▸ hp.pos)
  obtain ⟨hi,_,hspec⟩ :=
    odd_singleton_spectral_projection hq hq3 hc A B hA h hqN
  have hCA : (A.image f).card = p := (Finset.card_image_of_injOn hi).trans ha
  have hj : Set.InjOn g (↑(A.image f) : Set _) :=
    (spectralPair_cast_primePower_injective (m := p) (e := 2) Nat.prime_two
      (A.image f) (B.image f) hspec (hCA.symm ▸ hpN)).1
  have hfg (a : ZMod (q*(p*4))) : g (f a) = fp a := by
    rw [← ZMod.natCast_zmod_val a]
    simp only [f,g,fp,map_natCast]
  have hiP : Set.InjOn fp (↑A : Set _) := by
    intro a ha b hb he
    apply hi ha hb
    apply hj (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb)
    simpa only [hfg] using he
  refine ⟨hiP,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_⟩
  rw [Finset.card_image_of_injOn hiP,ha,Finset.card_univ,ZMod.card]

/-- At size p in Z/(4pq), the entire kernel of the low-p cast is a
single common complement of all partners of any fixed spectrum. -/
theorem common_complement_prime_size_four_and_distinct_odd_singleton {p q : ℕ}
    [NeZero (q*(p*4))] (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (B : Finset (ZMod (q*(p*4)))) (hb : B.card = p) :
    ∃ T : Finset (ZMod (q*(p*4))), ∀ A : Finset (ZMod (q*(p*4))), IsSpectrum _ A B →
      ∀ x : ZMod (q*(p*4)), ∃! z : ZMod (q*(p*4)) × ZMod (q*(p*4)),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ q*(p*4) from
    (Nat.dvd_mul_right p 4).trans (Nat.dvd_mul_left _ q)) (ZMod p)
  refine ⟨Finset.univ.filter (fun a => f a ∈ ({0} : Finset (ZMod p))),?_⟩
  intro A h
  have ha : A.card = p := h.1.symm.trans hb
  obtain ⟨hi,he⟩ := prime_size_transversal_of_four_and_distinct_odd_singleton hp hq hp2 hq2 hpq A B h ha
  apply unique_add_with_preimage_of_injOn f.toAddMonoidHom A {0} hi
  intro x
  change ∃! z : ZMod p × ZMod p, z.1 ∈ A.image f ∧ z.2 ∈ ({0} : Finset (ZMod p)) ∧ z.1+z.2=x
  rw [he]
  exact evenR_univ_add_singleton 0 x

/-- The Q-period branch of the squared-even odd divisor QR also closes
without any external lower-group input. -/
theorem tiles_both_even_squared_odd_QR_of_Q_period {n Q R : ℕ} [NeZero n]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (hn : n = (Q*(R*4))*Q)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hper : ∀ a ∈ A, ∀ t : ZMod n, Q • t = 0 → a+t ∈ A) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  subst n
  let m := Q*(R*4)
  let : NeZero m := ⟨mul_ne_zero hQ.ne_zero (mul_ne_zero hR.ne_zero (by decide))⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let C := A.image (ZMod.castHom (Nat.dvd_mul_right m Q) (ZMod m))
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos hQ.pos hR.pos)
  have hC : C.Nonempty := hA.image _
  have heq : A = fiberPreimage (k := Q) C := eq_fiberPreimage_of_torsion_closure A hper
  have hc : C.card = R := by
    have hh := card_fiberPreimage (k := Q) C
    rw [← heq,hs,mul_comm Q R] at hh
    exact (Nat.eq_of_mul_eq_mul_right hQ.pos hh).symm
  rw [heq] at h ⊢
  let j : Fin Q := ⟨0,hQ.pos⟩
  have hj := isSpectrum_actual_periodic_slice C B hC h j
  have hd : (actualSlice B j).card = R := hj.1.symm.trans hc
  have hcommon := common_complement_prime_size_four_and_distinct_odd_singleton
    hR hQ hR2 hQ2 hQR.symm C hc
  obtain ⟨T,hT⟩ := common_complement_prime_size_four_and_distinct_odd_singleton
    hR hQ hR2 hQ2 hQR.symm (actualSlice B j) hd
  exact tiles_periodic_spectral_pair C B hC h ⟨T,hT C (isSpectrum_swap hj)⟩ hcommon

/-- Only the parity-coset transfer needs a lower spectral-to-tiling
input; both odd-prime periodic branches here tile by constructed
prime-size common complements. -/
theorem tiles_both_even_squared_odd_divisor_with_only_parity_lower {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (lowerParity : ∀ C : Finset (ZMod (2*Q^2*R)), C.Nonempty → Spectral _ C → Tiles _ C) :
    Tiles _ A ∧ Tiles _ B := by
  have hB : B.Nonempty := Finset.card_pos.mp ((h.1.trans hs).symm ▸ Nat.mul_pos hQ.pos hR.pos)
  have go (C D : Finset (ZMod (2^2*Q^2*R))) (hCD : IsSpectrum _ C D) (hc : C.card = Q*R)
      (hp : (∀ a ∈ C, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → a+t ∈ C) ∨
        (∀ a ∈ C, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → a+t ∈ C)) :
      Tiles _ C ∧ Tiles _ D := by
    rcases hp with hpQ | hpR
    · exact tiles_both_even_squared_odd_QR_of_Q_period hQ hR hQ2 hR2 hQR
        (show 2^2*Q^2*R = (Q*(R*4))*Q by ring) C D hCD hc hpQ
    · exact tiles_both_even_squared_odd_QR_of_R_period hQ hQ2 hR
        (show 2^2*Q^2*R = (Q^2*4)*R by ring) C D hCD hc hpR
  rcases even_squared_odd_divisor_both_top_zero_plane_or_period hQ hR hQ2 hR2 hQR A B h hs hTA hTB
    with ⟨u,hpar⟩ | hpA | hpB
  · have hd : 2 ∣ 2^2*Q^2*R := ⟨2*Q^2*R,by ring⟩
    exact (tiles_both_of_prime_index_coset hd (by decide : 0 < 2)
      (show 2^2*Q^2*R = (2*Q^2*R)*2 by ring) B A hB (isSpectrum_swap h) u hpar lowerParity).symm
  · exact go A B h hs hpA
  · exact (go B A (isSpectrum_swap h) (h.1.trans hs) hpB).symm

/-- The odd divisor QR at the squared even prime and two primitive
zeros closes without any external input. In the genuine two-board
branch both sets are actual transversals of the QR quotient. -/
theorem tiles_both_even_squared_odd_divisor_both_top_zero_unconditional {Q R : ℕ}
    [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : Q ≠ 2) (hR2 : R ≠ 2) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = Q*R)
    (hTA : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hTB : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  let : NeZero (Q*R) := ⟨mul_ne_zero hQ.ne_zero hR.ne_zero⟩
  have go (C D : Finset (ZMod (2^2*Q^2*R))) (hCD : IsSpectrum _ C D) (hc : C.card = Q*R)
      (hp : (∀ a ∈ C, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → a+t ∈ C) ∨
        (∀ a ∈ C, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → a+t ∈ C)) :
      Tiles _ C ∧ Tiles _ D := by
    rcases hp with hpQ | hpR
    · exact tiles_both_even_squared_odd_QR_of_Q_period hQ hR hQ2 hR2 hQR
        (show 2^2*Q^2*R = (Q*(R*4))*Q by ring) C D hCD hc hpQ
    · exact tiles_both_even_squared_odd_QR_of_R_period hQ hQ2 hR
        (show 2^2*Q^2*R = (Q^2*4)*R by ring) C D hCD hc hpR
  have bothLow (C : Finset (ZMod (2^2*Q^2*R))) (hc : C.card = Q*R)
      (hCQ : cyclotomic Q ℤ ∣ maskPolynomial C) (hCR : cyclotomic R ℤ ∣ maskPolynomial C)
      (hCQR : cyclotomic (Q*R) ℤ ∣ maskPolynomial C) : Tiles _ C := by
    refine tiles_of_full_quotient_vanishing (show Q*R ∣ 2^2*Q^2*R from ⟨4*Q,by ring⟩) C hc ?_
    intro k hk hn
    obtain ⟨d,e,hd,he,rfl⟩ := dvd_mul.mp hk
    rcases (Nat.dvd_prime hQ).mp hd with rfl | rfl <;>
      rcases (Nat.dvd_prime hR).mp he with rfl | rfl <;>
      (try simp only [one_mul,mul_one] at hn ⊢) <;>
      first | exact (hn rfl).elim | exact hCQ | exact hCR | exact hCQR
  by_cases hBA : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) A
  · by_cases hBB : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2 hR2 hQR) B
    · obtain ⟨hAQ,hAR⟩ := even_squared_board_forces_opposite_odd_pure_zeros
        hQ hR hQ2 hR2 hQR A B h hBB
      obtain ⟨hBQ,hBR⟩ := even_squared_board_forces_opposite_odd_pure_zeros
        hQ hR hQ2 hR2 hQR B A (isSpectrum_swap h) hBA
      obtain ⟨hAQR,hBQR⟩ := even_squared_odd_divisor_two_boards_force_both_QR_zeros
        hQ hR hQ2 hR2 hQR A B h hs hTA hTB hBA hBB
      exact ⟨bothLow A hs hAQ hAR hAQR,bothLow B (h.1.trans hs) hBQ hBR hBQR⟩
    · exact (go B A (isSpectrum_swap h) (h.1.trans hs)
        (even_square_odd_divisor_no_genuine_board_is_periodic hQ hR hQ2 hR2 hQR A B h hs hTB hBB)).symm
  · exact go A B h hs (even_square_odd_divisor_no_genuine_board_is_periodic
      hQ hR hQ2 hR2 hQR B A (isSpectrum_swap h) (h.1.trans hs) hTA hBA)

end FugledeP2Q2R
#print axioms FugledeP2Q2R.evenR_cyclotomic_dvd_residue_parity
#print axioms FugledeP2Q2R.evenR_prime_size_partner_low_digits
#print axioms FugledeP2Q2R.common_complement_prime_size_quarter_square
#print axioms FugledeP2Q2R.tiles_both_even_squared_odd_QR_of_R_period
#print axioms FugledeP2Q2R.prime_size_transversal_of_four_and_distinct_odd_singleton
#print axioms FugledeP2Q2R.common_complement_prime_size_four_and_distinct_odd_singleton
#print axioms FugledeP2Q2R.tiles_both_even_squared_odd_QR_of_Q_period
#print axioms FugledeP2Q2R.tiles_both_even_squared_odd_divisor_with_only_parity_lower
#print axioms FugledeP2Q2R.tiles_both_even_squared_odd_divisor_both_top_zero_unconditional
