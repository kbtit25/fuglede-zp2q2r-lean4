module

public import ComplementCriterion
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-! Dilating a tile by a prime not dividing its size preserves its
complement. This is the characteristic-prime argument in the subgroup
reduction for (T2). -/

@[expose] public section

open scoped BigOperators
open AddMonoidAlgebra

namespace FugledeP2Q2R

private noncomputable def groupMask {R G : Type*} [Semiring R]
    (A : Finset G) (f : G → G) : AddMonoidAlgebra R G :=
  ∑ a ∈ A, single (f a) 1

private theorem groupMask_mul_coeff {R G : Type*} [Semiring R] [AddCommGroup G]
    [DecidableEq G] (A B : Finset G) (f g : G → G) (x : G) :
    ((groupMask (R := R) A f) * (groupMask B g)).coeff x =
      (((A ×ˢ B).filter (fun t => f t.1 + g t.2 = x)).card : R) := by
  simp only [groupMask, Finset.sum_mul, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply,
    single_mul_single, mul_one, coeff_single, Finsupp.single_apply]
  rw [Finset.sum_comm, ← Finset.sum_product A B (fun u => if f u.1 + g u.2 = x then (1 : R) else 0), Finset.sum_boole]

private theorem allOnes_coeff {R G : Type*} [Semiring R] [Fintype G]
    [DecidableEq G] (x : G) :
    (groupMask (R := R) (Finset.univ : Finset G) id).coeff x = 1 := by
  classical
  simp only [groupMask, coeff_sum, Finsupp.finsetSum_apply, id_eq, coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
  · intro b _ hb
    simp [hb]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem groupMask_mul_const_coeff {R G : Type*} [CommSemiring R]
    [AddCommGroup G] (A : Finset G) (D : AddMonoidAlgebra R G)
    (c : R) (hc : ∀ x, D.coeff x = c) (x : G) :
    ((groupMask (R := R) A id) * D).coeff x = (A.card : R) * c := by
  simp only [groupMask, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single_mul_apply, hc, one_mul, Finset.sum_const, nsmul_eq_mul]

theorem dilate_tile_by_prime_coprime_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) {p : ℕ} (hp : Nat.Prime p)
    (ha : ¬ p ∣ A.card)
    (h : ∀ x : G, ∃! s : G × G, s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = x) :
    Set.InjOn (fun a : G => p • a) (↑A : Set G) ∧
    ∀ x : G, ∃! s : G × G,
      s.1 ∈ A.image (fun a => p • a) ∧ s.2 ∈ B ∧ s.1 + s.2 = x := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let f : ZMod p →+* AddMonoidAlgebra (ZMod p) G := AddMonoidAlgebra.singleZeroRingHom
  let : CharP (AddMonoidAlgebra (ZMod p) G) p := charP_of_injective_ringHom (f := f) (by
    intro x y hxy
    have hh := congrArg (fun z : AddMonoidAlgebra (ZMod p) G => z.coeff 0) hxy
    simpa [f] using hh) p
  let U := groupMask (R := ZMod p) A id
  let V := groupMask (R := ZMod p) B id
  let E := groupMask (R := ZMod p) (Finset.univ : Finset G) id
  have hUV : U * V = E := by
    apply AddMonoidAlgebra.ext
    ext x
    change (U * V).coeff x = E.coeff x
    rw [allOnes_coeff x, groupMask_mul_coeff]
    have hone : ((A ×ˢ B).filter (fun s => id s.1 + id s.2 = x)).card = 1 := by
      apply Finset.card_eq_one_iff_existsUnique.mpr
      simp only [Finset.mem_filter, Finset.mem_product, id_eq, and_assoc]
      exact h x
    rw [hone, Nat.cast_one]
  have hpow (k : ℕ) (x : G) : (U ^ k * E).coeff x = (A.card : ZMod p) ^ k := by
    induction k generalizing x with
    | zero => simp only [pow_zero, one_mul, E, allOnes_coeff]
    | succ k ih =>
      rw [pow_succ', mul_assoc, groupMask_mul_const_coeff A _ _ ih, pow_succ']
  have hU : U ^ p = groupMask (R := ZMod p) A (fun a => p • a) := by
    simp only [U, groupMask, id_eq]
    rw [sum_pow_char p]
    simp only [single_pow, one_pow]
  have hpd : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have haux : U ^ p = U ^ (p - 1) * U :=
    (congrArg (fun k : ℕ => U ^ k) hpd.symm).trans (pow_succ U (p - 1))
  have hfermat : (A.card : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (fun h => ha ((ZMod.natCast_eq_zero_iff A.card p).mp h))
  have hall (x : G) : (groupMask (R := ZMod p) A (fun a => p • a) * V).coeff x = 1 := by
    rw [← hU, haux, mul_assoc, hUV, hpow, hfermat]
  let F : ↥A × ↥B → G := fun u => p • u.1.val + u.2.val
  have hs : Function.Surjective F := by
    intro x
    have hpos : ((A ×ˢ B).filter (fun u => p • u.1 + u.2 = x)).Nonempty := by
      apply Finset.card_pos.mp
      have hcount := hall x
      rw [groupMask_mul_coeff] at hcount
      change (↑((A ×ˢ B).filter (fun u => p • u.1 + u.2 = x)).card : ZMod p) = 1 at hcount
      by_contra! hzero
      have he : ((A ×ˢ B).filter (fun u => p • u.1 + u.2 = x)).card = 0 := by omega
      rw [he, Nat.cast_zero] at hcount
      exact zero_ne_one hcount
    obtain ⟨u, hu⟩ := hpos
    obtain ⟨huAB, hsum⟩ := Finset.mem_filter.mp hu
    obtain ⟨huA, huB⟩ := Finset.mem_product.mp huAB
    exact ⟨(⟨u.1, huA⟩, ⟨u.2, huB⟩), hsum⟩
  have hb : Function.Bijective F := (Fintype.bijective_iff_surjective_and_card F).mpr
    ⟨hs, by simpa using card_mul_of_unique_add A B h⟩
  have hBn : B.Nonempty := by
    obtain ⟨u, hu, _⟩ := h 0
    exact ⟨u.2, hu.2.1⟩
  refine ⟨?_, ?_⟩
  · intro a hA a' hA' he
    change p • a = p • a' at he
    obtain ⟨b, hbmem⟩ := hBn
    have eq := hb.1 (a₁ := (⟨a, hA⟩, ⟨b, hbmem⟩)) (a₂ := (⟨a', hA'⟩, ⟨b, hbmem⟩))
      (by change p • a + b = p • a' + b; rw [he])
    exact congrArg (fun u : ↥A × ↥B => u.1.val) eq
  · intro x
    obtain ⟨⟨a, b⟩, hx⟩ := hs x
    refine ⟨(p • a.val, b.val), ⟨Finset.mem_image_of_mem _ a.property, b.property, hx⟩, ?_⟩
    intro ab hab
    obtain ⟨a', ha', haeq⟩ := Finset.mem_image.mp hab.1
    have hfx : F (⟨a', ha'⟩, ⟨ab.2, hab.2.1⟩) = F (a, b) := by
      rw [hx]
      change p • a' + ab.2 = x
      rw [haeq, hab.2.2]
    have eq := hb.1 hfx
    exact Prod.ext (haeq.symm.trans (congrArg (fun u : ↥A × ↥B => p • u.1.val) eq))
      (congrArg (fun u : ↥A × ↥B => u.2.val) eq)

/-- Dilating by a positive integer coprime to the tile size preserves the
same tiling partner. This is the multiplier step used for the bounded
two-square subgroup argument. -/
theorem dilate_tile_by_coprime_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) {k : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime k A.card)
    (h : ∀ x : G, ∃! s : G × G, s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = x) :
    Set.InjOn (fun a : G => k • a) (↑A : Set G) ∧
    ∀ x : G, ∃! s : G × G,
      s.1 ∈ A.image (fun a => k • a) ∧ s.2 ∈ B ∧ s.1 + s.2 = x := by
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hone : k = 1
    · subst k
      simp only [one_nsmul, Finset.image_id']
      exact ⟨fun _ _ _ _ e => e, h⟩
    · obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hone
      obtain ⟨m, hm⟩ := hld
      have hlk : l ∣ k := ⟨m,hm⟩
      have hmk : m ∣ k := ⟨l,by simpa only [mul_comm m l] using hm⟩
      have hlc : Nat.Coprime l A.card := hcop.coprime_dvd_left hlk
      have hln : ¬ l ∣ A.card := by
        intro hd
        exact hl.not_dvd_one (hlc.dvd_of_dvd_mul_right (by simpa using hd : l ∣ 1 * A.card))
      obtain ⟨hli, hlt⟩ := dilate_tile_by_prime_coprime_card A B hl hln h
      let D := A.image fun a => l • a
      have hDc : D.card = A.card := Finset.card_image_of_injOn hli
      have hmp : 0 < m := Nat.pos_of_ne_zero (fun e => by simp [e] at hm; omega)
      have hmlt : m < k := by
        rw [hm]
        have haux := Nat.mul_lt_mul_of_pos_right hl.one_lt hmp
        simpa only [one_mul] using haux
      have hmc : Nat.Coprime m D.card := by
        rw [hDc]
        exact hcop.coprime_dvd_left hmk
      obtain ⟨hmi, hmt⟩ := ih m hmlt D hmp hmc hlt
      have heq : (fun a : G => m • (l • a)) = fun a => k • a := by
        funext a
        rw [smul_smul, hm, mul_comm]
      refine ⟨?_, ?_⟩
      · exact heq ▸ Set.InjOn.comp hmi hli (by
          intro a ha
          exact Finset.mem_image_of_mem _ ha)
      · change ∀ x : G, ∃! s : G × G,
          s.1 ∈ (A.image (fun a => l • a)).image (fun a => m • a) ∧
            s.2 ∈ B ∧ s.1 + s.2 = x at hmt
        simp only [Finset.image_image, Function.comp_def, heq] at hmt
        exact hmt

/-- Two factors in a cyclic tiling cannot both have a unit difference. -/
theorem no_shared_unit_difference {n : ℕ} [NeZero n] (A B : Finset (ZMod n))
    (ht : ∀ x : ZMod n, ∃! s : ZMod n × ZMod n,
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = x)
    {a a' b b' : ZMod n} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (hu : IsUnit (a - a')) (hv : IsUnit (b' - b)) (hne : b ≠ b') : False := by
  classical
  let u := hv.unit * hu.unit⁻¹
  have hunit : (u : ZMod n) * (a - a') = b' - b := by
    rw [← hu.unit_spec, ← hv.unit_spec]
    simp [u, mul_assoc]
  let k := (u : ZMod n).val
  have hkcast : (k : ZMod n) = u := ZMod.natCast_zmod_val _
  have hk : 0 < k := Nat.pos_of_ne_zero (fun he => by
    rw [he, Nat.cast_zero] at hkcast
    rw [← hkcast, zero_mul] at hunit
    exact hne (sub_eq_zero.mp hunit.symm).symm)
  have hcards : A.card * B.card = n := by simpa using card_mul_of_unique_add A B ht
  have hcop : Nat.Coprime k A.card :=
    (ZMod.val_coe_unit_coprime u).coprime_dvd_right ⟨B.card,hcards.symm⟩
  obtain ⟨_,hkt⟩ := dilate_tile_by_coprime_card A B hk hcop ht
  have heq : k • a + b = k • a' + b' := by
    rw [nsmul_eq_mul, nsmul_eq_mul, hkcast]
    rw [mul_sub] at hunit
    exact (sub_eq_sub_iff_add_eq_add.mp hunit).trans (add_comm _ _)
  obtain ⟨c,_,hc⟩ := hkt (k • a + b)
  have e := (hc (k • a,b) ⟨Finset.mem_image_of_mem _ ha, hb, rfl⟩).trans
    (hc (k • a',b') ⟨Finset.mem_image_of_mem _ ha', hb', heq.symm⟩).symm
  exact hne (congrArg Prod.snd e)

/-- A set of pairs in which every two elements share a coordinate lies
entirely in one row or in one column. -/
theorem const_axis_of_pairwise_agree {X Y α : Type*} (S : Finset α)
    (f : α → X) (g : α → Y)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ∨ g a = g b) :
    (∀ a ∈ S, ∀ b ∈ S, f a = f b) ∨ (∀ a ∈ S, ∀ b ∈ S, g a = g b) := by
  classical
  by_cases hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b
  · exact Or.inl hf
  · push Not at hf
    obtain ⟨a,ha,b,hb,hab⟩ := hf
    have hg := (h a ha b hb).resolve_left hab
    have hglobal (c : α) (hc : c ∈ S) : g a = g c := by
      rcases h a ha c hc with he | he
      · have hfbc : f b ≠ f c := fun ee => hab (he.trans ee.symm)
        exact hg.trans ((h b hb c hc).resolve_left hfbc)
      · exact he
    exact Or.inr (fun c hc d hd => (hglobal c hc).symm.trans (hglobal d hd))

/-- In a cyclic tiling with two prime-power axes, at least one factor
is confined to a residue class modulo one of the two primes. -/
theorem tiling_const_prime_axis {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ha : 0 < a) (hb : 0 < b) (A B : Finset (ZMod (p^a*q^b)))
    (ht : ∀ x : ZMod (p^a*q^b), ∃! s : ZMod (p^a*q^b) × ZMod (p^a*q^b),
      s.1 ∈ A ∧ s.2 ∈ B ∧ s.1 + s.2 = x) :
    let f := ZMod.castHom ((dvd_pow_self p ha.ne').trans (Nat.dvd_mul_right _ _)) (ZMod p)
    let g := ZMod.castHom ((dvd_pow_self q hb.ne').trans (Nat.dvd_mul_left _ _)) (ZMod q)
    ((∀ x ∈ A, ∀ y ∈ A, f x = f y) ∨ (∀ x ∈ A, ∀ y ∈ A, g x = g y)) ∨
      ((∀ x ∈ B, ∀ y ∈ B, f x = f y) ∨ (∀ x ∈ B, ∀ y ∈ B, g x = g y)) := by
  classical
  intro f g
  let : NeZero (p^a*q^b) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have huv {x y : ZMod (p^a*q^b)} (hf : f x ≠ f y) (hg : g x ≠ g y) : IsUnit (x-y) := by
    let k := (x-y).val
    have hk : (k : ZMod (p^a*q^b)) = x-y := ZMod.natCast_zmod_val _
    have hpnc : ¬ p ∣ k := by
      intro h
      apply hf
      have he := congrArg f hk
      rw [map_natCast, map_sub, (ZMod.natCast_eq_zero_iff k p).mpr h] at he
      exact sub_eq_zero.mp he.symm
    have hqnc : ¬ q ∣ k := by
      intro h
      apply hg
      have he := congrArg g hk
      rw [map_natCast, map_sub, (ZMod.natCast_eq_zero_iff k q).mpr h] at he
      exact sub_eq_zero.mp he.symm
    rw [← hk, ZMod.isUnit_iff_coprime]
    exact ((hp.coprime_iff_not_dvd.mpr hpnc).symm.pow_right a).mul_right
      ((hq.coprime_iff_not_dvd.mpr hqnc).symm.pow_right b)
  by_cases hA : ∀ x ∈ A, ∀ y ∈ A, f x = f y ∨ g x = g y
  · exact Or.inl (const_axis_of_pairwise_agree A f g hA)
  · push Not at hA
    obtain ⟨x,hx,y,hy,hf,hg⟩ := hA
    apply Or.inr (const_axis_of_pairwise_agree B f g _)
    intro z hz w hw
    by_contra hn
    push Not at hn
    obtain ⟨hzf,hzg⟩ := hn
    exact no_shared_unit_difference A B ht hx hy hw hz
      (huv hf hg) (huv hzf hzg) (fun e => hzf (congrArg f e.symm))

end FugledeP2Q2R

#print axioms FugledeP2Q2R.dilate_tile_by_coprime_card

#print axioms FugledeP2Q2R.no_shared_unit_difference
#print axioms FugledeP2Q2R.const_axis_of_pairwise_agree

#print axioms FugledeP2Q2R.tiling_const_prime_axis
