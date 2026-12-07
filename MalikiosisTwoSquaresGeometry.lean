module

public import SingletonTwoPeriodicSplit
public import SpectralCellRectangles

/-! Primitive-frequency and cycle geometry in the cyclic two-square group.
The cycles are actual disjoint periodic parts of the original finite set. -/

public section

open Polynomial
open scoped ZMod

namespace FugledeP2Q2R

private theorem cast_zero_iff_dvd_val {n k : ℕ} [NeZero n] (hd : k ∣ n) (b : ZMod n) :
    ZMod.castHom hd (ZMod k) b = 0 ↔ k ∣ b.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val b,map_natCast,ZMod.natCast_eq_zero_iff]

private theorem two_square_primitive_order {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime) (b : ZMod (p^2*q^2))
    (hp' : ¬ p ∣ b.val) (hq' : ¬ q ∣ b.val) :
    addOrderOf b = p^2*q^2 := by
  have hc : (p^2*q^2).Coprime b.val :=
    ((hp.coprime_iff_not_dvd.mpr hp').pow_left 2).mul_left
      ((hq.coprime_iff_not_dvd.mpr hq').pow_left 2)
  conv_lhs => rw [← ZMod.natCast_zmod_val b]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne _),hc.gcd_eq_one,Nat.div_one]

/-- If one member has no primitive zero then the other is contained in a
coset of a prime-index subgroup (the row-or-column alternative). -/
theorem two_square_missing_top_forces_coset {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime)
    (A B : Finset (ZMod (p^2*q^2))) (h : IsSpectrum _ A B) (hB : B.Nonempty)
    (htop : ¬ cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial A)
    (hpD : p ∣ p^2*q^2) (hqD : q ∣ p^2*q^2) :
    (∃ a, ∀ b ∈ B, ZMod.castHom hpD (ZMod p) b = a) ∨
    (∃ a, ∀ b ∈ B, ZMod.castHom hqD (ZMod q) b = a) := by
  classical
  let f := ZMod.castHom hpD (ZMod p)
  let g := ZMod.castHom hqD (ZMod q)
  have hpair (b c : ZMod (p^2*q^2)) (hb : b ∈ B) (hc : c ∈ B) :
      f b = f c ∨ g b = g c := by
    by_contra! hh
    have hb' : ¬ p ∣ (b-c).val := by
      intro h
      exact hh.1 (sub_eq_zero.mp (by simpa only [f,map_sub] using (cast_zero_iff_dvd_val hpD _).mpr h))
    have hc' : ¬ q ∣ (b-c).val := by
      intro h
      exact hh.2 (sub_eq_zero.mp (by simpa only [g,map_sub] using (cast_zero_iff_dvd_val hqD _).mpr h))
    have hz := isSpectrum_difference_forces_cyclotomic A B h b hb c hc
      (fun he => hh.1 (congrArg f he))
    rw [two_square_primitive_order hp hq _ hb' hc'] at hz
    exact htop hz
  obtain ⟨b,hb⟩ := hB
  by_cases hrow : ∀ x ∈ B, f x = f b
  · exact Or.inl ⟨_,hrow⟩
  · push Not at hrow
    obtain ⟨c,hc,hne⟩ := hrow
    have he := (hpair c b hc hb).resolve_left hne
    right
    refine ⟨g b,fun x hx => ?_⟩
    rcases hpair x b hx hb with hf | hg
    · exact ((hpair x c hx hc).resolve_left (fun hh => hne (hh.symm.trans hf))).trans he
    · exact hg

private theorem annihilate_torsion_character {n k : ℕ} [NeZero n] (s b : ZMod n)
    (hs : k • s = 0) (hd : k ∣ b.val) : character n s b = 1 := by
  obtain ⟨j,hj⟩ := hd
  have he : (↑(k*j) : ZMod n) = b := by rw [← hj,ZMod.natCast_zmod_val]
  have hz : (k : ZMod n) * s = 0 := by simpa only [nsmul_eq_mul] using hs
  rw [character_eq_stdAddChar,← he,Nat.cast_mul,
    show s * ((k : ZMod n) * j) = ((k : ZMod n)*s)*j by ac_rfl,
    hz,zero_mul,AddChar.map_zero_eq_one]

private theorem two_square_primitive_rectangle {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime)
    (A : Finset (ZMod (p^2*q^2))) (hA : cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial A)
    (s t : ZMod (p^2*q^2)) (hs : p • s = 0) (ht : q • t = 0) :
    ∀ x, indicator A (x+s+t)+indicator A x = indicator A (x+s)+indicator A (x+t) := by
  apply rectangle_identity_of_separated_support
  intro b hb
  by_cases hp' : p ∣ b.val
  · exact Or.inl (annihilate_torsion_character s b hs hp')
  by_cases hq' : q ∣ b.val
  · exact Or.inr (annihilate_torsion_character t b ht hq')
  exfalso
  apply hb
  rw [dft_indicator]
  apply (spectral_sum_zero_iff_cyclotomic_order A (-b)).mpr
  simpa only [addOrderOf_neg,two_square_primitive_order hp hq b hp' hq'] using hA

private theorem two_square_cell_parallel {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime)
    (A : Finset (ZMod (p^2*q^2))) (hA : cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial A)
    (x : ZMod (p^2*q^2)) (u : ZMod p → ZMod (p^2*q^2)) (v : ZMod q → ZMod (p^2*q^2))
    (hu : ∀ i, p • u i = 0) (hv : ∀ j, q • v j = 0) :
    (∃ S : Set (ZMod p), ∀ i j, x+u i+v j ∈ A ↔ i ∈ S) ∨
    (∃ T : Set (ZMod q), ∀ i j, x+u i+v j ∈ A ↔ j ∈ T) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let f (i : ZMod p) (j : ZMod q) : ℕ := if x+u i+v j ∈ A then 1 else 0
  have hle (i : ZMod p) (j : ZMod q) : f i j ≤ 1 := by dsimp [f]; split <;> omega
  have hr (i i' : ZMod p) (j j' : ZMod q) :
      f i j+f i' j'=f i j'+f i' j := by
    have hs : p • (u i-u i') = 0 := by rw [nsmul_sub,hu,hu,sub_self]
    have ht : q • (v j-v j') = 0 := by rw [nsmul_sub,hv,hv,sub_self]
    have hh := two_square_primitive_rectangle hp hq A hA _ _ hs ht (x+u i'+v j')
    rw [show x+u i'+v j'+(u i-u i')+(v j-v j')=x+u i+v j by abel,
      show x+u i'+v j'+(u i-u i')=x+u i+v j' by abel,
      show x+u i'+v j'+(v j-v j')=x+u i'+v j by abel] at hh
    exact_mod_cast (show (f i j : ℂ) + f i' j' = f i j' + f i' j by
      simpa only [f,indicator_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh)
  rcases binary_rectangle_decompose f hle hr with ⟨a,ha⟩ | ⟨b,hb⟩
  · left
    refine ⟨{i | a i=1},?_⟩
    intro i j
    have he := ha i j
    change (if x+u i+v j ∈ A then 1 else 0) = a i at he
    change _ ↔ a i=1
    by_cases h : x+u i+v j ∈ A
    · simp_all
    · simp_all; omega
  · right
    refine ⟨{j | b j=1},?_⟩
    intro i j
    have he := hb i j
    change (if x+u i+v j ∈ A then 1 else 0) = b j at he
    change _ ↔ b j=1
    by_cases h : x+u i+v j ∈ A
    · simp_all
    · simp_all; omega

/-- Primitive vanishing in the cyclic two-square group splits actual points
into disjoint unions of order-p and order-q cycles. -/
theorem two_square_actual_periodic_split {p q : ℕ} [NeZero (p^2*q^2)]
    (hp : p.Prime) (hq : q.Prime) (A : Finset (ZMod (p^2*q^2)))
    (hA : cyclotomic (p^2*q^2) ℤ ∣ maskPolynomial A) :
    ∃ Ap Aq : Finset (ZMod (p^2*q^2)),
      Disjoint Ap Aq ∧ Ap ∪ Aq = A ∧
      (∀ a ∈ Ap, ∀ s : ZMod (p^2*q^2), p • s = 0 → a+s ∈ Ap) ∧
      (∀ a ∈ Aq, ∀ s : ZMod (p^2*q^2), q • s = 0 → a+s ∈ Aq) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let n := p^2*q^2
  let dp : p ∣ n := (dvd_pow_self p (by decide)).trans (Nat.dvd_mul_right _ _)
  let dq : q ∣ n := (dvd_pow_self q (by decide)).trans (Nat.dvd_mul_left _ _)
  let u := singletonTwoAxis dp
  let v := singletonTwoAxis dq
  let Ap := singletonTwoFullLinePart p A
  let Aq := A \ Ap
  have hm (a : ZMod n) : a ∈ Ap ↔ a ∈ A ∧ ∀ s : ZMod n, p • s = 0 → a+s ∈ A :=
    mem_singletonTwoFullLinePart A a
  have hq (a : ZMod n) : a ∈ Aq ↔ a ∈ A ∧ a ∉ Ap := Finset.mem_sdiff
  have hu : u 0 = 0 := singletonTwoAxis_zero dp
  have hv : v 0 = 0 := singletonTwoAxis_zero dq
  refine ⟨Ap,Aq,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun b hb hq' => ((hq b).mp hq').2 hb)
  · ext b
    constructor
    · intro hb
      rcases Finset.mem_union.mp hb with hp' | hq'
      · exact ((hm b).mp hp').1
      · exact ((hq b).mp hq').1
    · intro hb
      by_cases hp' : b ∈ Ap
      · exact Finset.mem_union.mpr (.inl hp')
      · exact Finset.mem_union.mpr (.inr ((hq b).mpr ⟨hb,hp'⟩))
  · intro a ha s hs
    have hh := ((hm a).mp ha).2
    refine (hm _).mpr ⟨hh s hs,?_⟩
    intro t ht
    rw [add_assoc]
    exact hh _ (by rw [nsmul_add,hs,ht,add_zero])
  · intro a ha s hs
    obtain ⟨haA,haP⟩ := (hq a).mp ha
    obtain ⟨j,rfl⟩ := (singletonTwoAxis_range_iff dq s).mpr hs
    rcases two_square_cell_parallel hp ‹q.Prime› A hA a u v
      (singletonTwoAxis_nsmul dp) (singletonTwoAxis_nsmul dq) with ⟨X,hX⟩ | ⟨Y,hY⟩
    · have ha' : a+v j ∈ A := by
        have h0 : (0 : ZMod p) ∈ X := (hX 0 0).mp (by simpa only [hu,hv,add_zero] using haA)
        simpa only [hu,add_zero] using (hX 0 j).mpr h0
      refine (hq _).mpr ⟨ha',?_⟩
      intro hh
      apply haP
      refine (hm _).mpr ⟨haA,?_⟩
      intro t ht
      obtain ⟨i,rfl⟩ := (singletonTwoAxis_range_iff dp t).mpr ht
      have hz := ((hm _).mp hh).2 (u i) (singletonTwoAxis_nsmul dp i)
      have hi : i ∈ X := (hX i j).mp (by simpa only [add_right_comm] using hz)
      simpa only [hv,add_zero] using (hX i 0).mpr hi
    · exfalso
      apply haP
      refine (hm _).mpr ⟨haA,?_⟩
      intro t ht
      obtain ⟨i,rfl⟩ := (singletonTwoAxis_range_iff dp t).mpr ht
      have h0 : (0 : ZMod q) ∈ Y := (hY 0 0).mp (by simpa only [hu,hv,add_zero] using haA)
      simpa only [hv,add_zero] using (hY i 0).mpr h0

#print axioms two_square_missing_top_forces_coset
#print axioms two_square_actual_periodic_split

end FugledeP2Q2R
