module

public import LoneTopCenter
import all LoneTopCenter
public import LowDigitTiling
public import BalancedGridEnumeration
public import BalancedGridMass
public import OddBalancedLargestSingletonZeroSide
import all OddBalancedLargestSingletonZeroSide

/-! Sharp two-row capacity and the balanced largest-singleton center. -/

public section
open Polynomial Fuglede.Zp2q2r
open scoped BigOperators
namespace FugledeP2Q2R

private theorem card_le_fintype_of_injOn {D U : Type*} [Fintype U] (T : Finset D)
    (p : D → U) (ht : Set.InjOn p (↑T : Set D)) : T.card ≤ Fintype.card U := by
  classical
  rw [← Finset.card_image_of_injOn ht]
  exact Finset.card_le_univ _

/-- A two-row grid with singleton layers and no pair differing in all
coordinates has mass at most (columns) × (layers), provided both sets
have at least two elements. -/
theorem card_le_of_cross_compatible_two_row_grid {D J K : Type*}
    [Fintype J] [Fintype K] (S : Finset D)
    (f : D → Fin 2) (g : D → J) (k : D → K)
    (hJ : 2 ≤ Fintype.card J) (hK : 2 ≤ Fintype.card K)
    (hi : Set.InjOn (fun a => (f a,g a,k a)) (↑S : Set D))
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ∨ g a = g b ∨ k a = k b) :
    S.card ≤ Fintype.card K * Fintype.card J := by
  classical
  let Q := Fintype.card J
  let R := Fintype.card K
  change S.card ≤ R*Q
  by_cases hheavy : ∃ a ∈ S, ∃ b ∈ S, f a = f b ∧ k a = k b ∧ g a ≠ g b
  · obtain ⟨a,ha,b,hbS,habF,habK,habG⟩ := hheavy
    let U := S.filter (fun x => k x = k a)
    let V := S.filter (fun x => k x ≠ k a)
    have hvrow (x : D) (hx : x ∈ V) : f x = f a := by
      obtain ⟨hxS,hxK⟩ := Finset.mem_filter.mp hx
      by_contra hxF
      have hxbF : f x ≠ f b := fun hh => hxF (hh.trans habF.symm)
      have hxbK : k x ≠ k b := fun hh => hxK (hh.trans habK.symm)
      have hgA := ((h x hxS a ha).resolve_left hxF).resolve_right hxK
      have hgB := ((h x hxS b hbS).resolve_left hxbF).resolve_right hxbK
      exact habG (hgA.symm.trans hgB)
    have hsum : U.card + V.card = S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by
        intro x hxu hxv; exact (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2))]
      congr 1
      ext x
      simp only [U,V,Finset.mem_union,Finset.mem_filter]
      by_cases hx : k x = k a <;> simp [hx]
    let U₁ := U.filter (fun x => f x = f a)
    let U₂ := U.filter (fun x => f x ≠ f a)
    have hUsum : U₁.card + U₂.card = U.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by
        intro x hx1 hx2; exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2))]
      congr 1
      ext x
      simp only [U₁,U₂,Finset.mem_union,Finset.mem_filter]
      by_cases hx : f x = f a <;> simp [hx]
    have hUcap : U.card ≤ 2*Q := by
      have hi' : Set.InjOn (fun a => (f a,g a)) (↑U : Set D) := by
        intro x hx y hy he
        obtain ⟨hxS,hxK⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyS,hyK⟩ := Finset.mem_filter.mp hy
        exact hi hxS hyS (Prod.ext (congrArg (fun z : Fin 2 × J => z.1) he)
          (Prod.ext (congrArg (fun z : Fin 2 × J => z.2) he) (hxK.trans hyK.symm)))
      simpa only [Fintype.card_prod,Fintype.card_fin,Q] using card_le_fintype_of_injOn _ _ hi'
    by_cases h₂ : U₂.Nonempty
    · obtain ⟨c,hc⟩ := h₂
      obtain ⟨hcU,hcF⟩ := Finset.mem_filter.mp hc
      obtain ⟨hcS,hcK⟩ := Finset.mem_filter.mp hcU
      have hvcol (x : D) (hx : x ∈ V) : g x = g c := by
        obtain ⟨hxS,hxK⟩ := Finset.mem_filter.mp hx
        exact ((h x hxS c hcS).resolve_left
          (fun hh => hcF (hh.symm.trans (hvrow x hx)))).resolve_right
          (fun hh => hxK (hh.trans hcK))
      by_cases h₂cap : U₂.card ≤ 1
      · have hU₁cap : U₁.card ≤ Q := by
          apply card_le_fintype_of_injOn U₁ g
          intro x hx y hy he
          obtain ⟨hxU,hxF⟩ := Finset.mem_filter.mp hx
          obtain ⟨hyU,hyF⟩ := Finset.mem_filter.mp hy
          obtain ⟨hxS,hxK⟩ := Finset.mem_filter.mp hxU
          obtain ⟨hyS,hyK⟩ := Finset.mem_filter.mp hyU
          exact hi hxS hyS (Prod.ext (hxF.trans hyF.symm) (Prod.ext he (hxK.trans hyK.symm)))
        have hVcap : V.card ≤ R-1 := by
          have hi' : Set.InjOn k (↑V : Set D) := by
            intro x hx y hy he
            exact hi (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
              (Prod.ext ((hvrow x hx).trans (hvrow y hy).symm)
                (Prod.ext ((hvcol x hx).trans (hvcol y hy).symm) he))
          rw [← Finset.card_image_of_injOn hi']
          have H : V.image k ⊆ (Finset.univ : Finset K).erase (k a) := by
            intro z hz
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2,Finset.mem_univ _⟩
          simpa only [Finset.card_erase_of_mem (Finset.mem_univ (k a)),Finset.card_univ,R] using
            Finset.card_le_card H
        have hprod : Q+R ≤ R*Q := by
          have h1 : 1 ≤ Q-1 := by omega
          have h2 : Q-1 ≤ (R-1)*(Q-1) := by
            simpa only [one_mul] using Nat.mul_le_mul_right (Q-1) (show 1 ≤ R-1 by omega)
          have hh : R*Q = (R-1)*(Q-1)+Q+R-1 := by
            have hh1 : R = R-1+1 := by omega
            have hh2 : Q = Q-1+1 := by omega
            rw [show R*Q = (R-1+1)*(Q-1+1) from congrArg₂ (· * ·) hh1 hh2]
            rw [Nat.mul_add,Nat.add_mul,mul_one,one_mul]
            omega
          omega
        omega
      · have hVempty : V = ∅ := by
          by_contra he
          obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
          apply h₂cap
          apply Finset.card_le_one.mpr
          intro c' hc' d' hd'
          have hsame (z : D) (hz : z ∈ U₂) : g z = g x := by
            obtain ⟨hzU,hzF⟩ := Finset.mem_filter.mp hz
            obtain ⟨hzS,hzK⟩ := Finset.mem_filter.mp hzU
            exact ((h z hzS x (Finset.mem_filter.mp hx).1).resolve_left
              (fun heq => hzF (heq.trans (hvrow x hx)))).resolve_right
              (fun heq => (Finset.mem_filter.mp hx).2 (heq.symm.trans hzK))
          obtain ⟨hc'U,hc'F⟩ := Finset.mem_filter.mp hc'
          obtain ⟨hd'U,hd'F⟩ := Finset.mem_filter.mp hd'
          obtain ⟨hc'S,hc'K⟩ := Finset.mem_filter.mp hc'U
          obtain ⟨hd'S,hd'K⟩ := Finset.mem_filter.mp hd'U
          have hsameF : f c' = f d' :=
            (show ∀ a b c : Fin 2, a ≠ c → b ≠ c → a=b by decide) _ _ _ hc'F hd'F
          exact hi hc'S hd'S (Prod.ext hsameF
            (Prod.ext ((hsame c' hc').trans (hsame d' hd').symm) (hc'K.trans hd'K.symm)))
        rw [hVempty,Finset.card_empty,add_zero] at hsum
        exact hsum ▸ hUcap.trans (Nat.mul_le_mul_right Q hK)
    · have hall (x : D) (hx : x ∈ S) : f x = f a := by
        by_cases hkx : k x = k a
        · by_contra hf
          exact h₂ ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hkx⟩,hf⟩⟩
        · exact hvrow x (Finset.mem_filter.mpr ⟨hx,hkx⟩)
      have hi' : Set.InjOn (fun x => (k x,g x)) (↑S : Set D) := by
        intro x hx y hy he
        exact hi hx hy (Prod.ext ((hall x hx).trans (hall y hy).symm)
          (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)))
      simpa only [Fintype.card_prod,R,Q] using card_le_fintype_of_injOn _ _ hi'
  · have hcap (z : K) : (S.filter (fun x => k x = z)).card ≤ 2 := by
      have hi' : Set.InjOn f (↑(S.filter (fun x => k x = z)) : Set D) := by
        intro a ha b hb hf
        obtain ⟨haS,haK⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbS,hbK⟩ := Finset.mem_filter.mp hb
        have hk := haK.trans hbK.symm
        have hg : g a = g b := by
          by_contra hn
          exact hheavy ⟨a,haS,b,hbS,hf,hk,hn⟩
        exact hi haS hbS (Prod.ext hf (Prod.ext hg hk))
      simpa only [Fintype.card_fin] using card_le_fintype_of_injOn _ f hi'
    calc
      S.card = ∑ z : K,(S.filter (fun x => k x = z)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _ : K,2 := Finset.sum_le_sum (fun z _ => hcap z)
      _ = R*2 := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,R]; rfl
      _ ≤ R*Q := Nat.mul_le_mul_left R hJ

/-- For two high digits in the squared-two direction, an actual large
center forces all four mixed low cyclotomic zeros by the sharp grid cap. -/
theorem even_squared_cross_center_forces_mixed_low_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP2 : P = 2) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (c : ZMod P × ZMod Q × ZMod R)
    (hmass : (R - 2) * (P * Q) ≤ (crossCenterColumn B c).card) :
    (cyclotomic (P * Q) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (Q * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial A) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let : NeZero (P * P) := ⟨mul_ne_zero hP.ne_zero hP.ne_zero⟩
  let : NeZero (Q * Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  have hPR := hPQ.trans hQR
  let e := centerCRT hP hQ hR hPQ.ne hPR.ne hQR.ne
  let dP := fun x => cyclicDigits P P (e x).1.1
  let dQ := fun x => cyclicDigits Q Q (e x).1.2
  let S := crossCenterColumn B c
  let f := fun x => (dP x).2
  let g := fun x => (dQ x).2
  let k := fun x => (e x).2
  have hlow (x : ZMod (P ^ 2 * Q ^ 2 * R)) :
      lowTriple P Q R x = ((dP x).1,(dQ x).1,k x) :=
    lowTriple_eq_CRT hP hQ hR hPQ.ne hPR.ne hQR.ne x
  have hS x (hx : x ∈ S) : x ∈ B ∧ (dP x).1 = c.1 ∧ (dQ x).1 = c.2.1 := by
    have he := Finset.mem_filter.mp hx
    rwa [hlow] at he
  have hi : Set.InjOn (fun x => (f x,g x,k x)) (↑S : Set _) := by
    intro x hx y hy he
    have hx' := hS x (Finset.mem_coe.mp hx)
    have hy' := hS y (Finset.mem_coe.mp hy)
    apply e.injective
    have hf : f x = f y := congrArg (fun z : Fin P × Fin Q × ZMod R => z.1) he
    have hg : g x = g y := congrArg (fun z : Fin P × Fin Q × ZMod R => z.2.1) he
    have hk : k x = k y := congrArg (fun z : Fin P × Fin Q × ZMod R => z.2.2) he
    exact Prod.ext (Prod.ext ((cyclicDigits P P).injective (Prod.ext (hx'.2.1.trans hy'.2.1.symm) hf))
      ((cyclicDigits Q Q).injective (Prod.ext (hx'.2.2.trans hy'.2.2.symm) hg))) hk
  have ⟨hix,hiy⟩ := two_eq_flip_inj S f g k hi
  have hord x y (hx : x ∈ S) (hy : y ∈ S) :
      addOrderOf (x - y) = Nat.lcm (Nat.lcm (if f x = f y then 1 else P)
        (if g x = g y then 1 else Q)) (if k x = k y then 1 else R) := by
    have hx' := hS x hx
    have hy' := hS y hy
    have hxp : (dP x).1 = (dP y).1 := hx'.2.1.trans hy'.2.1.symm
    have hyq : (dQ x).1 = (dQ y).1 := hx'.2.2.trans hy'.2.2.symm
    have hp' : addOrderOf ((e x).1.1 - (e y).1.1) = (if f x = f y then 1 else P) := by
      rw [primeSquare_order_of_digits hP]
      change (if (e x).1.1 = (e y).1.1 then 1 else if (dP x).1 = (dP y).1 then P else P ^ 2) = _
      rw [ite_eq_left hxp]
      by_cases hh : f x = f y
      · rw [ite_eq_left hh, ite_eq_left ((cyclicDigits P P).injective (Prod.ext hxp hh))]
      · have hh' : (e x).1.1 ≠ (e y).1.1 := fun he => hh (congrArg (fun a => (cyclicDigits P P a).2) he)
        rw [ite_eq_right hh, ite_eq_right hh']
    have hq' : addOrderOf ((e x).1.2 - (e y).1.2) = (if g x = g y then 1 else Q) := by
      rw [primeSquare_order_of_digits hQ]
      change (if (e x).1.2 = (e y).1.2 then 1 else if (dQ x).1 = (dQ y).1 then Q else Q ^ 2) = _
      rw [ite_eq_left hyq]
      by_cases hh : g x = g y
      · rw [ite_eq_left hh, ite_eq_left ((cyclicDigits Q Q).injective (Prod.ext hyq hh))]
      · have hh' : (e x).1.2 ≠ (e y).1.2 := fun he => hh (congrArg (fun a => (cyclicDigits Q Q a).2) he)
        rw [ite_eq_right hh, ite_eq_right hh']
    have hr' : addOrderOf ((e x).2 - (e y).2) = (if k x = k y then 1 else R) := by
      by_cases hh : k x = k y
      · change addOrderOf (k x - k y) = _
        rw [hh, sub_self, addOrderOf_zero, ite_eq_left rfl]
      · exact (prime_order_of_neq hR hh).trans (ite_eq_right hh).symm
    have hd := order_diff_centerCRT hP hQ hR hPQ.ne hPR.ne hQR.ne x y
    change addOrderOf (x - y) = Nat.lcm
      (Nat.lcm (addOrderOf ((e x).1.1 - (e y).1.1)) (addOrderOf ((e x).1.2 - (e y).1.2)))
      (addOrderOf ((e x).2 - (e y).2)) at hd
    rw [hp',hq',hr'] at hd
    exact hd
  have hsize : R * Q < S.card := by
    have hlt : R < (R - 2) * P := by
      have h4 : R ≠ 4 := fun hr4 => (by decide : ¬Nat.Prime 4) (hr4 ▸ hR)
      have hR5 : 5 ≤ R := by omega
      rw [hP2,Nat.mul_two]
      omega
    have hlt' := Nat.mul_lt_mul_of_pos_right hlt hQ.pos
    rw [mul_assoc] at hlt'
    exact hlt'.trans_le hmass
  have hsize' : P * R < S.card := by
    have hh := Nat.mul_le_mul_left R hPQ.le
    rw [mul_comm R P] at hh
    exact hh.trans_lt hsize
  have hget {x y : ZMod (P ^ 2 * Q ^ 2 * R)} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
      {d : ℕ} (ho : addOrderOf (x - y) = d) : cyclotomic d ℤ ∣ maskPolynomial A := by
    simpa only [ho] using isSpectrum_difference_forces_cyclotomic A B h
      x (hS x hx).1 y (hS y hy).1 hne
  have hPQ' := (Nat.coprime_primes hP hQ).mpr hPQ.ne
  have hPR' := (Nat.coprime_primes hP hR).mpr hPR.ne
  have hQR' := (Nat.coprime_primes hQ hR).mpr hQR.ne
  refine ⟨?_,?_,?_,?_⟩
  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) (he : k x = k y) :
        f x = f y ∨ g x = g y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg f hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2, ite_eq_left he,
        Nat.lcm_one_right, hPQ'.lcm_eq_mul] using hord x y hx hy
    have hh := card_le_of_intersecting_grid_fibers S f g k hi hno
    rw [Fintype.card_fin,Fintype.card_fin,ZMod.card,max_eq_right hPQ.le] at hh
    omega
  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) (he : g x = g y) :
        f x = f y ∨ k x = k y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg f hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2, ite_eq_left he,
        Nat.lcm_one_right, hPR'.lcm_eq_mul] using hord x y hx hy
    have hh := card_le_of_intersecting_grid_fibers S f k g hix hno
    rw [Fintype.card_fin,Fintype.card_fin,ZMod.card,max_eq_right hPR.le,mul_comm Q R] at hh
    omega
  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) (he : f x = f y) :
        g x = g y ∨ k x = k y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg g hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2, ite_eq_left he,
        Nat.lcm_one_left, hQR'.lcm_eq_mul] using hord x y hx hy
    have hh := card_le_of_intersecting_grid_fibers S g k f hiy hno
    rw [Fintype.card_fin,Fintype.card_fin,ZMod.card,max_eq_right hQR.le] at hh
    omega

  · by_contra hm
    have hno x (hx : x ∈ S) y (hy : y ∈ S) :
        f x = f y ∨ g x = g y ∨ k x = k y := by
      by_contra! hn
      have hne : x ≠ y := fun hz => hn.1 (congrArg f hz)
      apply hm (hget hx hy hne ?_)
      simpa only [ite_eq_right hn.1, ite_eq_right hn.2.1, ite_eq_right hn.2.2,
        hPQ'.lcm_eq_mul, (hPR'.mul_left hQR').lcm_eq_mul] using hord x y hx hy
    subst P
    have hh := card_le_of_cross_compatible_two_row_grid S f g k
      (by simpa only [Fintype.card_fin] using hQ.two_le)
      (by simpa only [ZMod.card] using hR.two_le) hi hno
    rw [Fintype.card_fin,ZMod.card] at hh
    exact hsize.not_ge hh

/-- For a squared-two coordinate and largest singleton at balanced size with missing primitive order in
`A`, the no-plane hypothesis and the balanced size derive the cross
shape of `B` and all four mixed low zeros of `A`. -/
theorem balanced_even_squared_largest_singleton_missing_top_forces_mixed_low_modes {P Q R : ℕ}
    [NeZero (P ^ 2 * Q ^ 2 * R)] (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP2 : P = 2) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P ^ 2 * Q ^ 2 * R))) (h : IsSpectrum _ A B)
    (hcard : A.card = P * Q * R)
    (hlP : cyclotomic P ℤ ∣ maskPolynomial A)
    (hlQ : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P ^ 2 * Q ^ 2 * R) ℤ ∣ maskPolynomial A)
    (hplane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) :
    IsType1Cross (lowTriple P Q R '' (↑B : Set _)) ∧
    (cyclotomic (P * Q) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (Q * R) ℤ ∣ maskPolynomial A) ∧
    (cyclotomic (P * Q * R) ℤ ∣ maskPolynomial A) := by
  have hbcard : B.card = P * Q * R := h.1.trans hcard
  have hB : B.Nonempty := Finset.card_pos.mp (hbcard.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  have hgeom := (lowTriple_geometry_of_missing_top hP hQ hR A B h hTop hB).resolve_left
    (fun hh => hh hplane)
  have hcross : IsType1Cross (lowTriple P Q R '' (↑B : Set _)) := by
    apply hgeom.resolve_right
    intro htet
    have hcap := card_le_four_lowTriple_fibers_of_tetrahedron hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne
      B htet
    have h4 : R ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hR)
    have hr' : 4 < R := by omega
    have hlo := Nat.mul_lt_mul_of_pos_right hr' (Nat.mul_pos hP.pos hQ.pos)
    rw [mul_comm R, ← hbcard] at hlo
    exact hlo.not_ge hcap
  obtain ⟨c,hc⟩ := hcross
  exact ⟨⟨c,hc⟩,even_squared_cross_center_forces_mixed_low_modes hP hQ hR hP2 hPQ hQR A B h c
    (spectral_cross_center_lower_bound hP hQ hR hPQ.ne (hPQ.trans hQR).ne hQR.ne
      A B h hcard hlP hlQ c (fun b hb => hc _ ⟨b,hb,rfl⟩))⟩


/-- The squared-two largest-singleton all-low branch is contradictory
outside proper cosets, without assuming the partner's singleton mode
or invoking a lower theorem. -/
theorem balanced_even_squared_largest_singleton_lone_top_all_low_zeros_impossible
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP2 : P = 2) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hNoPlane : NoCoordPlane (lowTriple P Q R '' (↑B : Set _))) : False := by
  classical
  let n := P^2*Q^2*R
  let m := P*Q*R
  let hm : m ∣ n := ⟨P*Q,by dsimp [m,n]; ring⟩
  let : NeZero m := ⟨(Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos).ne'⟩
  have hPR := (hPQ.trans hQR).ne
  obtain ⟨⟨c,hc⟩,hmPQ,hmPR,hmQR,hmN⟩ :=
    balanced_even_squared_largest_singleton_missing_top_forces_mixed_low_modes
      hP hQ hR hP2 hPQ hQR A B h hs hP0 hQ0 hTop hNoPlane
  have huniq := quotient_unique_of_full_vanishing hm A hs
    (all_divisor_modes_of_seven_low_modes hP hQ hR A hP0 hQ0 hR0 hmPQ hmPR hmQR hmN)
  by_cases hBR : cyclotomic R ℤ ∣ maskPolynomial B
  · obtain ⟨e,he⟩ := native_quotient_section_of_unique hm A huniq
    have hcPQ := (Nat.coprime_primes hP hQ).mpr hPQ.ne
    have hcPR := (Nat.coprime_primes hP hR).mpr hPR
    have hcQR := (Nat.coprime_primes hQ hR).mpr hQR.ne
    let el := (ZMod.chineseRemainder (hcPR.mul_left hcQR)).trans
      ((ZMod.chineseRemainder hcPQ).prodCongr (RingEquiv.refl (ZMod R)))
    let c' : (ZMod P × ZMod Q) × ZMod R := ((c.1,c.2.1),c.2.2)
    let u := (e (el.symm c')).val
    have hu' (a : ZMod n) :
        el (ZMod.castHom hm (ZMod m) a) =
          (((lowTriple P Q R a).1,(lowTriple P Q R a).2.1),(lowTriple P Q R a).2.2) := by
      rw [← ZMod.natCast_zmod_val a,map_natCast,map_natCast]
      simp only [lowTriple,map_natCast]
      rfl
    have hu : lowTriple P Q R u = c := by
      have hh := hu' u
      have hcast : ZMod.castHom hm (ZMod m) u = el.symm c' := he _
      rw [hcast,RingEquiv.apply_symm_apply] at hh
      exact Prod.ext (congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.1.1) hh.symm)
        (Prod.ext (congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.1.2) hh.symm)
          (congrArg (fun z : (ZMod P × ZMod Q) × ZMod R => z.2) hh.symm))
    have hcross b (hb : b ∈ B) := hc (lowTriple P Q R b) ⟨b,hb,rfl⟩
    obtain ⟨bp,hbp,hpd⟩ := (noPlane_iff_each_residue_not_constant B).mp hNoPlane |>.1 c.1
    obtain ⟨bq,hbq,hqd⟩ := (noPlane_iff_each_residue_not_constant B).mp hNoPlane |>.2.1 c.2.1
    have hpR := ((hcross bp hbp).resolve_left (fun h => hpd h.1)).resolve_left (fun h => hpd h.1) |>.2
    have hqR := ((hcross bq hbq).resolve_left (fun h => hqd h.2)).elim
      (fun h => h.2) (fun h => (hqd h.1).elim)
    have hper := R_period_of_full_noncentral_layers hP hQ hR hPQ.ne hPR hQR.ne A B h hm e he
      u bp bq hbp hbq (by rw [hu]; exact hpd) (by rw [hu]; exact hqd)
      (by rw [hu]; exact hpR) (by rw [hu]; exact hqR) (by
        intro b hbP hbQ hbR
        rw [hu] at hbP hbQ hbR
        exact balanced_cross_singleton_zero_fills_noncentral_layers hP hQ hR
          hPQ.ne hPR hQR.ne B (h.1.trans hs) hBR c hcross b hbP hbQ hbR)
    let t : ZMod n := (n/R : ℕ)
    have ht : addOrderOf t = R := addOrderOf_cast_cofactor (Nat.dvd_mul_left R (P^2*Q^2))
    have htn : t ≠ 0 := by
      intro hz
      rw [hz,addOrderOf_zero] at ht
      exact hR.ne_one ht.symm
    have ht0 : R • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ht])
    exact hTop (primitive_zero_of_nonzero_period A t htn (fun a ha => hper a ha t ht0))
  · have hB : B.Nonempty := Finset.card_pos.mp
      ((h.1.trans hs).symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
    obtain ⟨a,u,v,hu,hv,hmass⟩ := exists_balanced_canonical_grid_mass
      hP hQ hR hPQ.ne hPR hQR.ne A hm huniq 0 0
    exact incompatible_with_balanced_grid_mass hP hQ hR hPR hQR.ne
      A B h hB hTop hNoPlane hBR a u v hu hv hmass

/-- Bilateral tiling for the squared-two, largest singleton, balanced
lone-top configuration with three pure low zeros. -/
theorem tiles_both_even_squared_largest_singleton_lone_top_all_low_zeros
    {P Q R : ℕ} [NeZero (P^2*Q^2*R)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hR : Nat.Prime R)
    (hP2 : P = 2) (hPQ : P < Q) (hQR : Q < R)
    (A B : Finset (ZMod (P^2*Q^2*R))) (h : IsSpectrum _ A B)
    (hs : A.card = P*Q*R)
    (hP0 : cyclotomic P ℤ ∣ maskPolynomial A)
    (hQ0 : cyclotomic Q ℤ ∣ maskPolynomial A)
    (hR0 : cyclotomic R ℤ ∣ maskPolynomial A)
    (hTop : ¬ cyclotomic (P^2*Q^2*R) ℤ ∣ maskPolynomial A)
    (hlP : ∀ S : Finset (ZMod (P*Q^2*R)), S.Nonempty → Spectral _ S → Tiles _ S)
    (hlQ : ∀ S : Finset (ZMod (P^2*Q*R)), S.Nonempty → Spectral _ S → Tiles _ S)
    (hlR : ∀ S : Finset (ZMod (P^2*Q^2)), S.Nonempty → Spectral _ S → Tiles _ S) :
    Tiles _ A ∧ Tiles _ B := by
  classical
  have hA : A.Nonempty := Finset.card_pos.mp
    (hs.symm ▸ Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) hR.pos)
  refine tiles_both_of_one_low_plane hP hQ hR A B hA h ?_ hlP hlQ hlR
  exact balanced_even_squared_largest_singleton_lone_top_all_low_zeros_impossible
    hP hQ hR hP2 hPQ hQR A B h hs hP0 hQ0 hR0 hTop

end FugledeP2Q2R

#print axioms FugledeP2Q2R.card_le_of_cross_compatible_two_row_grid
#print axioms FugledeP2Q2R.even_squared_cross_center_forces_mixed_low_modes
#print axioms FugledeP2Q2R.balanced_even_squared_largest_singleton_missing_top_forces_mixed_low_modes
#print axioms FugledeP2Q2R.balanced_even_squared_largest_singleton_lone_top_all_low_zeros_impossible
#print axioms FugledeP2Q2R.tiles_both_even_squared_largest_singleton_lone_top_all_low_zeros
