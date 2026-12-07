module

public import SingletonTwoPeriodicSplit
public import RadialGridCardinality
public import PrimeEquidistribution

/-! Parity-slice surjectivity and the singleton-two top-nonzero branch. -/

public section
open scoped BigOperators ZMod
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

private theorem singleton_plane_dft_residue_counts {p k : ℕ} [NeZero p] [NeZero k] [NeZero (p * k)]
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

private theorem singleton_two_slice_residue_period {n s : ℕ}
    [NeZero n] [NeZero (2*s)] (hs : Nat.Prime s) (hs2 : s ≠ 2) (hd : 2*s ∣ n)
    (B : Finset (ZMod n)) (h₁ : cyclotomic s ℤ ∣ maskPolynomial B)
    (h₂ : cyclotomic (2*s) ℤ ∣ maskPolynomial B) :
    ∀ x y : ZMod (2*s), ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) x =
      ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) y →
        residueCount hd B x = residueCount hd B y := by
  classical
  obtain ⟨k,hk⟩ := hd
  subst n
  let : NeZero k := ⟨fun he => NeZero.ne (2*s*k) (by simp [he])⟩
  let F : ZMod (2*s) → ℂ := fun x => residueCount (Nat.dvd_mul_right (2*s) k) B x
  have hsupport (b : ZMod (2*s)) (hb : 𝓕 F b ≠ 0) : 2 • b = 0 := by
    have horder : addOrderOf b ∣ 2*s := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    by_contra hbad
    have hsD : s ∣ addOrderOf b := by
      by_contra hsN
      exact hbad ((hs.coprime_iff_not_dvd.mpr hsN).symm.dvd_of_dvd_mul_right horder)
    obtain ⟨j,hj⟩ := hsD
    have hjD : j ∣ 2 := by
      rw [hj, mul_comm 2 s] at horder
      exact (Nat.mul_dvd_mul_iff_left hs.pos).mp horder
    have hzero : cyclotomic (addOrderOf b) ℤ ∣ maskPolynomial B := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hjD with rfl | rfl
      · simpa [hj] using h₁
      · simpa [hj,mul_comm] using h₂
    apply hb
    change 𝓕 (fun x : ZMod (2*s) => (residueCount (Nat.dvd_mul_right (2*s) k) B x : ℂ)) b = 0
    rw [singleton_plane_dft_residue_counts]
    apply (spectral_sum_zero_iff_cyclotomic_order B _).mpr
    rw [scaledPoint_addOrder,addOrderOf_neg]
    exact hzero
  intro x y hxy
  let t := y-x
  have hker : ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) t = 0 := by
    change ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) (y-x) = 0
    rw [map_sub,hxy,sub_self]
  have ht : s • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (addOrderOf_dvd_right_factor_of_cast_eq_zero _ hker)
  have hper : ∀ z, F (z+t) = F z := by
    apply (periodic_iff_fourier_support F t).mpr
    intro b hb
    have h2b := hsupport b hb
    have hz (m : ℕ) (a c : ZMod (2*s)) (hc : m • c = 0) : m • (a*c) = 0 := by
      rw [nsmul_eq_mul] at hc ⊢
      rw [mul_left_comm,hc,mul_zero]
    have hb2 : addOrderOf (t*b) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hz 2 t b h2b)
    have hbs : addOrderOf (t*b) ∣ s := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by calc s • (t*b) = s • (b*t) := congrArg (fun x : ZMod (2*s) => s • x) (mul_comm _ _)
               _ = 0 := hz s b t ht)
    have hh := Nat.dvd_gcd hb2 hbs
    have hc := (Nat.coprime_primes Nat.prime_two hs).mpr
      hs2.symm
    rw [show Nat.gcd 2 s = 1 from hc] at hh
    have htb := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hh)
    rw [character_eq_stdAddChar,htb,AddChar.map_zero_eq_one]
  have he := hper x
  rw [show x+t = y by dsimp [t]; abel] at he
  exact Nat.cast_injective (R := ℂ) he.symm

/-- A prime mode and its parity-twist make every nonempty parity
slice hit every residue of that prime. -/
theorem singleton_two_prime_mode_surjective_in_parity {n s : ℕ}
    [NeZero n] (hs : Nat.Prime s) (hs2 : s ≠ 2) (hd : 2*s ∣ n)
    (B : Finset (ZMod n)) (h₁ : cyclotomic s ℤ ∣ maskPolynomial B)
    (h₂ : cyclotomic (2*s) ℤ ∣ maskPolynomial B)
    (b : ZMod n) (hb : b ∈ B) (i : ZMod s) :
    ∃ c ∈ B, ZMod.castHom (dvd_trans (Nat.dvd_mul_right 2 s) hd) (ZMod 2) c =
        ZMod.castHom (dvd_trans (Nat.dvd_mul_right 2 s) hd) (ZMod 2) b ∧
      ZMod.castHom (dvd_trans (Nat.dvd_mul_left s 2) hd) (ZMod s) c = i := by
  classical
  let : NeZero (2*s) := ⟨mul_ne_zero (by decide) hs.ne_zero⟩
  let f := ZMod.castHom hd (ZMod (2*s))
  let x := f b
  let g := ZMod.chineseRemainder ((Nat.coprime_primes Nat.prime_two hs).mpr hs2.symm)
  let y := g.symm ((g x).1,i)
  have hpar (d : ZMod (2*s)) :
      (g d).1 = ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) d := by
    rw [← ZMod.natCast_zmod_val d, map_natCast, map_natCast]
    rfl
  have hres (d : ZMod (2*s)) :
      (g d).2 = ZMod.castHom (Nat.dvd_mul_left s 2) (ZMod s) d := by
    rw [← ZMod.natCast_zmod_val d, map_natCast, map_natCast]
    rfl
  have hgy : g y = ((g x).1,i) := g.apply_symm_apply _
  have hxy : ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) x =
      ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) y := by
    rw [← hpar, ← hpar, hgy]
  have hx : 0 < residueCount hd B x :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  have hy : 0 < residueCount hd B y :=
    (singleton_two_slice_residue_period hs hs2 hd B h₁ h₂ x y hxy) ▸ hx
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hy
  obtain ⟨hcB,hcy⟩ := Finset.mem_filter.mp hc
  change f c = y at hcy
  refine ⟨c,hcB,?_,?_⟩
  · rw [← ZMod.castHom_comp (Nat.dvd_mul_right 2 s) hd]
    change ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) (f c) =
      ZMod.castHom (Nat.dvd_mul_right 2 s) (ZMod 2) x
    rw [hcy,← hxy]
  · rw [← ZMod.castHom_comp (Nat.dvd_mul_left s 2) hd]
    change ZMod.castHom (Nat.dvd_mul_left s 2) (ZMod s) (f c) = i
    rw [hcy,← hres,hgy]

/-- An abstract parity-section of a coordinate-compatible set that
covers at least three values of one prime coordinate in both parities
must be contained in a plane of the other coordinate. -/
theorem singleton_two_surjective_cross_forces_plane {X I J : Type*} [Fintype I]
    (hI : 2 < Fintype.card I) (S : Set X) (f : X → I) (g : X → J) (z : X → ZMod 2)
    (hS : ∀ a ∈ S, ∀ b ∈ S, z a ≠ z b → f a = f b ∨ g a = g b)
    (hs : ∀ a ∈ S, ∀ i, ∃ b ∈ S, z a = z b ∧ f b = i)
    (hn : ∀ a ∈ S, ∃ b ∈ S, z a ≠ z b) :
    ∀ a ∈ S, ∀ b ∈ S, g a = g b := by
  classical
  have havoid (i j : I) : ∃ k : I, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have hsub : (Finset.univ : Finset I) ⊆ {i,j} := by
      intro a _
      by_cases ha : a = i
      · simp [ha]
      · have h' := h a ha
        simp [h']
    have hb := Finset.card_le_card hsub
    simpa using (show Fintype.card I ≤ 2 from
      le_trans hb (by by_cases hh : i = j <;> simp [hh])) |>.not_gt hI
  have heq {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hz : z a = z b) : g a = g b := by
    obtain ⟨c,hc,hcz⟩ := hn a ha
    obtain ⟨k,hka,hkb⟩ := havoid (f a) (f b)
    obtain ⟨d,hd,hdz,hdk⟩ := hs c hc k
    have had := (hS a ha d hd (hcz.trans_eq hdz)).resolve_left
      (fun he => hka (hdk.symm.trans he.symm))
    have hbd := (hS b hb d hd (hz.symm.trans_ne (hcz.trans_eq hdz))).resolve_left
      (fun he => hkb (hdk.symm.trans he.symm))
    exact had.trans hbd.symm
  intro a ha b hb
  by_cases hz : z a = z b
  · exact heq ha hb hz
  · obtain ⟨k,hka,_⟩ := havoid (f a) (f a)
    obtain ⟨d,hd,hdz,hdk⟩ := hs b hb k
    exact ((hS a ha d hd (fun he => hz (he.trans hdz.symm))).resolve_left
      (fun he => hka (hdk.symm.trans he.symm))).trans (heq hd hb hdz.symm)

/-- For a nonplanar side opposite a nonvanishing primitive mode,
neither odd pure prime can vanish together with its parity twist. -/
theorem singleton_two_nonplanar_partner_forbids_prime_mode_pairs {P Q : ℕ}
    [NeZero (P^2*Q^2*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hTop : ¬ cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A)
    (hPlane : NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _))) :
    (¬ (cyclotomic P ℤ ∣ maskPolynomial B ∧ cyclotomic (2*P) ℤ ∣ maskPolynomial B)) ∧
    (¬ (cyclotomic Q ℤ ∣ maskPolynomial B ∧ cyclotomic (2*Q) ℤ ∣ maskPolynomial B)) := by
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let z := fun (b : ZMod (P^2*Q^2*2)) => (lowTriple P Q 2 b).2.2
  let f := fun (b : ZMod (P^2*Q^2*2)) => (lowTriple P Q 2 b).1
  let g := fun (b : ZMod (P^2*Q^2*2)) => (lowTriple P Q 2 b).2.1
  have hcross a (ha : a ∈ (B : Set _)) b (hb : b ∈ (B : Set _)) (hneq : z a ≠ z b) :
      f a = f b ∨ g a = g b := by
    rcases lowTriple_agree_of_missing_top hP hQ Nat.prime_two A B h hTop a ha b hb with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hneq h3).elim
  have hpar a (_ : a ∈ (B : Set _)) : ∃ b ∈ (B : Set _), z a ≠ z b := by
    obtain ⟨_,⟨b,hb,rfl⟩,hne⟩ := hPlane.2.2 (z a)
    exact ⟨b,hb,hne.symm⟩
  have hpD : 2*P ∣ P^2*Q^2*2 := by
    have he : P ∣ P^2*Q^2 := (dvd_pow_self _ (by decide)).trans (Nat.dvd_mul_right _ _)
    simpa only [mul_comm] using (Nat.mul_dvd_mul_right he 2)
  have hqD : 2*Q ∣ P^2*Q^2*2 := by
    have he : Q ∣ P^2*Q^2 := (dvd_pow_self _ (by decide)).trans (Nat.dvd_mul_left _ _)
    simpa only [mul_comm] using (Nat.mul_dvd_mul_right he 2)
  obtain ⟨_,⟨b,hb,rfl⟩,_⟩ := hPlane.2.2 0
  constructor
  · rintro ⟨h₁,h₂⟩
    have hs (a) (ha : a ∈ (B : Set _)) (i : ZMod P) :
        ∃ c ∈ (B : Set _), z a = z c ∧ f c = i := by
      obtain ⟨c,hc,hz,hi⟩ := singleton_two_prime_mode_surjective_in_parity hP hP2 hpD B h₁ h₂ a ha i
      exact ⟨c,hc,hz.symm,hi⟩
    have H := singleton_two_surjective_cross_forces_plane
      (show 2 < Fintype.card (ZMod P) by rw [ZMod.card]; exact lt_of_le_of_ne hP.two_le hP2.symm)
      (B : Set _) f g z hcross hs hpar
    obtain ⟨_,⟨c,hc,rfl⟩,hne⟩ := hPlane.2.1 (g b)
    exact hne (H c hc b hb)
  · rintro ⟨h₁,h₂⟩
    have hs (a) (ha : a ∈ (B : Set _)) (i : ZMod Q) :
        ∃ c ∈ (B : Set _), z a = z c ∧ g c = i := by
      obtain ⟨c,hc,hz,hi⟩ := singleton_two_prime_mode_surjective_in_parity hQ hQ2 hqD B h₁ h₂ a ha i
      exact ⟨c,hc,hz.symm,hi⟩
    have H := singleton_two_surjective_cross_forces_plane
      (show 2 < Fintype.card (ZMod Q) by rw [ZMod.card]; exact lt_of_le_of_ne hQ.two_le hQ2.symm)
      (B : Set _) g f z (fun a ha b hb hn => (hcross a ha b hb hn).symm) hs hpar
    obtain ⟨_,⟨c,hc,rfl⟩,hne⟩ := hPlane.1 (f b)
    exact hne (H c hc b hb)

private theorem singleton_two_line_unshifted_of_one {n s : ℕ} [NeZero n] [NeZero s]
    (hs : Nat.Prime s) (hs3 : 2 < s)
    (A B : Finset (ZMod n)) (h : IsSpectrum _ A B)
    (hf : ¬ (cyclotomic s ℤ ∣ maskPolynomial B ∧ cyclotomic (2*s) ℤ ∣ maskPolynomial B))
    (a w : ZMod n) (hw : addOrderOf w = 2)
    (u : ZMod s ↪ ZMod n) (hu : ∀ i, s • u i = 0)
    (hc : ∀ i, a + u i ∈ A ∨ a + u i + w ∈ A)
    (hfirst : ∃ i, a + u i ∈ A) : ∀ i, a + u i ∈ A := by
  classical
  let sw (k : ZMod 2) : ZMod n := if k = 0 then 0 else w
  let p (i : ZMod s) : ZMod 2 := if a + u i ∈ A then 0 else 1
  have hmem (i : ZMod s) : a + u i + sw (p i) ∈ A := by
    by_cases hh : a + u i ∈ A
    · simp [p, sw, hh]
    · have hh' := (hc i).resolve_left hh
      simpa [p, sw, hh] using hh'
  have hord {i j : ZMod s} (hij : i ≠ j) : addOrderOf (u i-u j) = s := by
    have h0 : s • (u i-u j) = 0 := by rw [nsmul_sub, hu, hu,sub_self]
    exact ((Nat.dvd_prime hs).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)).resolve_left
      (fun he => hij (u.injective (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp he))))
  have hforce {i j : ZMod s} {d : ℕ} (hd : d ≠ 1)
      (ho : addOrderOf (a + u i + sw (p i) - (a + u j + sw (p j))) = d) :
      cyclotomic d ℤ ∣ maskPolynomial B := by
    have hne : a + u i + sw (p i) ≠ a + u j + sw (p j) := by
      intro he
      rw [he,sub_self,addOrderOf_zero] at ho
      exact hd ho.symm
    simpa only [ho] using isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h)
      _ (hmem i) _ (hmem j) hne
  obtain ⟨i,j,hij,hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt p
    (by simpa only [ZMod.card] using hs3)
  have hB₁ : cyclotomic s ℤ ∣ maskPolynomial B := hforce (i := i) (j := j) hs.ne_one (by
    rw [hpij, show a + u i + sw (p j) - (a + u j + sw (p j)) = u i - u j by abel, hord hij])
  have hsame (i j : ZMod s) : p i = p j := by
    by_contra hpij'
    have hij' : i ≠ j := fun he => hpij' (congrArg p he)
    have hsw : addOrderOf (sw (p i) - sw (p j)) = 2 := by
      have hcases : (p i = 0 ∧ p j = 1) ∨ (p i = 1 ∧ p j = 0) :=
        (show ∀ a b : ZMod 2, a ≠ b → (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by decide) _ _ hpij'
      rcases hcases with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> simp [sw,hi,hj,hw,addOrderOf_neg]
    apply hf
    refine ⟨hB₁,hforce (i := i) (j := j) (by nlinarith [hs.two_le]) ?_⟩
    rw [show a + u i + sw (p i) - (a + u j + sw (p j)) =
      (u i - u j) + (sw (p i) - sw (p j)) by abel,
      (AddCommute.all _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime
        (by rw [hord hij',hsw]; exact (Nat.coprime_primes hs Nat.prime_two).mpr hs3.ne')]
    rw [hord hij',hsw,mul_comm]
  obtain ⟨j,hj⟩ := hfirst
  intro i
  have hpi : p i = 0 := (hsame i j).trans (by simp [p,hj])
  simpa [sw,hpi] using hmem i

private theorem singleton_two_primitive_zero_of_actual_rectangle {n : ℕ} [NeZero n]
    (A : Finset (ZMod n)) (s t : ZMod n) (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : ∀ x, indicator A (x+s+t) + indicator A x =
      indicator A (x+s) + indicator A (x+t)) :
    cyclotomic n ℤ ∣ maskPolynomial A := by
  let f := indicator A
  let g := (fun x => f (x+t)) - f
  have hper : ∀ x, g (x+s) = g x := by
    intro x
    change f (x+s+t) - f (x+s) = f (x+t) - f x
    linear_combination hr x
  have hx (o : ZMod n) (ho : o ≠ 0) : character n o (-1) ≠ 1 := by
    intro he
    rw [character_eq_stdAddChar] at he
    have hh := ZMod.injective_stdAddChar (he.trans (AddChar.map_zero_eq_one _).symm)
    exact ho (by simpa using hh)
  have hh : 𝓕 f (-1) = 0 := by
    by_contra hn
    have hg : 𝓕 g (-1) ≠ 0 := by
      change 𝓕 ((fun x => f (x+t)) - f) (-1) ≠ 0
      rw [map_sub,Pi.sub_apply,dft_translate,← sub_one_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (hx t ht)) hn
    exact hx s hs ((periodic_iff_fourier_support g s).mp hper _ hg)
  have h2 : ∑ a ∈ A, character n a (1 : ZMod n) = 0 := by
    change 𝓕 (indicator A) (-1) = 0 at hh
    simpa only [dft_indicator,neg_neg] using hh
  have hone : addOrderOf (1 : ZMod n) = n := by
    rw [← Nat.cast_one (R := ZMod n), ZMod.addOrderOf_coe _ (NeZero.ne n),
      Nat.gcd_one_right,Nat.div_one]
  simpa only [hone] using (spectral_sum_zero_iff_cyclotomic_order A 1).mp h2

set_option maxHeartbeats 1000000 in
/-- At odd cardinality and R=2 a nonvanishing primitive mode forces
the opposite member into a low coordinate plane. The square-square
zero supplies an actual binary projected rectangle in every cell;
the parity obstruction makes each full projected line monochromatic,
and actual rectangle differences then force the primitive zero. -/
theorem singleton_two_odd_primitive_nonzero_forces_plane {P Q : ℕ}
    [NeZero (P^2*Q^2*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hodd : ¬ 2 ∣ A.card)
    (hTop : ¬ cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) :
    ¬ NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _)) := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  intro hNP
  obtain ⟨_,⟨b,hb,rfl⟩,_⟩ := hNP.2.2 0
  have hm : cyclotomic (P^2*Q^2) ℤ ∣ maskPolynomial A := by
    rcases double_square_mode_or_low_coordinate_plane hP hQ Nat.prime_two A B h ⟨b,hb⟩ hTop
      with hzero | ⟨i,hi⟩ | ⟨j,hj⟩
    · exact hzero
    · obtain ⟨_,⟨d,hd,rfl⟩,hn⟩ := hNP.1 i
      exact (hn (hi d hd)).elim
    · obtain ⟨_,⟨d,hd,rfl⟩,hn⟩ := hNP.2.1 j
      exact (hn (hj d hd)).elim
  obtain ⟨hBP,hBQ⟩ := singleton_two_nonplanar_partner_forbids_prime_mode_pairs
    hP hQ hP2 hQ2 A B h hTop hNP
  have hB2 := (odd_cardinality_no_vertical_overlap A B h hodd).2.1
  let n := P^2*Q^2*2
  let hdP : P ∣ n := (dvd_pow_self P (by decide)).trans
    ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
  let hdQ : Q ∣ n := (dvd_pow_self Q (by decide)).trans
    ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _))
  let u := singletonTwoAxis hdP
  let v := singletonTwoAxis hdQ
  let w : ZMod n := (P^2*Q^2 : ℕ)
  have hu (i : ZMod P) : P • u i = 0 := singletonTwoAxis_nsmul hdP i
  have hv (j : ZMod Q) : Q • v j = 0 := singletonTwoAxis_nsmul hdQ j
  have hP3 : 2 < P := lt_of_le_of_ne hP.two_le hP2.symm
  have hQ3 : 2 < Q := lt_of_le_of_ne hQ.two_le hQ2.symm
  have hw : addOrderOf w = 2 := by
    have he := addOrderOf_cast_cofactor (Nat.dvd_mul_left 2 (P^2*Q^2))
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at he
    exact he
  have hwn : w ≠ 0 := by
    intro he
    rw [he,addOrderOf_zero] at hw
    omega
  have hdis (x : ZMod n) : ¬ (x ∈ A ∧ x+w ∈ A) := by
    rintro ⟨hx,hxw⟩
    have hne : x+w ≠ x := fun he => hwn (add_left_cancel (he.trans (add_zero x).symm))
    apply hB2
    have he := isSpectrum_difference_forces_cyclotomic B A (isSpectrum_swap h)
      _ hxw _ hx hne
    rwa [add_sub_cancel_left,hw] at he
  have hu0 : u 0 = 0 := singletonTwoAxis_zero hdP
  have hv0 : v 0 = 0 := singletonTwoAxis_zero hdQ
  let : Fact (1 < P) := ⟨hP.one_lt⟩
  let : Fact (1 < Q) := ⟨hQ.one_lt⟩
  have hu1 : u (1 : ZMod P) ≠ 0 := fun he => (one_ne_zero : (1 : ZMod P) ≠ 0)
    (u.injective (he.trans hu0.symm))
  have hv1 : v (1 : ZMod Q) ≠ 0 := fun he => (one_ne_zero : (1 : ZMod Q) ≠ 0)
    (v.injective (he.trans hv0.symm))
  apply hTop
  apply singleton_two_primitive_zero_of_actual_rectangle A (u 1) (v 1) hu1 hv1
  intro x
  let L (i : ZMod P) (j : ZMod Q) := x + u i + v j
  let m (i : ZMod P) (j : ZMod Q) : ℕ := if L i j ∈ A ∨ L i j+w ∈ A then 1 else 0
  have hmCast i j : (m i j : ℂ) = alongOrbit 2 (indicator A) w (L i j) := by
    have hd := hdis (L i j)
    unfold alongOrbit
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, show (1 : Fin 2).val = 1 from by decide, zero_nsmul, one_nsmul, add_zero]
    by_cases h₀ : L i j ∈ A <;> by_cases h₁ : L i j+w ∈ A <;>
      simp [m,indicator_apply,h₀,h₁] at hd ⊢
  have hrect (i i' : ZMod P) (j j' : ZMod Q) : m i j + m i' j' = m i j' + m i' j := by
    have hs : P • (u i-u i') = 0 := by rw [nsmul_sub,hu,hu,sub_self]
    have ht : Q • (v j-v j') = 0 := by rw [nsmul_sub,hv,hv,sub_self]
    have he := square_square_mode_implies_marginal_rectangle hP hQ Nat.prime_two A hm w
      (u i-u i') (v j-v j') hw hs ht (L i' j')
    rw [show L i' j' + (u i-u i') + (v j-v j') = L i j by dsimp [L]; abel,
      show L i' j' + (u i-u i') = L i j' by dsimp [L]; abel,
      show L i' j' + (v j-v j') = L i' j by dsimp [L]; abel,
      ← hmCast,← hmCast,← hmCast,← hmCast] at he
    exact_mod_cast he
  have hmle i j : m i j ≤ 1 := by dsimp [m]; split <;> omega
  have hmn i j : m i j ≠ 0 → L i j ∈ A ∨ L i j+w ∈ A := by
    intro he
    by_contra hn
    exact he (ite_eq_right hn)
  have hmpositive i j (ha : L i j ∈ A) : m i j ≠ 0 := by simp [m,ha]
  rcases binary_rectangle_decompose m hmle hrect with ⟨f,hf⟩ | ⟨g,hg⟩
  · have hrow (i : ZMod P) (j j' : ZMod Q) (ha : L i j ∈ A) : L i j' ∈ A := by
      have hall (k : ZMod Q) : L i k ∈ A ∨ L i k+w ∈ A := hmn i k (by
        rw [hf i k,← hf i j]; exact hmpositive i j ha)
      exact singleton_two_line_unshifted_of_one hQ hQ3 A B h hBQ (x+u i) w hw
        v hv hall ⟨j,ha⟩ j'
    have heq (i : ZMod P) (j j' : ZMod Q) :
        indicator A (L i j) = indicator A (L i j') := by
      by_cases hm' : L i j ∈ A
      · simp [indicator_apply,hm',hrow i j j' hm']
      · have hn' : L i j' ∉ A := fun h' => hm' (hrow i j' j h')
        simp [indicator_apply,hm',hn']
    have h₁ := heq 1 1 0
    have h₂ := heq 0 1 0
    simp only [L,hu0,hv0,add_zero] at h₁ h₂
    rw [h₁,h₂]
  · have hcol (j : ZMod Q) (i i' : ZMod P) (ha : L i j ∈ A) : L i' j ∈ A := by
      have hperm (k : ZMod P) : L k j = (x+v j)+u k := by dsimp [L]; abel
      have hall (k : ZMod P) : (x+v j)+u k ∈ A ∨ (x+v j)+u k+w ∈ A := by
        rw [← hperm k]
        exact hmn k j (by rw [hg k j,← hg i j]; exact hmpositive i j ha)
      have hh := singleton_two_line_unshifted_of_one hP hP3 A B h hBP (x+v j) w hw
        u hu hall ⟨i,(hperm i) ▸ ha⟩ i'
      exact (hperm i').symm ▸ hh
    have heq (j : ZMod Q) (i i' : ZMod P) :
        indicator A (L i j) = indicator A (L i' j) := by
      by_cases hm' : L i j ∈ A
      · simp [indicator_apply,hm',hcol j i i' hm']
      · have hn' : L i' j ∉ A := fun h' => hm' (hcol j i' i h')
        simp [indicator_apply,hm',hn']
    have h₁ := heq 1 1 0
    have h₂ := heq 0 1 0
    simp only [L,hu0,hv0,add_zero] at h₁ h₂
    rw [h₁,h₂,add_comm]

/-- The nonplanar odd branch can enter the two-top-zero arguments with
both zeros proved on the original pair. -/
theorem singleton_two_odd_both_top_zero_of_nonplanar {P Q : ℕ}
    [NeZero (P^2*Q^2*2)] (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hP2 : P ≠ 2) (hQ2 : Q ≠ 2)
    (A B : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hodd : ¬ 2 ∣ A.card)
    (hNPA : NoCoordPlane (lowTriple P Q 2 '' (↑A : Set _)))
    (hNPB : NoCoordPlane (lowTriple P Q 2 '' (↑B : Set _))) :
    (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial A) ∧
      (cyclotomic (P^2*Q^2*2) ℤ ∣ maskPolynomial B) := by
  constructor
  · by_contra hz
    exact singleton_two_odd_primitive_nonzero_forces_plane hP hQ hP2 hQ2 A B h hodd hz hNPB
  · by_contra hz
    exact singleton_two_odd_primitive_nonzero_forces_plane hP hQ hP2 hQ2 B A
      (isSpectrum_swap h) (h.1.symm ▸ hodd) hz hNPA

end FugledeP2Q2R
#print axioms FugledeP2Q2R.singleton_two_prime_mode_surjective_in_parity
#print axioms FugledeP2Q2R.singleton_two_surjective_cross_forces_plane
#print axioms FugledeP2Q2R.singleton_two_nonplanar_partner_forbids_prime_mode_pairs
#print axioms FugledeP2Q2R.singleton_two_odd_primitive_nonzero_forces_plane
#print axioms FugledeP2Q2R.singleton_two_odd_both_top_zero_of_nonplanar
