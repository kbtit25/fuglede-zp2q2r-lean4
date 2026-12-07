module

public import LowerPrimeSquareSingleton
public import OddSquaredFoldedPair
public import TilingSubgroup
import all LowerPrimeSquareSingleton
import all OddPrimeSizeComplement

public section

open Polynomial FugledeAudit
namespace FugledeP2Q2R

private theorem all_card_cases {s t u d : ℕ} (hs : Nat.Prime s) (ht : Nat.Prime t)
    (hu : Nat.Prime u) (hd : d ∣ s^2*t*u) :
    ∃ i ≤ 2, ∃ j ≤ 1, ∃ k ≤ 1, d = s^i*t^j*u^k := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨c,e,hc,he,rfl⟩ := Nat.dvd_mul.mp ha
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hs).mp hc
  rw [← pow_one t] at he
  rw [← pow_one u] at hb
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow ht).mp he
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hu).mp hb
  exact ⟨i,hi,j,hj,k,hk,rfl⟩

private theorem prime_cube_not_dvd {p a b : ℕ} (hp : Nat.Prime p)
    (ha : p.Coprime a) (hb : p.Coprime b) : ¬p^3 ∣ p^2*a*b := by
  intro h
  have he : p^3 ∣ p^2*(a*b) := by simpa only [mul_assoc] using h
  rw [pow_succ] at he
  exact hp.coprime_iff_not_dvd.mp (ha.mul_right hb)
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) he)

private theorem prime_cube_not_dvd_of_singleton {p m : ℕ} (hp : Nat.Prime p)
    (hc : p.Coprime m) : ¬p^3 ∣ m*p := by
  intro h
  have he : p*p^2 ∣ p*m := by convert h using 1 <;> ring
  have hp2 := Nat.dvd_of_mul_dvd_mul_left hp.pos he
  exact hp.coprime_iff_not_dvd.mp hc ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp2)

private theorem common_squarefree_of_divisor {t u : ℕ} [NeZero (t*u)]
    (ht : Nat.Prime t) (hu : Nat.Prime u) (htu : t ≠ u)
    (B : Finset (ZMod (t*u))) (hB : B.card ∣ t*u) :
    ∃ T : Finset (ZMod (t*u)), ∀ A : Finset (ZMod (t*u)), IsSpectrum _ A B →
      ∀ x : ZMod (t*u), ∃! z : ZMod (t*u) × ZMod (t*u),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  let hc := (Nat.coprime_primes ht hu).mpr htu
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hB
  rcases (Nat.dvd_prime ht).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hu).mp hb with rfl | rfl
  · exact common_complement_of_card_one_or_full B (Or.inl (by simpa using he.symm))
  · exact common_complement_prime_coindex ht B (by simpa [mul_comm] using congrArg (· * t) he.symm)
      (by rw [mul_comm]; exact prime_cube_not_dvd_of_singleton ht hc)
  · exact common_complement_prime_coindex hu B (by simpa using congrArg (· * u) he.symm)
      (prime_cube_not_dvd_of_singleton hu hc.symm)
  · exact common_complement_of_card_one_or_full B (Or.inr he.symm)

private theorem common_of_odd_square_forget {s t u : ℕ} [NeZero (s^2*t*u)]
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hu : Nat.Prime u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (hs3 : 3 ≤ s)
    (B : Finset (ZMod (s^2*t*u))) (hB : B.Nonempty) (hSB : Spectral _ B)
    (hval : ¬s ∣ B.card) (hdvd : B.card ∣ t*u) :
    ∃ T : Finset (ZMod (s^2*t*u)), ∀ A : Finset (ZMod (s^2*t*u)), IsSpectrum _ A B →
      ∀ x : ZMod (s^2*t*u), ∃! z : ZMod (s^2*t*u) × ZMod (s^2*t*u),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  have hn : s^2*t*u = (s*s)*(t*u) := by ring
  revert B
  rw [hn]
  intro B hB hSB hval hdvd
  let : NeZero s := ⟨hs.ne_zero⟩
  let : NeZero (s*s) := ⟨mul_ne_zero hs.ne_zero hs.ne_zero⟩
  let : NeZero (t*u) := ⟨mul_ne_zero ht.ne_zero hu.ne_zero⟩
  let : NeZero (s*(t*u)) := ⟨mul_ne_zero hs.ne_zero (NeZero.ne _)⟩
  let f := reducePrimeFactor (s*s) (t*u)
  have hc : (s*s).Coprime (t*u) := by
    rw [← pow_two]
    exact (((Nat.coprime_primes hs ht).mpr hst).mul_right
      ((Nat.coprime_primes hs hu).mpr hsu)).pow_left 2
  obtain ⟨L,hL⟩ := (spectral_iff_exists_isSpectrum _ B).mp hSB
  have hBi := (odd_primeSquare_spectral_projection hs hs3 hc B L
    (spectralPair_to_liang B L hB hL) hval).1
  obtain ⟨T,hT⟩ := common_squarefree_of_divisor ht hu htu (B.image f)
    (by rwa [Finset.card_image_of_injOn hBi])
  refine ⟨Finset.univ.filter (fun v => f v ∈ T),?_⟩
  intro A h
  have hA : A.Nonempty := Finset.card_pos.mp (h.1 ▸ Finset.card_pos.mpr hB)
  have hsA : ¬s ∣ A.card := by rwa [← h.1]
  obtain ⟨hAi,_,hAB⟩ := odd_primeSquare_spectral_projection hs hs3 hc A B
    (spectralPair_to_liang A B hA h) hsA
  exact unique_add_with_preimage_of_injOn f.toAddMonoidHom A T hAi
    (hT _ (spectralPair_of_liang _ _ hAB))

/-- From divisor cardinality alone, the three-prime quotient has a uniform
complement except possibly at odd balanced size when a singleton is two. -/
theorem lower_one_square_three_primes_common_complement_or_exception {s t u : ℕ}
    [NeZero (s^2*t*u)] (hs : Nat.Prime s) (ht : Nat.Prime t) (hu : Nat.Prime u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (B : Finset (ZMod (s^2*t*u))) (hB : B.Nonempty) (hSB : Spectral _ B)
    (hdiv : B.card ∣ s^2*t*u) :
    (∃ T : Finset (ZMod (s^2*t*u)), ∀ A : Finset (ZMod (s^2*t*u)), IsSpectrum _ A B →
      ∀ x : ZMod (s^2*t*u), ∃! z : ZMod (s^2*t*u) × ZMod (s^2*t*u),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x) ∨
    (t = 2 ∧ B.card = s*u) ∨ (u = 2 ∧ B.card = s*t) := by
  let : NeZero (s^2*t) := ⟨mul_ne_zero (pow_ne_zero _ hs.ne_zero) ht.ne_zero⟩
  let : NeZero (s^2*u) := ⟨mul_ne_zero (pow_ne_zero _ hs.ne_zero) hu.ne_zero⟩
  let : NeZero (t*u) := ⟨mul_ne_zero ht.ne_zero hu.ne_zero⟩
  have hstc := (Nat.coprime_primes hs ht).mpr hst
  have hsuc := (Nat.coprime_primes hs hu).mpr hsu
  have htuc := (Nat.coprime_primes ht hu).mpr htu
  by_cases htmiss : 3 ≤ t ∧ ¬t ∣ B.card
  · left
    exact common_of_odd_singleton_forget (by ring) ht htmiss.1
      ((hstc.symm.pow_right 2).mul_right htuc) B hB hSB htmiss.2
      (lower_prime_square_singleton_periodic_descent_inputs hs hu hsu)
  by_cases humiss : 3 ≤ u ∧ ¬u ∣ B.card
  · left
    exact common_of_odd_singleton_forget (by ring) hu humiss.1
      ((hsuc.symm.pow_right 2).mul_right htuc.symm) B hB hSB humiss.2
      (lower_prime_square_singleton_periodic_descent_inputs hs ht hst)
  have htEither : t = 2 ∨ t ∣ B.card := by
    contrapose! htmiss
    have hp := ht.two_le
    omega
  have huEither : u = 2 ∨ u ∣ B.card := by
    contrapose! humiss
    have hp := hu.two_le
    omega
  obtain ⟨i,hi,j,hj,k,hk,hcard⟩ := all_card_cases hs ht hu hdiv
  have htJ : j = 0 → t = 2 := by
    intro h0
    rcases htEither with h | h
    · exact h
    rw [hcard,h0,pow_zero,mul_one,ht.dvd_mul] at h
    exact ((ht.coprime_iff_not_dvd.mp (hstc.symm.pow_right i)) (h.resolve_right
      (ht.coprime_iff_not_dvd.mp (htuc.pow_right k)))).elim
  have huK : k = 0 → u = 2 := by
    intro h0
    rcases huEither with h | h
    · exact h
    rw [hcard,h0,pow_zero,mul_one,hu.dvd_mul] at h
    exact ((hu.coprime_iff_not_dvd.mp (hsuc.symm.pow_right i)) (h.resolve_right
      (hu.coprime_iff_not_dvd.mp (htuc.symm.pow_right j)))).elim
  interval_cases j <;> interval_cases k
  · exact (htu ((htJ rfl).trans (huK rfl).symm)).elim
  · have ht2 := htJ rfl
    simp only [pow_zero,mul_one,pow_one] at hcard
    interval_cases i
    · left
      refine common_of_odd_square_forget hs ht hu hst hsu htu ?_ B hB hSB ?_ ?_
      · have hh := hs.two_le
        omega
      · rw [hcard,pow_zero,one_mul]
        exact hs.coprime_iff_not_dvd.mp hsuc
      · rw [hcard,pow_zero,one_mul]
        exact Nat.dvd_mul_left _ _
    · exact Or.inr (Or.inl ⟨ht2,by simpa using hcard⟩)
    · left
      exact common_complement_prime_coindex ht B (by rw [hcard]; ring)
        (by rw [show s^2*t*u = (s^2*u)*t by ring]; exact
          prime_cube_not_dvd_of_singleton ht ((hstc.symm.pow_right 2).mul_right htuc))
  · have hu2 := huK rfl
    simp only [pow_zero,mul_one,pow_one] at hcard
    interval_cases i
    · left
      refine common_of_odd_square_forget hs ht hu hst hsu htu ?_ B hB hSB ?_ ?_
      · have hh := hs.two_le
        omega
      · rw [hcard,pow_zero,one_mul]
        exact hs.coprime_iff_not_dvd.mp hstc
      · rw [hcard,pow_zero,one_mul]
        exact Nat.dvd_mul_right _ _
    · exact Or.inr (Or.inr ⟨hu2,by simpa using hcard⟩)
    · left
      exact common_complement_prime_coindex hu B (by rw [hcard])
        (prime_cube_not_dvd_of_singleton hu ((hsuc.symm.pow_right 2).mul_right htuc.symm))
  · simp only [pow_one] at hcard
    left
    interval_cases i
    · exact spectral_to_common_on_saturated_projection (m := t*u) (e := 2) (by ring) hs B
        (by simpa using hcard) (by rw [hcard,pow_zero,one_mul]; exact hs.coprime_iff_not_dvd.mp (hstc.mul_right hsuc))
    · exact common_complement_prime_coindex hs B (by rw [hcard]; ring)
        (prime_cube_not_dvd hs hstc hsuc)
    · exact common_complement_of_card_one_or_full B (Or.inr hcard)

private theorem common_double_square_of_pure_mode {s j : ℕ} [NeZero ((s*s)*2)]
    (hs : Nat.Prime s) (ho : ¬2 ∣ s) (hj : j < 2) :
    ∃ T : Finset (ZMod ((s*s)*2)), ∀ C : Finset (ZMod ((s*s)*2)), C.card = s →
      cyclotomic (s^(j+1)) ℤ ∣ maskPolynomial C →
      ∀ x : ZMod ((s*s)*2), ∃! z : ZMod ((s*s)*2) × ZMod ((s*s)*2),
        z.1 ∈ C ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let : NeZero s := ⟨hs.ne_zero⟩
  let : NeZero (s*s) := ⟨mul_ne_zero hs.ne_zero hs.ne_zero⟩
  interval_cases j
  · let h0 := ZMod.castHom (show s ∣ (s*s)*2 from ⟨s*2,by ring⟩) (ZMod s)
    refine ⟨Finset.univ.filter (fun a => h0 a ∈ ({0} : Finset (ZMod s))),?_⟩
    intro C hc hmode
    have hi0 := low_residue_transversal_of_odd_prime_size_mode hs ho C hc
      (Or.inl (by simpa using hmode))
    have hv (a : ZMod ((s*s)*2)) : (h0 a).val = a.val % s := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      simp only [h0,map_natCast,ZMod.val_natCast]
    have hi : Set.InjOn h0 (↑C : Set _) := by
      intro a ha b hb he
      apply hi0 ha hb
      change a.val % s = b.val % s
      rw [← hv,← hv,he]
    have he : C.image h0 = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injOn hi,hc,Finset.card_univ,ZMod.card])
    exact unique_add_with_preimage_of_injOn h0.toAddMonoidHom C {0} hi
      (by
        intro x
        change ∃! z : ZMod s × ZMod s, z.1 ∈ C.image h0 ∧ z.2 ∈ ({0} : Finset (ZMod s)) ∧ z.1+z.2=x
        rw [he]
        exact univ_add_singleton 0 x)
  · let f := ZMod.castHom (Nat.dvd_mul_right (s*s) 2) (ZMod (s*s))
    let g := ZMod.castHom (Nat.dvd_mul_right s s) (ZMod s)
    obtain ⟨T,hT⟩ := constant_low_fiber_common (p := s)
    refine ⟨Finset.univ.filter (fun a => f a ∈ T),?_⟩
    intro C hc hmode
    obtain ⟨b,hb,himage⟩ := high_residue_coset_of_odd_prime_size_mode hs ho C hc
      (Or.inl (by simpa using hmode))
    have hgi : Function.Injective (fun k : ℕ => b+s*k) := by
      intro a c e
      exact Nat.eq_of_mul_eq_mul_left hs.pos (Nat.add_left_cancel e)
    have hres : (C.image (fun a => a.val % s^2)).card = s := by
      rw [himage,Finset.card_image_of_injective _ hgi,Finset.card_range]
    have hre : Set.InjOn (fun a : ZMod ((s*s)*2) => a.val % s^2) (↑C : Set _) :=
      Finset.injOn_of_card_image_eq (hres.trans hc.symm)
    have hv (a : ZMod ((s*s)*2)) : (f a).val = a.val % s^2 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      simp only [f,map_natCast,ZMod.val_natCast,pow_two]
    have hi : Set.InjOn f (↑C : Set _) := by
      intro a ha c hc he
      apply hre ha hc
      change a.val % s^2 = c.val % s^2
      rw [← hv,← hv,he]
    have hconst : ∃ c : ZMod s, ∀ y ∈ C.image f, g y = c := by
      refine ⟨(b : ZMod s),?_⟩
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      have hm : a.val % s^2 ∈ (Finset.range s).image (fun k => b+s*k) := by
        rw [← himage]
        exact Finset.mem_image_of_mem _ ha
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
      conv_lhs => rw [← ZMod.natCast_zmod_val (f a),map_natCast,hv,← hk]
      push_cast
      simp
    exact unique_add_with_preimage_of_injOn f.toAddMonoidHom C T hi
      (hT _ ((Finset.card_image_of_injOn hi).trans hc) hconst)

private theorem unique_add_of_all_scaled_slices {m t : ℕ}
    [NeZero m] [NeZero t] [NeZero (m*t)]
    (A : Finset (ZMod (m*t))) (T : Finset (ZMod m))
    (hs : ∀ j : Fin t, ∀ x : ZMod m, ∃! v : ZMod m × ZMod m,
      v.1 ∈ actualSlice A j ∧ v.2 ∈ T ∧ v.1+v.2=x) :
    ∀ x : ZMod (m*t), ∃! z : ZMod (m*t) × ZMod (m*t),
      z.1 ∈ A ∧ z.2 ∈ T.image (scaledPoint m t) ∧ z.1+z.2=x := by
  classical
  intro x
  let e := scaledDigits m t
  obtain ⟨⟨a,c⟩,⟨ha,hc,hac⟩,hu⟩ := hs (e x).2 (e x).1
  let b := e.symm (a,(e x).2)
  have hb : e b = (a,(e x).2) := e.apply_symm_apply _
  have hba : b ∈ A := (mem_actualSlice_iff A a _).mp ha
  have hsum : b+scaledPoint m t c=x := by
    apply e.injective
    change scaledDigits m t (b+scaledPoint m t c)=e x
    rw [scaledDigits_add_scaledPoint]
    change ((e b).1+c,(e b).2)=e x
    rw [hb]
    exact Prod.ext hac rfl
  refine ⟨(b,scaledPoint m t c),⟨hba,Finset.mem_image_of_mem _ hc,hsum⟩,?_⟩
  rintro ⟨y,v⟩ ⟨hy,hv,hsum⟩
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have he := congrArg e hsum
  change scaledDigits m t (y+scaledPoint m t w)=e x at he
  rw [scaledDigits_add_scaledPoint] at he
  change ((e y).1+w,(e y).2)=e x at he
  have hyj0 := congrArg (fun z : ZMod m × Fin t => z.2) he
  have hyj : (e y).2 = (e x).2 := hyj0
  have hys : (e y).1 ∈ actualSlice A (e x).2 := by
    apply (mem_actualSlice_iff A _ _).mpr
    change e.symm ((e y).1,(e x).2) ∈ A
    rw [← hyj,Prod.mk.eta,e.symm_apply_apply]
    exact hy
  have hz := hu ((e y).1,w) ⟨hys,hw,congrArg Prod.fst he⟩
  apply Prod.ext
  · change y = b
    apply e.injective
    rw [hb]
    have hfirst := congrArg (fun z : ZMod m × ZMod m => z.1) hz
    exact Prod.ext hfirst hyj
  · exact congrArg (scaledPoint m t) (congrArg Prod.snd hz)

private theorem addOrderOf_dvd_reordered_cofactor {n m k : ℕ} [NeZero n]
    (h : n = m*k) (hd : m ∣ n) (x : ZMod n)
    (hx : ZMod.castHom hd (ZMod m) x = 0) : addOrderOf x ∣ k := by
  subst n
  exact addOrderOf_dvd_right_factor_of_cast_eq_zero x hx

private theorem common_prime_square_double_balanced_native {s t : ℕ}
    [NeZero (((s*s)*2)*t)] (hs : Nat.Prime s) (ht : Nat.Prime t)
    (hst : s ≠ t) (hs3 : 3 ≤ s) (ht3 : 3 ≤ t)
    (B : Finset (ZMod (((s*s)*2)*t))) (hcard : B.card = s*t)
    (hlower : ∀ A : Finset (ZMod (((s*s)*2)*t)), A.Nonempty → Spectral _ A → Tiles _ A) :
    ∃ T : Finset (ZMod (((s*s)*2)*t)), ∀ A : Finset (ZMod (((s*s)*2)*t)), IsSpectrum _ A B →
      ∀ x : ZMod (((s*s)*2)*t), ∃! z : ZMod (((s*s)*2)*t) × ZMod (((s*s)*2)*t),
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  classical
  let : NeZero t := ⟨ht.ne_zero⟩
  let : NeZero (2*t) := ⟨mul_ne_zero (by decide) ht.ne_zero⟩
  let : NeZero ((s*s)*2) := ⟨mul_ne_zero (mul_ne_zero hs.ne_zero hs.ne_zero) (by decide)⟩
  have ho : ¬2 ∣ s := Nat.prime_two.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes Nat.prime_two hs).mpr (by omega))
  have htc : ¬t ∣ (2*s) := ht.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes ht Nat.prime_two).mpr (by omega)).mul_right
      ((Nat.coprime_primes ht hs).mpr hst.symm))
  have hd : 2*t ∣ ((s*s)*2)*t := ⟨s*s,by ring⟩
  let f := ZMod.castHom hd (ZMod (2*t))
  have hni : ¬Set.InjOn f (↑B : Set _) := by
    intro hi
    have hcap := (Finset.card_le_univ (B.image f)).trans (ZMod.card (2*t)).le
    rw [Finset.card_image_of_injOn hi,hcard] at hcap
    have hlt := Nat.mul_lt_mul_of_pos_right (show 2<s by omega) ht.pos
    omega
  obtain ⟨a,ha,b,hb,hab,hne⟩ : ∃ a ∈ B, ∃ b ∈ B, f a=f b ∧ a≠b := by
    simpa [Set.InjOn] using hni
  have hker : addOrderOf (a-b) ∣ s^2 :=
    addOrderOf_dvd_reordered_cofactor (show ((s*s)*2)*t = (2*t)*s^2 by ring)
      hd (a-b) (by change f (a-b)=0; rw [map_sub,hab,sub_self])
  obtain ⟨i,hi,horder⟩ := (Nat.dvd_prime_pow hs).mp hker
  have hip : 0 < i := by
    by_contra! hi
    have hz : i = 0 := by omega
    apply hne
    apply sub_eq_zero.mp
    apply AddMonoid.addOrderOf_eq_one_iff.mp
    simp [horder,hz]
  let j := i-1
  have hiEq : j+1=i := by dsimp [j]; omega
  have hj : j < 2 := by omega
  obtain ⟨U,hU⟩ := common_double_square_of_pure_mode hs ho hj
  refine ⟨U.image (scaledPoint ((s*s)*2) t),?_⟩
  intro A h
  have hAcard : A.card = s*t := h.1.symm.trans hcard
  have hAn : A.Nonempty := Finset.card_pos.mp (hAcard.symm ▸ Nat.mul_pos hs.pos ht.pos)
  obtain ⟨C,hC⟩ := hlower A hAn ((spectral_iff_exists_isSpectrum _ A).mpr ⟨B,h⟩)
  have hCcard : C.card = 2*s := by
    have hsize := card_mul_of_unique_add A C hC
    rw [hAcard,ZMod.card] at hsize
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hs.pos ht.pos)
    calc
      (s*t)*C.card = ((s*s)*2)*t := hsize
      _ = (s*t)*(2*s) := by ring
  have hCt : ¬t ∣ C.card := by rw [hCcard]; exact htc
  have hCA := unique_add_comm A C hC
  obtain ⟨hCi,hSlices⟩ := coprime_prime_subgroup_tiling ht C A hCt hCA
  apply unique_add_of_all_scaled_slices A U
  intro r
  have hSliceCard : (actualSlice A r).card = s := by
    have ht := card_mul_of_unique_add _ _ (hSlices r)
    rw [Finset.card_image_of_injOn hCi,hCcard,ZMod.card] at ht
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hs.pos)
    calc
      (2*s)*(actualSlice A r).card = (s*s)*2 := ht
      _ = (2*s)*s := by ring
  have hMode := isSpectrum_difference_forces_cyclotomic A B h a ha b hb hne
  rw [horder,← hiEq] at hMode
  have hpow : s^(j+1) ∣ (s*s)*2 := by
    rw [hiEq,← pow_two]
    exact (pow_dvd_pow _ hi).trans (Nat.dvd_mul_right _ _)
  exact hU _ hSliceCard (partner_primary_mode_in_every_slice hs C A hpow hCA hMode hCi hSlices r)

/-- At odd size st in the ambient group of order 2s²t, a pure
s-power difference in the fixed spectrum fixes the common complement.
The proof uses the actual t-slices of a supplied tiling, not (T2). -/
theorem common_complement_one_square_two_balanced {s t n : ℕ} [NeZero n]
    (hn : n = ((s*s)*2)*t) (hs : Nat.Prime s) (ht : Nat.Prime t)
    (hst : s ≠ t) (hs3 : 3 ≤ s) (ht3 : 3 ≤ t)
    (B : Finset (ZMod n)) (hcard : B.card = s*t)
    (hlower : ∀ A : Finset (ZMod n), A.Nonempty → Spectral _ A → Tiles _ A) :
    ∃ T : Finset (ZMod n), ∀ A : Finset (ZMod n), IsSpectrum _ A B →
      ∀ x : ZMod n, ∃! z : ZMod n × ZMod n,
        z.1 ∈ A ∧ z.2 ∈ T ∧ z.1+z.2=x := by
  subst n
  exact common_prime_square_double_balanced_native hs ht hst hs3 ht3 B hcard hlower

/-- Package the lower three-prime inputs using only the supplied
spectral-to-tiling implication. Common complements are derived internally. -/
theorem lower_one_square_three_primes_periodic_descent_inputs {s t u : ℕ}
    (hs : Nat.Prime s) (ht : Nat.Prime t) (hu : Nat.Prime u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hlower : ∀ A : Finset (ZMod (s^2*t*u)), A.Nonempty → Spectral _ A → Tiles _ A) :
    PeriodicDescentInputs (s^2*t*u) := by
  let : NeZero (s^2*t*u) := ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs.ne_zero)
    ht.ne_zero) hu.ne_zero⟩
  refine ⟨hlower,?_⟩
  intro B hB hSB
  obtain hc | ⟨ht2,hcard⟩ | ⟨hu2,hcard⟩ :=
    lower_one_square_three_primes_common_complement_or_exception hs ht hu hst hsu htu B hB hSB
      (tiles_card_dvd B (hlower B hB hSB))
  · exact hc
  · have hss := hs.two_le
    have huu := hu.two_le
    exact common_complement_one_square_two_balanced (by rw [ht2]; ring) hs hu hsu
      (by omega) (by omega) B hcard hlower
  · have hss := hs.two_le
    have htt := ht.two_le
    exact common_complement_one_square_two_balanced (by rw [hu2]; ring) hs ht hst
      (by omega) (by omega) B hcard hlower

end FugledeP2Q2R

#print axioms FugledeP2Q2R.lower_one_square_three_primes_common_complement_or_exception
#print axioms FugledeP2Q2R.common_complement_one_square_two_balanced
#print axioms FugledeP2Q2R.lower_one_square_three_primes_periodic_descent_inputs
