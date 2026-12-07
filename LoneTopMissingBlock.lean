module

public import SpectralWeight
public import CosetSpectralDescent

/-! A bijective low projection identifies the character vectors of an
anchored frequency column with the full quotient Fourier basis. The
actual off-column spectral vectors have support exactly covering the
missing anchored positions, as a union. -/

public section

open scoped BigOperators ZMod

namespace FugledeP2Q2R

/-- The frequency at quotient index `v` in the column anchored at `u`. -/
def anchoredFrequency {m k : ℕ} (u : ZMod (m * k)) (v : ZMod m) : ZMod (m * k) :=
  u + scaledPoint m k v

/-- Restrict a character to the spatial section and divide it by the
anchor character. This is the vector to transform on the quotient. -/
noncomputable def anchoredRowProfile {m k : ℕ}
    {A : Finset (ZMod (m * k))} (e : ZMod m ≃ ↥A)
    (u b : ZMod (m * k)) (x : ZMod m) : ℂ :=
  character (m * k) (e x).val (b - u)

private theorem character_add_right_local {n : ℕ} [NeZero n] (x y z : ZMod n) :
    character n x (y + z) = character n x y * character n x z := by
  simp only [character_eq_stdAddChar, mul_add, AddChar.map_add_eq_mul]

private theorem character_comm_local {n : ℕ} [NeZero n] (x y : ZMod n) :
    character n x y = character n y x := by
  simp only [character_eq_stdAddChar, mul_comm x y]

/-- The quotient Fourier coefficient of a de-anchored actual character
is exactly its (unnormalized) inner product with the anchored character. -/
theorem dft_anchoredRowProfile {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (e : ZMod m ≃ ↥A)
    (he : ∀ x, ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) (e x).val = x)
    (u b : ZMod (m * k)) (v : ZMod m) :
    𝓕 (anchoredRowProfile e u b) v =
      ∑ x ∈ A, character (m * k) x (b - anchoredFrequency u v) := by
  classical
  rw [dft_eq_sum_character, ← A.sum_coe_sort (fun x => character (m * k) x (b - anchoredFrequency u v))]
  apply Fintype.sum_equiv e
  intro x
  have hneg : scaledPoint m k (-v) = -scaledPoint m k v := by
    simpa only [zero_sub, scaledPoint, ZMod.val_zero, Nat.cast_zero, zero_mul] using
      scaledPoint_sub (k := k) (0 : ZMod m) v
  have hchar : character m x (-v) = character (m * k) (e x).val (-scaledPoint m k v) := by
    calc
      _ = character m (-v) x := character_comm_local x (-v)
      _ = character (m * k) (scaledPoint m k (-v)) (e x).val := by rw [character_scaledPoint, he]
      _ = _ := by rw [hneg, character_comm_local]
  rw [hchar]
  change character (m * k) (e x).val (-scaledPoint m k v) *
    character (m * k) (e x).val (b - u) =
      character (m * k) (e x).val (b - (u + scaledPoint m k v))
  rw [← character_add_right_local]
  congr 1
  abel

/-- Under the quotient section, an anchored column is precisely the usual
quotient character vector, including the constant character. -/
theorem anchoredRowProfile_frequency_eq {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (e : ZMod m ≃ ↥A)
    (he : ∀ x, ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) (e x).val = x)
    (u : ZMod (m * k)) (v : ZMod m) :
    anchoredRowProfile e u (anchoredFrequency u v) = fun x => character m x v := by
  funext x
  unfold anchoredRowProfile anchoredFrequency
  rw [add_sub_cancel_left, character_comm_local, character_scaledPoint, he, character_comm_local]

/-- Central anchored columns are mutually orthogonal on the spatial
section: the full anchored column is itself another spectrum of `A`. -/
theorem isSpectrum_anchoredFrequency {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A : Finset (ZMod (m * k))) (e : ZMod m ≃ ↥A)
    (he : ∀ x, ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) (e x).val = x)
    (u : ZMod (m * k)) :
    IsSpectrum (m * k) A (Finset.univ.image (anchoredFrequency u)) := by
  classical
  have hinj : Function.Injective (anchoredFrequency u) := by
    intro x y h
    exact scaledPoint_injective (add_left_cancel h)
  constructor
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← Fintype.card_coe A, Fintype.card_congr e]
  · intro b hb b' hb' hne
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb'
    have hyz : y ≠ z := fun hh => hne (congrArg (anchoredFrequency u) hh)
    rw [← dft_anchoredRowProfile A e he, anchoredRowProfile_frequency_eq A e he, dft_eq_sum_character]
    have hsum (x : ZMod m) : character m x (-z) * character m x y = character m x (y - z) := by
      rw [← character_add_right_local, sub_eq_add_neg, add_comm]
    simp_rw [hsum]
    simp only [character_eq_stdAddChar, mul_comm _ (y - z)]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m (sub_ne_zero.mpr hyz))

/-- Every nonzero coefficient of an off-column vector is on a missing
position. Conversely every missing position is detected by at least
one actual off-column vector.

The converse uses the size of the actual spectrum: a missing column
orthogonal to all its vectors would extend that orthogonal family
past the dimension `A.card`. -/
theorem missing_anchored_frequency_iff_off_column_support
    {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (A B : Finset (ZMod (m * k))) (h : IsSpectrum _ A B)
    (e : ZMod m ≃ ↥A)
    (he : ∀ x, ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) (e x).val = x)
    (u : ZMod (m * k)) (v : ZMod m) :
    anchoredFrequency u v ∉ B ↔
      ∃ b ∈ B, b ∉ Set.range (anchoredFrequency u) ∧ 𝓕 (anchoredRowProfile e u b) v ≠ 0 := by
  classical
  constructor
  · intro hmiss
    by_contra! hnone
    let c := anchoredFrequency u v
    let C := (Finset.univ : Finset (ZMod m)).image (anchoredFrequency u)
    have hc : c ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hC := (isSpectrum_anchoredFrequency A e he u).2
    have hA : A.Nonempty := ⟨(e 0).val,(e 0).property⟩
    have hnew (b : ZMod (m * k)) (hb : b ∈ B) :
        (∑ x ∈ A, character (m * k) x (b - c)) = 0 := by
      by_cases hz : b ∈ Set.range (anchoredFrequency u)
      · obtain ⟨y,rfl⟩ := hz
        exact hC _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)) _ hc
          (fun hh => hmiss (show c ∈ B by rwa [← hh]))
      · change (∑ x ∈ A, character (m * k) x (b - anchoredFrequency u v)) = 0
        rw [← dft_anchoredRowProfile A e he]
        exact hnone b hb hz
    have hnew' (b : ZMod (m * k)) (hb : b ∈ B) :
        (∑ x ∈ A, character (m * k) x (c - b)) = 0 := by
      have he : c - b = -(b - c) := by abel
      rw [he]
      simp_rw [character_neg_conj]
      rw [← map_sum, hnew b hb, map_zero]
    have horth : ∀ b ∈ insert c B, ∀ b' ∈ insert c B, b ≠ b' →
        (∑ x ∈ A, character (m * k) x (b - b')) = 0 := by
      intro b hb b' hb' hne
      rcases Finset.mem_insert.mp hb with rfl | hb <;>
        rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact (hne rfl).elim
      · exact hnew' b' hb'
      · exact hnew b hb
      · exact h.2 b hb b' hb' hne
    have hle := card_le_of_orthogonal_characters A (insert c B) hA horth
    rw [Finset.card_insert_of_notMem hmiss, h.1] at hle
    omega
  · rintro ⟨b,hb,hout,hn⟩ hin
    have hne : b ≠ anchoredFrequency u v := fun hh => hout ⟨v,hh.symm⟩
    exact hn ((dft_anchoredRowProfile A e he u b v).trans (h.2 b hb _ hin hne))


/-- Turn the unique representative in each low residue into the spatial
section used to index the quotient Fourier transform. -/
theorem exists_quotientSection_of_unique {m k : ℕ}
    (A : Finset (ZMod (m * k)))
    (h : ∀ x : ZMod m, ∃! a, a ∈ A ∧
      ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) a = x) :
    ∃ e : ZMod m ≃ ↥A, ∀ x, ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) (e x).val = x := by
  let f := fun a : ↥A => ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) a.val
  have hb : Function.Bijective f := by
    constructor
    · intro a b he
      obtain ⟨c,_,hc⟩ := h (f a)
      exact Subtype.ext ((hc a.val ⟨a.property,rfl⟩).trans (hc b.val ⟨b.property,he.symm⟩).symm)
    · intro x
      obtain ⟨a,ha,_⟩ := h x
      exact ⟨⟨a,ha.1⟩,ha.2⟩
  exact ⟨(Equiv.ofBijective f hb).symm, fun x => (Equiv.ofBijective f hb).apply_symm_apply x⟩

/-- The range of the anchored quotient basis is exactly the fiber
with the anchor's residue modulo the cofactor. -/
theorem mem_range_anchoredFrequency_iff_cast_eq {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)] (u b : ZMod (m * k)) :
    b ∈ Set.range (anchoredFrequency u) ↔
      ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) b =
      ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k) u := by
  let f := ZMod.castHom (Nat.dvd_mul_left k m) (ZMod k)
  change b ∈ _ ↔ f b = f u
  constructor
  · rintro ⟨v,rfl⟩
    simp only [anchoredFrequency, f, scaledPoint, map_add, map_mul, map_natCast,
      ZMod.natCast_self, mul_zero, add_zero]
  · intro h
    have hz : f (b - u) = 0 := by rw [map_sub, h, sub_self]
    have hdvd : k ∣ (b - u).val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rwa [← map_natCast f, ZMod.natCast_zmod_val]
    obtain ⟨d,hd⟩ := hdvd
    have hlt := (b - u).val_lt
    rw [hd, mul_comm m k] at hlt
    have hm : d < m := (Nat.mul_lt_mul_left (NeZero.pos k)).mp hlt
    have hs : scaledPoint m k (d : ZMod m) = b - u := by
      rw [scaledPoint, ZMod.val_natCast_of_lt hm, ← Nat.cast_mul, mul_comm d k, ← hd,
        ZMod.natCast_zmod_val]
    refine ⟨(d : ZMod m),?_⟩
    rw [anchoredFrequency,hs]
    abel


private theorem order_sub_torsion_invariant_of_prime_residue {n p : ℕ}
    (hp : Nat.Prime p) (f : ZMod n →+* ZMod p) (x w : ZMod n)
    (hx : f x ≠ 0) (hw : f w = 0) (ht : p • w = 0) :
    addOrderOf (x - w) = addOrderOf x := by
  have hpx (y : ZMod n) (hy : f y ≠ 0) : p ∣ addOrderOf y := by
    have ht' : p • f y = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have ho : addOrderOf (f y) = p :=
      ((Nat.dvd_prime hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht')).resolve_left
        (fun hh => hy (AddMonoid.addOrderOf_eq_one_iff.mp hh))
    rw [← ho]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hnon : f (x - w) ≠ 0 := by rwa [map_sub, hw, sub_zero]
  have ha : addOrderOf x • w = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht).trans (hpx x hx))
  have hb : addOrderOf (x - w) • w = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht).trans (hpx (x - w) hnon))
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_sub, addOrderOf_nsmul_eq_zero, ha, sub_zero]
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    have h := addOrderOf_nsmul_eq_zero (x - w)
    rw [nsmul_sub, hb, sub_zero] at h
    exact h

/-- An off-column point differing from the anchor modulo `p` has
support invariant under quotient shifts of order dividing `p`.
This uses additive orders of the two overlaps, not rational extension
independence of radical phases. In the balanced cross instantiate
`p=P` on its `P` arm and `p=Q` on its `Q` arm. -/
theorem anchored_support_shift_iff_of_prime_residue {m k p : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)] (hp : Nat.Prime p) (hd : p ∣ k)
    (A : Finset (ZMod (m * k))) (e : ZMod m ≃ ↥A)
    (he : ∀ x, ZMod.castHom (Nat.dvd_mul_right m k) (ZMod m) (e x).val = x)
    (u b : ZMod (m * k)) (v s : ZMod m) (hs : p • s = 0)
    (hb : ZMod.castHom (hd.trans (Nat.dvd_mul_left k m)) (ZMod p) b ≠
      ZMod.castHom (hd.trans (Nat.dvd_mul_left k m)) (ZMod p) u) :
    𝓕 (anchoredRowProfile e u b) (v + s) ≠ 0 ↔
      𝓕 (anchoredRowProfile e u b) v ≠ 0 := by
  let f := ZMod.castHom (hd.trans (Nat.dvd_mul_left k m)) (ZMod p)
  let w := scaledPoint m k s
  have hcast (y : ZMod m) : f (scaledPoint m k y) = 0 := by
    have hk : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simp only [f, scaledPoint, map_mul, map_natCast, hk, mul_zero]
  have hxp : f (b - anchoredFrequency u v) ≠ 0 := by
    rw [map_sub, anchoredFrequency, map_add, hcast, add_zero]
    exact sub_ne_zero.mpr hb
  have hwt : p • w = 0 := by
    let f' : ZMod m →+ ZMod (m * k) :=
      { toFun := scaledPoint m k
        map_zero' := by simp [scaledPoint]
        map_add' := scaledPoint_add }
    change p • f' s = 0
    rw [← map_nsmul, hs, map_zero]
  have horder := order_sub_torsion_invariant_of_prime_residue hp f _ w hxp (hcast s) hwt
  have hdiff : b - anchoredFrequency u (v + s) =
      (b - anchoredFrequency u v) - w := by
    simp only [anchoredFrequency, scaledPoint_add, w]
    abel
  have h0 (y : ZMod m) : 𝓕 (anchoredRowProfile e u b) y = 0 ↔
      Polynomial.cyclotomic (addOrderOf (b - anchoredFrequency u y)) ℤ ∣ maskPolynomial A := by
    rw [dft_anchoredRowProfile A e he]
    exact spectral_sum_zero_iff_cyclotomic_order A _
  rw [ne_eq, ne_eq, h0, h0, hdiff, horder]


/-- For a column with cofactor `p*q`, each slice of its actual occupied
positions is a product of a set of high `p) digits and a set of high
`q` digits. The arbitrary base index can represent any singleton layer;
`dp,dq` parameterize the two torsion directions of that slice. -/
theorem anchored_frequency_cell_is_product {m p q : ℕ}
    [NeZero m] [NeZero (p * q)] [NeZero (m * (p * q))]
    {I J : Type*} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (A B : Finset (ZMod (m * (p * q)))) (h : IsSpectrum _ A B)
    (e : ZMod m ≃ ↥A)
    (he : ∀ x, ZMod.castHom (Nat.dvd_mul_right m (p * q)) (ZMod m) (e x).val = x)
    (u : ZMod (m * (p * q))) (a : ZMod m)
    (dp : I → ZMod m) (dq : J → ZMod m)
    (hpz : ∀ i, p • dp i = 0) (hqz : ∀ j, q • dq j = 0) :
    ∃ X : Set I, ∃ Y : Set J, ∀ i j,
      anchoredFrequency u (a + dp i + dq j) ∈ B ↔ i ∈ X ∧ j ∈ Y := by
  classical
  let pp : p ∣ p * q := Nat.dvd_mul_right p q
  let qq : q ∣ p * q := Nat.dvd_mul_left q p
  let fp := ZMod.castHom (pp.trans (Nat.dvd_mul_left (p * q) m)) (ZMod p)
  let fq := ZMod.castHom (qq.trans (Nat.dvd_mul_left (p * q) m)) (ZMod q)
  let C := Set.range (anchoredFrequency u)
  let coeff := fun b i j => 𝓕 (anchoredRowProfile e u b) (a + dp i + dq j)
  have htwo (b : ZMod (m * (p * q))) (hb : b ∉ C) :
      fp b ≠ fp u ∨ fq b ≠ fq u := by
    by_contra! hn
    have hP : fp (b - u) = 0 := by rw [map_sub, hn.1, sub_self]
    have hQ : fq (b - u) = 0 := by rw [map_sub, hn.2, sub_self]
    have dp' : p ∣ (b - u).val :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by rwa [← map_natCast fp, ZMod.natCast_zmod_val])
    have dq' : q ∣ (b - u).val :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by rwa [← map_natCast fq, ZMod.natCast_zmod_val])
    have hd := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd dp' dq'
    apply hb
    apply (mem_range_anchoredFrequency_iff_cast_eq u b).mpr
    rw [← sub_eq_zero, ← map_sub]
    conv_lhs => rw [← ZMod.natCast_zmod_val (b - u), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hPind b (hb : fp b ≠ fp u) (i i' : I) (j : J) :
      coeff b i' j = 0 ↔ coeff b i j = 0 := by
    let s := dp i' - dp i
    have hs : p • s = 0 := by rw [show s = dp i' - dp i from rfl, nsmul_sub, hpz, hpz, sub_self]
    have hshift := anchored_support_shift_iff_of_prime_residue hp pp A e he u b
      (a + dp i + dq j) s hs hb
    have hidx : a + dp i + dq j + s = a + dp i' + dq j := by dsimp [s]; abel
    change (𝓕 (anchoredRowProfile e u b) (a + dp i' + dq j) = 0) ↔
      (𝓕 (anchoredRowProfile e u b) (a + dp i + dq j) = 0)
    rw [hidx] at hshift
    exact not_iff_not.mp hshift
  have hQind b (hb : fq b ≠ fq u) (i : I) (j j' : J) :
      coeff b i j' = 0 ↔ coeff b i j = 0 := by
    let s := dq j' - dq j
    have hs : q • s = 0 := by rw [show s = dq j' - dq j from rfl, nsmul_sub, hqz, hqz, sub_self]
    have hshift := anchored_support_shift_iff_of_prime_residue hq qq A e he u b
      (a + dp i + dq j) s hs hb
    have hidx : a + dp i + dq j + s = a + dp i + dq j' := by dsimp [s]; abel
    change (𝓕 (anchoredRowProfile e u b) (a + dp i + dq j') = 0) ↔
      (𝓕 (anchoredRowProfile e u b) (a + dp i + dq j) = 0)
    rw [hidx] at hshift
    exact not_iff_not.mp hshift
  have hmem (i : I) (j : J) :
      anchoredFrequency u (a + dp i + dq j) ∈ B ↔
        ∀ b ∈ B, b ∉ C → coeff b i j = 0 := by
    have hm := missing_anchored_frequency_iff_off_column_support A B h e he u (a + dp i + dq j)
    constructor
    · intro hin b hb hout
      by_contra hn
      exact (hm.mpr ⟨b,hb,hout,hn⟩) hin
    · intro hz
      by_contra hmissing
      obtain ⟨b,hb,hout,hn⟩ := hm.mp hmissing
      exact hn (hz b hb hout)
  let X : Set I := {i | ∀ b ∈ B, b ∉ C → fq b ≠ fq u → ∀ j, coeff b i j = 0}
  let Y : Set J := {j | ∀ b ∈ B, b ∉ C → fp b ≠ fp u → ∀ i, coeff b i j = 0}
  refine ⟨X,Y,fun i j => ?_⟩
  rw [hmem]
  constructor
  · intro hz
    constructor
    · intro b hb hout hq' j'
      exact (hQind b hq' i j j').mpr (hz b hb hout)
    · intro b hb hout hp' i'
      exact (hPind b hp' i i' j).mpr (hz b hb hout)
  · rintro ⟨hi,hj⟩ b hb hout
    rcases htwo b hout with hp' | hq'
    · exact hj b hb hout hp' i
    · exact hi b hb hout hq' j

end FugledeP2Q2R
