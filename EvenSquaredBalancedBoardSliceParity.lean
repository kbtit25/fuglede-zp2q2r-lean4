module
public import EvenSquaredBalancedTwoBoardParity
public import EvenBothSingletonZero
import all EvenSquaredCheckerboard
import all EvenSquaredOddBalancedClosure

public section
open Polynomial Fuglede.Zp2q2r
namespace FugledeP2Q2R

/-- A genuinely mixed Q/R-periodic spectrum at size 2QR imposes
even size on every native joint (Q,R) residue of its mate. -/
theorem even_squared_balanced_joint_QR_slice_even_of_QR_periodic_split
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQR : Q ≠ R)
    (A B D E : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : A.card = 2*Q*R)
    (hDE : Disjoint D E) (hu : D ∪ E = B) (hdn : D.Nonempty) (hen : E.Nonempty)
    (hD : ∀ b ∈ D, ∀ t : ZMod (2^2*Q^2*R), Q • t = 0 → b+t ∈ D)
    (hE : ∀ b ∈ E, ∀ t : ZMod (2^2*Q^2*R), R • t = 0 → b+t ∈ E)
    (v : ZMod Q) (z : ZMod R) :
    2 ∣ (A.filter fun a => (lowTriple 2 Q R a).2 = (v,z)).card := by
  classical
  let n := 2^2*Q^2*R
  have hqn : n = (2^2*Q*R)*Q := by dsimp [n]; ring
  have hrn : n = (2^2*Q^2)*R := rfl
  have hqd : Q ∣ n := ⟨2^2*Q*R,by dsimp [n]; ring⟩
  have hrd : R ∣ n := Nat.dvd_mul_left _ _
  let C := A.filter fun a => (lowTriple 2 Q R a).2 = (v,z)
  have hA : A.Nonempty := Finset.card_pos.mp (hs.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hQ.pos) hR.pos)
  have hDsub : D ⊆ B := hu ▸ Finset.subset_union_left
  have hEdiff : B \ D = E := by
    ext b
    rw [← hu,Finset.mem_sdiff,Finset.mem_union]
    have hdex : b ∈ E → b ∉ D := fun hb hd => (Finset.disjoint_left.mp hDE) hd hb
    exact ⟨fun ⟨hb,hd⟩ => hb.resolve_left hd,fun hb => ⟨Or.inr hb,hdex hb⟩⟩
  have hdvd := spectral_part_card_mul_slice_card_dvd A B C D h hA (Finset.filter_subset _ _) hDsub (by
    intro a ha b hb hbC
    have haC := (Finset.mem_filter.mp ha).2
    have hdiff : (lowTriple 2 Q R b).2 ≠ (lowTriple 2 Q R a).2 := by
      intro he
      exact hbC (Finset.mem_filter.mpr ⟨hb,he.trans haC⟩)
    by_cases hq : (lowTriple 2 Q R b).2.1 = (lowTriple 2 Q R a).2.1
    · have hr : (lowTriple 2 Q R b).2.2 ≠ (lowTriple 2 Q R a).2.2 :=
        fun he => hdiff (Prod.ext hq he)
      let t : ZMod n := ((2^2*Q^2 : ℕ) : ZMod n)
      have ht : R • t = 0 := by
        rw [nsmul_eq_mul, ← Nat.cast_mul, show R*(2^2*Q^2) = n by dsimp [n]; ring,ZMod.natCast_self]
      refine ⟨t,nontrivial_cofactor_phase hrn hrd _ ?_,Or.inr ?_⟩
      · change ZMod.castHom hrd (ZMod R) (b-a) ≠ 0
        rw [map_sub,sub_ne_zero]
        exact hr
      · rw [hEdiff]
        exact fun b hb => hE b hb t ht
    · let t : ZMod n := ((2^2*Q*R : ℕ) : ZMod n)
      have ht : Q • t = 0 := by
        rw [nsmul_eq_mul, ← Nat.cast_mul, show Q*(2^2*Q*R) = n by dsimp [n]; ring,ZMod.natCast_self]
      refine ⟨t,nontrivial_cofactor_phase hqn hqd _ ?_,Or.inl (fun b hb => hD b hb t ht)⟩
      change ZMod.castHom hqd (ZMod Q) (b-a) ≠ 0
      rw [map_sub,sub_ne_zero]
      exact hq)
  have hbd := Finset.card_union_of_disjoint hDE
  rw [hu,h.1,hs] at hbd
  have hQd := dvd_card_of_torsion_closed_cyclic hqn hQ.pos D hD
  have hRe := dvd_card_of_torsion_closed_cyclic hrn hR.pos E hE
  have hRd : R ∣ D.card := (Nat.dvd_add_iff_left hRe).mpr (hbd ▸ dvd_mul_left R (2*Q))
  have hQRd := ((Nat.coprime_primes hQ hR).mpr hQR).mul_dvd_of_dvd_of_dvd hQd hRd
  obtain ⟨k,hk⟩ := hQRd
  have hk1 : k = 1 := by
    have hdpos := Finset.card_pos.mpr hdn
    have hepos := Finset.card_pos.mpr hen
    rw [hk] at hdpos hbd
    rw [show 2*Q*R = (Q*R)*2 by ring] at hbd
    have hkpos : k ≠ 0 := by intro he; simp [he] at hdpos
    have hklt : k < 2 := (Nat.mul_lt_mul_left (Nat.mul_pos hQ.pos hR.pos)).mp
      (by omega)
    omega
  have hdcard : D.card = Q*R := by simpa only [hk1,mul_one] using hk
  rw [hs,hdcard,show 2*Q*R = (Q*R)*2 by ring] at hdvd
  exact (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hQ.pos hR.pos)).mp hdvd


open scoped BigOperators in
/-- The exact row mass and even slice counts make the opposite side
vanish at the exceptional singleton, and have exactly one point at
every ordinary layer. This rules out each of its three local shapes. -/
theorem even_squared_board_opposite_pattern {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (hq : 3 ≤ q) (special : ι) (g : ι → ℕ)
    (hs : ∑ z : ι, ((if z = special then q-1 else 1) + g z) = 2 * Fintype.card ι)
    (he : ∀ z : ι, 2 ∣ ((if z = special then q-1 else 1) + g z)) :
    q = 3 ∧ g special = 0 ∧ ∀ z ≠ special, g z = 1 := by
  let f (z : ι) := (if z = special then q-1 else 1) + g z
  have hf (z) : 2 ≤ f z := by
    by_cases hz : z = special
    · simp only [f,hz,ite_true]
      omega
    · obtain ⟨k,hk⟩ := he z
      simp only [hz,ite_false] at hk
      simp only [f,hz,ite_false]
      omega
  have hEq : ∀ z, f z = 2 := by
    intro z
    by_contra hh
    have hlt := Finset.sum_lt_sum (fun i _ => hf i)
      (show ∃ i ∈ (Finset.univ : Finset ι), 2 < f i from
        ⟨z,Finset.mem_univ _,lt_of_le_of_ne (hf z) (fun he => hh he.symm)⟩)
    have heq : (∑ _ : ι, (2 : ℕ)) = 2 * Fintype.card ι := by
      simp [Nat.mul_comm]
    rw [heq] at hlt
    exact hlt.ne' hs
  have hezero := hEq special
  simp only [f,ite_true] at hezero
  refine ⟨by omega,by omega,?_⟩
  intro z hz
  have he' := hEq z
  simp only [f,hz,ite_false] at he'
  omega


open scoped BigOperators in
/-- A balanced uniform low-Q marginal and even joint slices are incompatible
with a minimal genuine checkerboard when the opposite low two mode
is nonzero. All support and parity refer to actual points. -/
theorem even_squared_board_impossible_of_even_joint_slices
    {Q R : ℕ} [NeZero (2^2*Q^2*R)]
    (hQ : Nat.Prime Q) (hR : Nat.Prime R) (hQ2 : 2 < Q) (hR2 : 2 < R) (hQR : Q ≠ R)
    (A B : Finset (ZMod (2^2*Q^2*R))) (h : IsSpectrum _ A B) (hs : B.card = 2*Q*R)
    (hA2 : ¬cyclotomic 2 ℤ ∣ maskPolynomial A)
    (hBt : cyclotomic (2^2*Q^2*R) ℤ ∣ maskPolynomial B)
    (hBQ : cyclotomic Q ℤ ∣ maskPolynomial B)
    (hAm : ¬cyclotomic (Q*R) ℤ ∣ maskPolynomial A)
    (hBoard : EvenSquaredNondegenerateBoard (evenSquareCRTEq hQ hR hQ2.ne' hR2.ne' hQR) B)
    (hEven : ∀ v z, 2 ∣ (B.filter fun b => (lowTriple 2 Q R b).2 = (v,z)).card) :
    False := by
  classical
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let : NeZero (Q*Q) := ⟨mul_ne_zero hQ.ne_zero hQ.ne_zero⟩
  let : NeZero R := ⟨hR.ne_zero⟩
  let e := evenSquareCRTEq hQ hR hQ2.ne' hR2.ne' hQR
  obtain ⟨a,v,Y,Z,hY,hYc,hZ,hZc,hboard⟩ := hBoard
  let F := B.filter fun b => qLow Q (e b).1.2 = v
  let FinZ (z : ZMod R) := F.filter fun b => (e b).2 = z
  let L (z : ZMod R) := (FinZ z).filter fun b => evenParity (e b).1.1 = evenParity a
  let G (z : ZMod R) := (FinZ z).filter fun b => evenParity (e b).1.1 ≠ evenParity a
  have hcut (z : ZMod R) : (L z).card + (G z).card = (FinZ z).card :=
    Finset.card_filter_add_card_filter_not (s := FinZ z) _
  have hF : F.card = 2*R := by
    have hd : Q ∣ 2^2*Q^2*R := ⟨2^2*Q*R,by ring⟩
    have hc := card_eq_prime_mul_residueCount hQ B hd hBQ v
    change B.card = Q*(B.filter (fun b => ZMod.castHom hd (ZMod Q) b = v)).card at hc
    simp_rw [← oddEven_lowQ_crt_cast hQ hR hQ2.ne' hR2.ne' hQR hd] at hc
    rw [hs,show 2*Q*R = Q*(2*R) by ring] at hc
    exact (Nat.eq_of_mul_eq_mul_left hQ.pos hc).symm
  have hfinEven (z) : 2 ∣ (FinZ z).card := by
    have he : FinZ z = B.filter (fun b => (lowTriple 2 Q R b).2 = (v,z)) := by
      ext b
      simp only [FinZ,F,Finset.mem_filter]
      rw [even_square_lowTriple_crt hQ hR hQ2.ne' hR2.ne' hQR]
      change (b ∈ B ∧ qLow Q (e b).1.2 = v) ∧ (e b).2 = z ↔
        b ∈ B ∧ (qLow Q (e b).1.2,(e b).2) = (v,z)
      simp only [Prod.mk.injEq,and_assoc]
    rw [he]
    exact hEven v z
  have hparity : evenParity (a+2) = evenParity a := parity_add_two a
  have hrow (z : ZMod R) :
      (L z).card = if z ∈ Z then (evenSquaredLowQPart v Y).card else
        (evenSquaredLowQPart v Yᶜ).card := by
    by_cases hzin : z ∈ Z
    · let f (y : ZMod (Q*Q)) := e.symm ((a,y),z)
      have hmap : L z = (evenSquaredLowQPart v Y).image f := by
        ext b
        constructor
        · intro hb
          rcases Finset.mem_filter.mp hb with ⟨hb',hba⟩
          rcases Finset.mem_filter.mp hb' with ⟨hb',hbz⟩
          rcases Finset.mem_filter.mp hb' with ⟨hb,hbv⟩
          have he : e.symm (e b) ∈ B := by simpa only [e.symm_apply_apply] using hb
          rcases (hboard _ _ _ hba hbv).mp he with ⟨hx,hy,_⟩ | ⟨_,_,hzc⟩
          · exact Finset.mem_image.mpr ⟨(e b).1.2,by simp [evenSquaredLowQPart,hbv,hy],
              by simp only [f,← hx,← hbz]; exact e.symm_apply_apply _⟩
          · exact (hzc (hbz.symm ▸ hzin)).elim
        · intro hb
          rcases Finset.mem_image.mp hb with ⟨y,hy,rfl⟩
          have hy' : qLow Q y = v ∧ y ∈ Y := by simpa [evenSquaredLowQPart] using hy
          have hmem := (hboard a y z rfl hy'.1).mpr (Or.inl ⟨rfl,hy'.2,hzin⟩)
          simp [L,FinZ,F,f,e.apply_symm_apply,hy'.1]
          exact hmem
      rw [hmap,if_pos hzin,Finset.card_image_of_injective]
      exact fun u w he => congrArg (fun b : EvenSquareCRT Q R => b.1.2) (e.symm.injective he)
    · let f (y : ZMod (Q*Q)) := e.symm ((a+2,y),z)
      have hmap : L z = (evenSquaredLowQPart v Yᶜ).image f := by
        ext b
        constructor
        · intro hb
          rcases Finset.mem_filter.mp hb with ⟨hb',hba⟩
          rcases Finset.mem_filter.mp hb' with ⟨hb',hbz⟩
          rcases Finset.mem_filter.mp hb' with ⟨hb,hbv⟩
          have he : e.symm (e b) ∈ B := by simpa only [e.symm_apply_apply] using hb
          rcases (hboard _ _ _ hba hbv).mp he with ⟨_,_,hzi⟩ | ⟨hx,hy,_⟩
          · exact (hzin (hbz ▸ hzi)).elim
          · exact Finset.mem_image.mpr ⟨(e b).1.2,by simp [evenSquaredLowQPart,hbv,hy],
                by simp only [f,← hx,← hbz]; exact e.symm_apply_apply _⟩
        · intro hb
          rcases Finset.mem_image.mp hb with ⟨y,hy,rfl⟩
          have hy' : qLow Q y = v ∧ y ∉ Y := by simpa [evenSquaredLowQPart] using hy
          have hmem := (hboard (a+2) y z hparity hy'.1).mpr (Or.inr ⟨rfl,hy'.2,hzin⟩)
          simp [L,FinZ,F,f,e.apply_symm_apply,hy'.1,hparity]
          exact hmem
      rw [hmap,if_neg hzin,Finset.card_image_of_injective]
      exact fun u w he => congrArg (fun b : EvenSquareCRT Q R => b.1.2) (e.symm.injective he)
  have hminimal := (even_square_board_minimal_of_missing_QR hQ hR hQ2.ne' hR2.ne' hQR
    A B h hAm a v Y Z hY hYc hZ hZc hboard).1
  obtain ⟨special,hpat⟩ : ∃ special : ZMod R, ∀ z,
      (L z).card = if z = special then Q-1 else 1 := by
    rcases hminimal with ⟨hf,_,hc,hcZ⟩ | ⟨hf,hfZ,hc,_⟩
    · obtain ⟨special,hsp⟩ := Finset.card_eq_one.mp hcZ
      refine ⟨special,fun z => ?_⟩
      have hmem : z ∉ Z ↔ z = special := by
        simpa only [Finset.mem_compl,Finset.mem_singleton] using
          (show z ∈ Zᶜ ↔ z ∈ ({special} : Finset (ZMod R)) from hsp ▸ Iff.rfl)
      by_cases hz : z = special
      · rw [hrow,if_neg (hmem.mpr hz),if_pos hz,hc]
      · rw [hrow,if_pos (not_not.mp (fun h => hz (hmem.mp h))),if_neg hz,hf]
    · obtain ⟨special,hsp⟩ := Finset.card_eq_one.mp hfZ
      refine ⟨special,fun z => ?_⟩
      have hmem : z ∈ Z ↔ z = special := by simp [hsp]
      by_cases hz : z = special
      · rw [hrow,if_pos (hmem.mpr hz),if_pos hz,hf]
      · rw [hrow,if_neg (fun h => hz (hmem.mp h)),if_neg hz,hc]
  have hsum : ∑ z : ZMod R, ((L z).card + (G z).card) = 2 * Fintype.card (ZMod R) := by
    simp_rw [hcut]
    rw [← Finset.card_eq_sum_card_fiberwise (s := F) (f := fun b => (e b).2)
      (t := Finset.univ) (by simp),ZMod.card,hF]
  simp_rw [hpat] at hsum
  obtain ⟨_,hgZero,hgOrd⟩ := even_squared_board_opposite_pattern Q hQ2 special (fun z => (G z).card) hsum
    (fun z => by rw [← hpat,hcut]; exact hfinEven z)
  let : Fact (1 < R) := ⟨hR.one_lt⟩
  obtain ⟨zOrd,hzOrd⟩ := exists_ne special
  have hparOther (x : ZMod 4) :
      evenParity x ≠ evenParity a ↔ evenParity x = evenParity (a+1) :=
    (show ∀ a x : ZMod 4, evenParity x ≠ evenParity a ↔ evenParity x = evenParity (a+1) by decide) a x
  have hGmem (x y z) (hp : evenParity x = evenParity (a+1)) (hq : qLow Q y = v)
      (he : e.symm ((x,y),z) ∈ B) : e.symm ((x,y),z) ∈ G z := by
    simp [G,FinZ,F,e.apply_symm_apply,hq,he,(hparOther x).mpr hp]
  have hGempty : G special = ∅ := Finset.card_eq_zero.mp hgZero
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [hgOrd zOrd hzOrd]; decide)
  rcases Finset.mem_filter.mp hb with ⟨hb',hbpar⟩
  rcases Finset.mem_filter.mp hb' with ⟨hb',hbz⟩
  rcases Finset.mem_filter.mp hb' with ⟨hbB,hbv⟩
  let x := (e b).1.1
  let y := (e b).1.2
  have hpx : evenParity x = evenParity (a+1) := (hparOther x).mp hbpar
  have hx : x = a+1 ∨ x = a+1+2 :=
    (show ∀ c d : ZMod 4, evenParity d = evenParity c → d = c ∨ d = c+2 by decide) (a+1) x hpx
  have hbuz : e.symm ((x,y),zOrd) ∈ B := by
    rw [← hbz]
    change e.symm (e b) ∈ B
    rwa [e.symm_apply_apply]
  rcases even_square_top_zero_cell_dispatch hQ hR hQ2.ne' hR2.ne' hQR
    A B h hBt hA2 (a+1) v with hQL | hRL | ⟨Y',Z',hY',hYc',hb'⟩
  · have hfibre : qLow Q (y+(Q : ℕ)) = v := by
      rw [map_add,map_natCast,ZMod.natCast_self,add_zero]
      exact hbv
    have hnew : e.symm ((x,y+(Q : ℕ)),zOrd) ∈ B := by
      rcases hx with h | h <;> rw [h] at hbuz ⊢
      · exact (hQL y _ zOrd hbv hfibre).1.mp hbuz
      · exact (hQL y _ zOrd hbv hfibre).2.mp hbuz
    have hneq : b ≠ e.symm ((x,y+(Q : ℕ)),zOrd) := by
      intro he
      have hy' := congrArg (fun z : EvenSquareCRT Q R => z.1.2) (congrArg e he)
      rw [e.apply_symm_apply] at hy'
      change y = y + (Q : ZMod (Q*Q)) at hy'
      have hzq : ((Q : ℕ) : ZMod (Q*Q)) = 0 := by
        have he : y + 0 = y + ((Q : ℕ) : ZMod (Q*Q)) := by simpa using hy'
        exact (add_left_cancel he).symm
      have hd := (ZMod.natCast_eq_zero_iff Q (Q*Q)).mp hzq
      exact hQ.ne_one (Nat.dvd_one.mp (show Q ∣ 1 from
        Nat.dvd_of_mul_dvd_mul_left hQ.pos (by simpa using hd)))
    have hgt := Finset.one_lt_card.mpr ⟨b,hb,_,hGmem _ _ _ hpx hfibre hnew,hneq⟩
    rw [hgOrd zOrd hzOrd] at hgt
    omega
  · have hnew : e.symm ((x,y),special) ∈ B := by
      rcases hx with h | h <;> rw [h] at hbuz ⊢
      · exact (hRL y zOrd special hbv).1.mp hbuz
      · exact (hRL y zOrd special hbv).2.mp hbuz
    exact Finset.notMem_empty _ (hGempty ▸ hGmem x y special hpx hbv hnew)
  · by_cases hz : special ∈ Z'
    · obtain ⟨y',hy',hl⟩ := hY'
      have hm := (hb' (a+1) y' special rfl hl).mpr (Or.inl ⟨rfl,hy',hz⟩)
      exact Finset.notMem_empty _ (hGempty ▸ hGmem _ y' special rfl hl hm)
    · obtain ⟨y',hy',hl⟩ := hYc'
      have hp := parity_add_two (a+1)
      have hm := (hb' (a+1+2) y' special hp hl).mpr (Or.inr ⟨rfl,hy',hz⟩)
      exact Finset.notMem_empty _ (hGempty ▸ hGmem _ y' special hp hl hm)

end FugledeP2Q2R

#print axioms FugledeP2Q2R.even_squared_balanced_joint_QR_slice_even_of_QR_periodic_split

#print axioms FugledeP2Q2R.even_squared_board_opposite_pattern

#print axioms FugledeP2Q2R.even_squared_board_impossible_of_even_joint_slices
