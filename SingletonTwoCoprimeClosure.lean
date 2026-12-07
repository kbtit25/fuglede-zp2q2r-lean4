module

public import SingletonTwoCoprimeBranch
public import SingletonTwoSplitObstruction
public import LargeNondivisorInterface

public section
namespace FugledeP2Q2R

/-- The odd coprime excess branch is excluded once actual joint cell
geometry and the periodic split have been supplied. The uniform-period
alternatives require only their smaller-group spectral-to-tiling inputs. -/
theorem no_odd_coprime_size_of_actual_prime_split {P Q k : ℕ}
    [NeZero (P^2*Q^2*2)]
    (hP : Nat.Prime P) (hQ : Nat.Prime Q) (hPQ : P < Q) (hP2 : 2 < P)
    (A B D E : Finset (ZMod (P^2*Q^2*2))) (h : IsSpectrum _ A B)
    (hs : A.card = (P*Q)*k) (ho : ¬2 ∣ A.card)
    (hk : 1 < k) (hkP : P.Coprime k) (hkQ : Q.Coprime k)
    (hDE : Disjoint D E) (hu : D ∪ E = B)
    (hDp : ∀ b ∈ D, ∀ t : ZMod (P^2*Q^2*2), P • t = 0 → b + t ∈ D)
    (hEq : ∀ b ∈ E, ∀ t : ZMod (P^2*Q^2*2), Q • t = 0 → b + t ∈ E)
    (hcell : letI : NeZero P := ⟨hP.ne_zero⟩; letI : NeZero Q := ⟨hQ.ne_zero⟩
      ∀ (hp : P ∣ P^2*Q^2*2) (hq : Q ∣ P^2*Q^2*2) (x : ZMod P) (y : ZMod Q),
      let z := (A.filter (fun a => ZMod.castHom hp (ZMod P) a = x ∧
         ZMod.castHom hq (ZMod Q) a = y)).card
      P ∣ z ∨ Q ∣ z)
    (hPlower : ∀ C : Finset (ZMod (P*Q^2*2)), C.Nonempty → Spectral _ C → Tiles _ C)
    (hQlower : ∀ C : Finset (ZMod (P^2*Q*2)), C.Nonempty → Spectral _ C → Tiles _ C) :
    False := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let : NeZero Q := ⟨hQ.ne_zero⟩
  let n := P^2*Q^2*2
  have enP : n = (P*Q^2*2)*P := by dsimp [n]; ring
  have enQ : n = (P^2*Q*2)*Q := by dsimp [n]; ring
  have hPn : P ∣ n := ⟨P*Q^2*2,by rw [enP,mul_comm]⟩
  have hQn : Q ∣ n := ⟨P^2*Q*2,by rw [enQ,mul_comm]⟩
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [h.1,hs]; exact Nat.mul_pos (Nat.mul_pos hP.pos hQ.pos) (Nat.zero_lt_one.trans hk))
  have hnd := singleton_two_odd_coprime_size_not_dvd hs ho hk hkP hkQ
  have step (p : ℕ) (hp : p ∣ n) : p • ((n / p : ℕ) : ZMod n) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm p, Nat.div_mul_cancel hp, ZMod.natCast_self]
  by_cases hd : D.Nonempty
  · by_cases he : E.Nonempty
    · obtain ⟨hkcap,_⟩ := singleton_two_odd_coprime_size_pack_and_mode hP hQ hPQ hP2 A B
        h hs ho hk hkP hkQ
      exact no_nontrivial_prime_part_split_of_coprime_size hP hQ hPQ hPn hQn hkcap hkP hkQ
        A B D E h hs hd he hDE hu hDp hEq (hcell hPn hQn)
    · have hb : D = B := by
        rwa [Finset.not_nonempty_iff_eq_empty.mp he, Finset.union_empty] at hu
      apply hnd
      rw [← h.1]
      exact card_dvd_of_periodic_spectrum enP hP.pos B A hB (isSpectrum_swap h)
        (fun b hb' => hb ▸ hDp b (hb.symm ▸ hb') _ (step P hPn)) hPlower
  · have hb : E = B := by
      rwa [Finset.not_nonempty_iff_eq_empty.mp hd, Finset.empty_union] at hu
    apply hnd
    rw [← h.1]
    exact card_dvd_of_periodic_spectrum enQ hQ.pos B A hB (isSpectrum_swap h)
      (fun b hb' => hb ▸ hEq b (hb.symm ▸ hb') _ (step Q hQn)) hQlower

end FugledeP2Q2R

#print axioms FugledeP2Q2R.no_odd_coprime_size_of_actual_prime_split
