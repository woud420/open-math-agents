import A211384Track22RecoverStepFamily

/-!
# Choosing a multiple of all denominators in the prime-counting interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {P : Finset ℕ} {Y F G M A B D J N H R m c₀ : ℕ}

theorem step_period (hk : 4 ≤ k) (hx : 0 < x) (hb : x ≤ 2^(k-2)) :
    ∃ N, x ∣ 2*N ∧ 2^(k-2) ≤ N ∧ 2*N ≤ 2^k ∧ 4 ≤ N := by
  let t := 2^(k-2)/x+1
  have ht : 2^(k-2) ≤ t*x := (Nat.lt_div_mul_add (a:=2^(k-2)) hx).le.trans
    (by rw [show t = 2^(k-2)/x+1 by rfl,Nat.succ_mul])
  have hl : t*x ≤ 2*2^(k-2) := by
    have := Nat.div_mul_le_self (2^(k-2)) x
    rw [show t = 2^(k-2)/x+1 by rfl,Nat.succ_mul]
    omega
  have hu : 2*2*2^(k-2) = 2^k := by
    rw [←Nat.pow_two,←Nat.pow_add,show 2+(k-2)=k by omega]
  refine ⟨t*x,dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _,ht,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ hl).trans_eq (by rw [←Nat.mul_assoc,hu])
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k-2)).trans ht

theorem step_pool (hy : 12 ≤ Y) (hm : 2 ≤ m)
    (hb : (m+1)*(Y+n) ≤ 2^m) :
    ∃ P, StepPool P Y (2^(m+1)) ∧ #P=n := by
  have he := dilation_primes (N:=2^m) (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
    (k:=m+1) (by rw [Nat.pow_succ'])
  rw [←Nat.pow_succ'] at he
  have hh : Y+n < #(2^(m+1)).primesLE := Nat.lt_of_mul_lt_mul_left (hb.trans_lt he)
  let S := (2^(m+1)).primesLE
  have h₁ : #S ≤ #((range (Y+1))) + #(S \ range (Y+1)) :=
    (card_le_card (show S ⊆ range (Y+1) ∪ (S \ range (Y+1)) from by
      intro i hi;simp [hi])).trans (card_union_le ..)
  rw [card_range] at h₁
  change Y+n < #S at hh
  obtain ⟨P,hp,he'⟩ := exists_subset_card_eq (by omega : n ≤ #(S \ range (Y+1)))
  refine ⟨P,⟨hy,?_⟩,he'⟩
  intro p h
  obtain ⟨hu,hv⟩ := mem_sdiff.mp (hp h)
  obtain ⟨hx,hy'⟩ := Nat.mem_primesLE.mp hu
  exact ⟨hy',Nat.le_of_not_gt (fun hl => hv (mem_range.mpr hl)),hx⟩

theorem StepPool.period (h : StepPool P Y b) (ha : Anchor A B F G Y M)
    (hk : 4 ≤ k) (hh : 12*(M*b^(H*#P)) ≤ 2^(k-2)) :
    ∃ N, 12*(B*stepProd H P) ∣ 2*N ∧ 2^(k-2) ≤ N ∧ 2*N ≤ 2^k ∧ 4 ≤ N := by
  obtain ⟨hp,hl⟩ := h.bound (Subset.refl P) H
  exact step_period hk (Nat.mul_pos (by decide) (Nat.mul_pos ha.den hp))
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul ha.bound.2 hl)).trans hh)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_period
#print axioms A211384Rounding.LastFall.step_pool
#print axioms A211384Rounding.LastFall.StepPool.period
