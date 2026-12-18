import A211384Track20Shift

/-!
# A shifted divisor exclusion and a half-size test without aligned quotients
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem unpaired (hn : 5≤n) (hu : a n=a (n-1)+1)
    (hr : r.Prime) (hs : a (n-1)=r^k)
    (ht : t.Prime) (hd : t∣n-1) (ht₀ : 5≤t) :
    ¬t-1∣n ∧ ¬t-1∣(n-1)/t+1 ∧
      (51≤t → t≤4999999 → ¬(t-1)/2∣n) := by
  have ho : 2∣n := by by_contra h;exact odd_excluded hn h hr hs
  obtain ⟨_,_,_,_,_,_,h₀⟩ := neighbor (by omega) ho hu hr hs ht hd
  have h₂ := OMA.A211384.prime_increment _ (by omega : 3≤t) ht
  have h₃ := ht₀.trans (increasing.id_le t)
  have h₄ : ¬t-1∣n := by
    intro h
    have h₅ := h₀ _ dvd_rfl h
    have h₇ := Nat.mul_le_mul_right (a (t-1)-1) (show 3≤a (t-1)-1 by omega)
    rw [←sq] at h₇
    omega
  refine ⟨h₄,?_,?_⟩
  · intro h
    apply h₄
    have h₅ := Nat.mul_div_cancel' hd
    have h₆ : n=(t-1)*((n-1)/t)+((n-1)/t+1) := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left ((n-1)/t) ht.pos
      omega
    exact (dvd_add (dvd_mul_right ..) h).trans (dvd_of_eq h₆.symm)
  intro ht' ht'' hh
  have h₅ := ht.eq_two_or_odd
  have h₆ := h₀ _ (Nat.div_dvd_of_dvd (by omega : 2∣t-1)) hh
  have h₇ := A211384GreedyTable.Fifth.growth (by omega : 26≤(t+1)/2) (by omega)
  rw [show 2*((t+1)/2)=t+1 by omega,show (t+1)/2-1=(t-1)/2 by omega] at h₇
  have h₈ := increasing (show t<t+1 by omega)
  have h₉ : 2≤a ((t-1)/2) := (show 2≤(t-1)/2 by omega).trans (increasing.id_le _)
  have h₁₀ := Nat.pow_le_pow_left (show a ((t-1)/2)≤2*(a ((t-1)/2)-1) by omega) 2
  rw [mul_pow] at h₁₀
  omega

end A211384Track20
#print axioms A211384Track20.unpaired
