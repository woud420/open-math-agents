import A211384GreedySecondDescent

/-!
# A one-multiple test independent of the last block
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem one_multiple {n d : ℕ} (hd : 26≤d) (hl : 3*d≤n) (ha : d∣n)
    (hb : d-1∣n-1) (hu : Bad n) (hc : d.Prime) (h : a (n-d)-a (n-2*d)<2*a d) :
    Earlier n := by
  have h₀ := OMA.A211384.prime_increment d (by omega) hc
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := second_indices (by omega) hl ha hb
  have hj : 26≤twiceBack n d := by unfold twiceBack;omega
  obtain ⟨u,v,r,s,_,_,hr,hs,_,_,h₄,_,_,h₆⟩ := second_blocks (by omega) hl ha hb hu
  rw [show twiceBack n d-1=n-2*d from Nat.add_sub_cancel ..] at h₄
  have h₇ : r=1 := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a d) (show 2≤r by omega)
    omega
  rw [h₇,one_mul,h₀] at h₆
  have := Nat.le_mul_of_pos_left (a (d-1)) hs
  have := increasing (show twiceBack n d-1<twiceBack n d by omega)
  exact ⟨twiceBack n d,h₁,h₃,h₂,by omega,by omega,by omega⟩

#print axioms one_multiple
end A211384Greedy
