import A211384GreedyHalf

/-!
# Interchanging the two roots in the half-index equation

Writing G=cw, the other root e=tw-d is a positive integer.
Use the smaller root to bound H without the width at 2q.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem roots {d t G c H r : ℕ}
    (hd : 0<d) (ht : 0<t) (hr : 0<r) (hc : c∣G)
    (he : d*(t*(G*H))=t*(r*(H+1))+c*d^2*H) :
    ∃ b e : ℕ, 0<b ∧ b≤e ∧ c*(b+e)=t*G ∧ c*b*e*H=t*(r*(H+1)) ∧
      b*G*H≤2*(r*(H+1)) ∧
      b*(t*(G*H))=t*(r*(H+1))+c*b^2*H := by
  obtain ⟨w,hw⟩ := hc
  have h₀ : d<t*w := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_left (c*d*H) hn
    rw [hw] at he
    nlinarith only [h₁,he,Nat.mul_pos ht (Nat.mul_pos hr (Nat.succ_pos H))]
  obtain ⟨b,e,hb,hbe,h₁,h₂⟩ :
      ∃ b e : ℕ, 0<b ∧ b≤e ∧ b+e=t*w ∧ b*e=d*(t*w-d) := by
    rcases le_total d (t*w-d) with h|h
    · exact ⟨d,t*w-d,hd,h,by omega,rfl⟩
    exact ⟨t*w-d,d,by omega,h,by omega,mul_comm ..⟩
  have h₃ : c*(b+e)=t*G := by rw [h₁,hw];ring
  have h₄ : c*b*e*H=t*(r*(H+1)) := by
    rw [mul_assoc c,h₂,show c*(d*(t*w-d))*H=c*d*((t*w-d)*H) by ring]
    rw [hw] at he
    zify [h₀.le]
    zify at he
    nlinarith only [he]
  have h₅ : b*(t*(G*H))=t*(r*(H+1))+c*b^2*H := by
    rw [←h₄,←mul_assoc t,←h₃];ring
  refine ⟨b,e,hb,hbe,h₃,h₄,?_,h₅⟩
  apply Nat.le_of_mul_le_mul_left _ ht
  nlinarith only [h₅,h₄,Nat.mul_le_mul_left (c*b*H) hbe]

#print axioms roots
end A211384Greedy
