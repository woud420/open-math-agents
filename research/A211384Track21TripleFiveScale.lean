import A211384Track21TripleLast

/-!
# Comparing fivefold growth by placing an odd multiple of a binary anchor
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


set_option exponentiation.threshold 5000

theorem First.five_anchor (h : First 5 q z) (ht : 0<t)
    (hu : 5*z≤4*t) (hl : 8*4867500<q*z) (hv : t∣4867500) (hw : ¬2∣4867500/t)
    (hc : a (2*t)≤2^800*a z) : False := by
  obtain ⟨m,hm⟩ := hv
  have hm' := Nat.pos_of_mul_pos_left (by omega : 0<t*m)
  obtain ⟨j,hj,ho,ha,hb⟩ := odd_round (by decide : 0<4867500) (q*z)
  have h₀ : j*m*t=j*4867500 := by rw [mul_assoc,mul_comm m,←hm]
  have h₁ : j*m*2*(2*t)<q*5*z := by
    rw [show j*m*2*(2*t)=4*(j*m*t) by ring,h₀,mul_comm q,mul_assoc]
    omega
  have h₂ : ¬2∣m := by
    rw [hm,Nat.mul_div_cancel_left _ ht] at hw
    exact hw
  have h₃ := (h.swap.dilate (by omega : 1<2*t) (Nat.mul_pos hj hm') (by decide : 0<2)
    (.inl (mt Nat.prime_two.dvd_mul.mp (not_or.mpr ⟨ho,h₂⟩))) h₁
    (ha.trans_eq h₀.symm) (by omega) rfl).1
  rw [h₀] at h₃
  have h₄ := mono_product h.swap.prior (by decide : 0<2) (by decide : 1<4867500)
    hj (.inr ho) (by rw [mul_comm q,mul_assoc 5,mul_assoc 2];omega)
  exact h₃.not_ge (hc.trans (Nat.mul_le_mul_right _ (boosted_anchor.trans_le h₄).le))

theorem five_seed : a (2*1622500)≤2^800*a 1000000 := by
  rw [←readTerm_eq (by decide) (by decide) (by decide +kernel),
      ←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem First.five_scale (h : First 5 q z) (hq : 96≤q) : 1298000<z := by
  have hz := h.five_large hq
  have hl := (by decide : 8*4867500<96*1000000).trans_le (Nat.mul_le_mul hq hz.le)
  by_contra! hu
  exact h.five_anchor (by decide : 0<1622500) (by omega) hl (by decide) (by decide)
    (five_seed.trans (Nat.mul_le_mul_left _ (increasing.monotone hz.le)))

theorem First.square_final (h : First p q (q^2)) (hp : p≤q) : 1250000<q^2 := by
  by_contra! hu
  rcases h.square_limit hp hu with ⟨rfl,_⟩|⟨rfl,hq⟩
  · exact h.binary_square_final.not_ge hu
  have := h.five_scale (by omega)
  omega

end A211384Track20
#print axioms A211384Track20.First.five_anchor
#print axioms A211384Track20.five_seed
#print axioms A211384Track20.First.five_scale
#print axioms A211384Track20.First.square_final
