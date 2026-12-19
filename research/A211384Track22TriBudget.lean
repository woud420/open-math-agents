import A211384Track22TriTransfer

/-!
# Bounds on both odd quotients under the modulus hypothesis
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure TriBudget (x b d t : Nat) : Prop where
  triple : ∀ z, 1<z → z≤x → Q 3 z^(35*t)≤b*d^(56*t+96)
  five : ∀ z, 1<z → z≤x → Q 5 z^(24*t)≤b*d^(56*t+96)

theorem tri_fee_pos (hl : 17≤p.log2) (hq : 1<q) (hr : 1<r) :
    0<triFee p q r :=
  Nat.mul_pos (q_pos (by decide) (Nat.lt_trans (by decide) (tri_end_fit hl hq).1))
    (q_pos (by decide) (Nat.lt_trans (by decide) (tri_end_fit hl hr).1))

theorem tri_fee_cancel (hf : 0<x) (ha : u*x≤v) (hb : v≤b*(x*y)) : u≤b*y := by
  apply Nat.le_of_mul_le_mul_right _ hf
  rw [Nat.mul_assoc,Nat.mul_comm y]
  exact Nat.le_trans ha hb

theorem Prior.tri_budget (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hl : p<q) (hk : q<r) (hh : 16840≤p.log2)
    (hn : 2*(p*(q*r))<n)
    (hd : HighAt (TriEarly (p*q) (p*r)) d) (hi : HighAt (p*r/100000) i)
    (hm : a (p*(q*r))≤b*modulus (p*(q*r))) :
    ∃ t, 300≤t ∧ TriBudget (q*r) b (Q 2 d*Q 2 i) t := by
  let t := (p.log2-40)/56
  have ht : 300≤t ∧ 56*t+40≤p.log2 ∧ p.log2≤56*t+96 := by unfold t;omega
  have he := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2) ht.2.1)
    (Nat.log2_self_le (by have := hp.large;omega : p≠0))
  have hv := tri_upper hp hq hr hk (by omega) ht.2.2 hd hi hm
  have hf := tri_fee_pos (by omega : 17≤p.log2) hq.large hr.large
  refine ⟨t,ht.1,?_,?_⟩
  · intro z hz hy
    have h₁ := Nat.pow_le_pow_left (by decide : 3^35≤(2:Nat)^56) t
    rw [←Nat.pow_mul,←Nat.pow_mul] at h₁
    exact tri_fee_cancel hf (h.tri_pack hq.large hl hk he (by omega) hn hz hy
      (by decide) (by decide) h₁) hv
  intro z hz hy
  have h₂ := Nat.pow_le_pow_left (by decide : 5^24≤(2:Nat)^56) t
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₂
  exact tri_fee_cancel hf (h.tri_pack hq.large hl hk he (by omega) hn hz hy
    (by decide) (by decide) h₂) hv

end A211384Rounding
#print axioms A211384Rounding.tri_fee_pos
#print axioms A211384Rounding.tri_fee_cancel
#print axioms A211384Rounding.Prior.tri_budget
