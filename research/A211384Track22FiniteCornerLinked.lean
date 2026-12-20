import A211384Track22FiniteCornerFull
import A211384Track22FiniteTieFreeLcm

/-!
# A single large prime power at both smooth steps or in an earlier denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerPriorPower (p q z b : Nat) :=
  ∃ i t k, CornerIndex z i ∧ IsPrime t ∧ 0<k ∧ b<t^k ∧ t^k∣lossDiv p q i

def CornerLinked (p q z b : Nat) :=
  ∃ i j t k, CornerIndex z i ∧ CornerIndex z j ∧ Nat.lcm i j=z ∧ Nat.Coprime (z/i) (z/j) ∧
    IsPrime t ∧ 0<k ∧ b<t^k ∧ t^k∣cornerNew p q z i j ∧ t^k∣requirement p q z ∧
    t^k∣multiplier (p*i) ∧ t^k∣multiplier (q*j) ∧
    b*a (p*i)≤(b+1)*a (p*i-1) ∧ b*a (q*j)≤(b+1)*a (q*j-1)

theorem corner_lcm_loss (hp : 0<p)
    (he : ¬CornerBound p q z (Nat.lcmUpto b)) : CornerPriorPower p q z b := by
  unfold CornerBound at he
  push Not at he
  obtain ⟨i,hi,hn⟩ := he
  obtain ⟨t,k,ht,hk,hd,hv⟩ :=
    corner_factor (loss_pos hp hi.1) (Nat.lcmUpto_pos b) hn
  exact ⟨i,t,k,hi,ht,hk,Nat.lt_of_not_ge (fun hg=>hv
    (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hg)),hd⟩

theorem corner_lcm_pair (hp : 1<p) (hq : 1<q) (hz : 0<z)
    (he : ¬CornerFull p q z (Nat.lcmUpto b)) : CornerLinked p q z b := by
  obtain ⟨i,j,t,k,hi,hj,hl,ht,hk,hd,h₁,h₂,h₃,h₄⟩ :=
    corner_escape (by omega : 0<p) (by omega : 0<q) hz (Nat.lcmUpto_pos b) he
  have hg : b<t^k := Nat.lt_of_not_ge (fun hv=>h₄
    (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hv))
  obtain ⟨hi',hj',hu⟩ := hi.sep hj hl
  have he : 1< i := by
    have := hi.1
    by_contra! hv
    exact hi' (by rw [show i=1 by omega];exact Nat.one_dvd _)
  have hf : 1<j := by
    have := hj.1
    by_contra! hv
    exact hj' (by rw [show j=1 by omega];exact Nat.one_dvd _)
  have hm := lt_index hp hi.1
  have hn := lt_index hq hj.1
  exact ⟨i,j,t,k,hi,hj,hl,hu,ht,hk,hg,hd,h₃,h₁,h₂,
    shift_mult_le (by omega) (Nat.lt_of_lt_of_le hg
      (Nat.le_of_dvd (mul_pos_of_step (by omega)) h₁)),
    shift_mult_le (by omega) (Nat.lt_of_lt_of_le hg
      (Nat.le_of_dvd (mul_pos_of_step (by omega)) h₂))⟩

end A211384Rounding
#print axioms A211384Rounding.corner_lcm_loss
#print axioms A211384Rounding.corner_lcm_pair
